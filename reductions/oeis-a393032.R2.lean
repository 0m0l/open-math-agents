import OMAStatements.S_oeis_a393032

/-!
# Six representations above the last proposed term of A393032

The equality at 2879 is due to kent234535. The proof below localizes that
enumeration and uses its source citations. For larger inputs, marked square
suffixes and six distinct choices for the exponent on base two produce six
normalized representations throughout the stated interval and on infinitely
many square translates. On the remaining inputs, removing a normalized
leading one identifies the count with the sum of raw counts at consecutive
integers. The two residual statements request explicit witnesses there.
-/ 
namespace OMA.R_oeis_a393032_R2

open OMA.S_oeis_a393032

/- The accepted proof by @kent234535 of the five representations at 2879, localized to this theorem. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem equality_2879 : ways 2879 = 5 := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L21-L21 (via LTS Wiki)
  let L1 : List (ℕ × ℕ) := [(1, 7), (2, 6), (4, 4), (13, 3), (19, 2)]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L22-L22 (via LTS Wiki)
  let L2 : List (ℕ × ℕ) := [(1, 10), (2, 9), (3, 5), (6, 4), (7, 3), (22, 2)]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L23-L23 (via LTS Wiki)
  let L3 : List (ℕ × ℕ) := [(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L24-L24 (via LTS Wiki)
  let L4 : List (ℕ × ℕ) := [(2, 11), (3, 4), (5, 3), (25, 2)]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L25-L25 (via LTS Wiki)
  let L5 : List (ℕ × ℕ) := [(3, 6), (5, 3), (45, 2)]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L27-L30 (via LTS Wiki)
  let GoodTail (minS maxX rem : ℕ) (L : List (ℕ × ℕ)) : Prop :=
    L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
      (∀ a ∈ L, minS ≤ a.1 ∧ 2 ≤ a.2 ∧ a.2 ≤ maxX) ∧
      (L.map (fun a => a.1 ^ a.2)).sum = rem
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L33-L38 (via LTS Wiki)
  let findSqrt (m d lo hi : ℕ) : Option ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Option ℕ)
      (fun a _ => if a * a = m then some a else none)
      (fun _ go a b =>
        let mid := (a + b) / 2
        if mid * mid < m then go (mid + 1) b else go a mid) d lo hi
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L75-L82 (via LTS Wiki)
  let enumLoop (rem maxX s : ℕ) (rec : ℕ → ℕ → List (List (ℕ × ℕ))) (fuel : ℕ) :=
    Nat.rec (motive := fun _ => ℕ → List (List (ℕ × ℕ))) (fun _ => [])
      (fun _ go b => if b ^ maxX ≤ rem then
        ((rec (rem - b ^ maxX) (b + 1)).map ((b, maxX) :: ·)) ++ go (b+1)
        else []) fuel s
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L100-L110 (via LTS Wiki)
  let enumNoOne (rem minS maxX : ℕ) :=
    Nat.rec (motive := fun _ => ℕ → ℕ → List (List (ℕ × ℕ)))
      (fun r _ => if r = 0 then [[]] else [])
      (fun e prev r b =>
        match r with
        | 0 => [[]]
        | r' + 1 =>
          match e with
          | 0 => []
          | 1 => match findSqrt (r'+1) 12 b (r'+1) with
            | some s => [[(s, 2)]]
            | none => []
          | k + 2 => prev (r'+1) b ++ enumLoop (r'+1) (k+3) b prev 15) maxX rem minS
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L221-L223 (via LTS Wiki)
  have enum_2879_eq :
      enumNoOne 2879 2 11 = [L5, L3, L4] := by
    decide +kernel +revert
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L225-L230 (via LTS Wiki)
  have enum_2878_eq :
      enumNoOne 2878 2 11 = [
        [(2, 6), (4, 4), (13, 3), (19, 2)],
        [(2, 9), (3, 5), (6, 4), (7, 3), (22, 2)]
      ] := by
    decide +kernel +revert
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L40-L73 (via LTS Wiki)
  have findSqrt_complete (m : ℕ) :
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
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L84-L98 (via LTS Wiki)
  have enumLoop_mem {rem maxX s : ℕ}
      (hle : s ^ maxX ≤ rem) {rec : ℕ → ℕ → List (List (ℕ × ℕ))}
      {t : List (ℕ × ℕ)} (ht : t ∈ rec (rem - s ^ maxX) (s + 1)) :
      ∀ (s0 fuel : ℕ), s0 ≤ s → s - s0 < fuel →
        (s, maxX) :: t ∈ enumLoop rem maxX s0 rec fuel := by
    intro s0 fuel hs0 hfuel
    induction fuel generalizing s0 with
    | zero => omega
    | succ fuel ih =>
      dsimp only [enumLoop, Nat.rec_add_one]
      have hsd : s0 ^ maxX ≤ s ^ maxX := Nat.pow_le_pow_left hs0 maxX
      rw [if_pos (le_trans hsd hle)]
      rcases eq_or_lt_of_le hs0 with rfl | hlt
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      · exact List.mem_append_right _ (ih (s0 + 1) (by omega) (by omega))
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L112-L125 (via LTS Wiki)
  have goodTail_cons {minS maxX rem s y : ℕ} {M : List (ℕ × ℕ)}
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
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L127-L206 (via LTS Wiki)
  have enumNoOne_complete :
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
              dsimp only [enumNoOne, Nat.rec_add_one]
              rw [hfs, List.mem_singleton]
            | cons b M' =>
              have hb := hM.2.1 b (List.mem_cons_self ..)
              omega
          | k + 2 =>
            dsimp only [enumNoOne, Nat.rec_add_one]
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
              have h3 : s^3 ≤ s^(k+3) := Nat.pow_le_pow_right (by omega) (by omega)
              have hs14 : s ≤ 14 := by
                by_contra! hx
                have h15 : 15^3 ≤ s^3 := Nat.pow_le_pow_left hx 3
                norm_num at h15
                have hcap : s^3 ≤ 2879 := (h3.trans hle).trans hrem
                omega
              exact enumLoop_mem (rec := fun r m => enumNoOne r m (k+2))
                hle hM_in minS 15 hs (by omega)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L208-L219 (via LTS Wiki)
  have tail_exp_le_eleven {L : List (ℕ × ℕ)} (hmin : ∀ a ∈ L, 2 ≤ a.1)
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
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L232-L306 (via LTS Wiki)
  have rep_2879_iff (L : List (ℕ × ℕ)) :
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
            · right; left
              have hb : b = (2, 9) := (List.cons.inj hM2).1
              rw [hM2, hx, hb]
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
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        norm_num [OMA.S_oeis_a393032.Rep, L1, L2, L3, L4, L5, List.pairwise_cons] <;> decide
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a393032.R1.H1.lean#L308-L315 (via LTS Wiki)
  dsimp [ways]
  have hset : {L : List (ℕ × ℕ) | Rep 2879 L} = ({L1, L2, L3, L4, L5} : Finset (List (ℕ × ℕ))) := by
    ext L
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact rep_2879_iff L
  rw [hset, Set.ncard_coe_finset]
  dsimp only [L1, L2, L3, L4, L5]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/proofs/oeis-a393028.R1.H1.lean#L98-L101 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/proofs/oeis-a393028.R1.H1.lean#L142-L172 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/proofs/oeis-a393028.R1.H1.lean#L174-L176 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/proofs/oeis-a393028.R1.H1.lean#L191-L200 (via LTS Wiki)
-- The existence row uses the A393028 base/exponent recurrence.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_core (n : ℕ)
    (hmem : (0xbfffffffffffffffffffffffffffffffffffffffffbffffffbffffefffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffff7fffffffff7fffffffffffffffffffffffffffff7fffffffffde7fffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffffbfffffffffffffffffffff7fffff7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffff7fffffffffffffffffffffbffffeffffffffffdeffff7ffffffffffffffffffffffffff7ffffbffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffbfffff3fffffffffff7ddf7fffffffffffbf7fffffffff7fffffffffffffffffffffffffffffff7fffff9fffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfefbfffffff3fffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffbfdfffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffeffffffffbffeff7fffffffffffbfffffffffffffffff7fffffffffff7fffffffffff7fffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffbfffffffff3ffffffeffff7fffffffffffffffcfffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffff7f7fffffffffffff7f1f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffff9fef77fffffbfffffffbfffffffffffffffffffffdfffffbfffdfffffffffffffff3e7fffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffe6ffffffffffffffffffe7fffffffffbffffffffffbffffffffffffffffffffbffffe7fffffffffffff7ffffeffff7fffffffffffffffffdfffffbfffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffbfffffffffffffffffffff7ffffffeffffffffffffffffdffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffeffffffffffff7fffbffffffffffefffffffffffffffffffffffffffff79fffffffffffffffffffffffffffffffffffffffffff8ffffffffffffffffffffffeffffffffefffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffefffffff7ffffffffff3f3fff3fffffffffffdf73ffffffffffffdfffff7ffffffffffffffefffffffffffffbffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffefffffffffeffffffffffffffffffffffefffffffffbfff7fffffffffffffffffffffffffbfffffffffffffffff7fffdfffffffdfff9ffffefffffffe7ffffffffffeffffffffffffffffffdf7fffffffffffffffffffffffffffffdfffffffbfffffffffffffffffff7fffffffffffffffffffdeffbfff7fffffffffffffffffbefffffffffffffffffffffe7fffffffffffffffffffffffffffffb7ffffffefbfffffffffffdfffff9fffffffffff3fffffff7fffb7fffffffffffffffffffff7ffffffffffffffffe7ffffffffffffefffff7fffffff7fbfff7fffffffffffffffffffffffffdfffff7fffffffffffffffffdfffffffffff7fffff1fffffffffffffdfffffffffffffffffffbfbfffeffffffffffefffffffffffffffe7fffffffffffffdfcfffffffffffffffffff7ffffffffffbfffeffffffffffffffffffffffffffffffff7feffffffdffffff7ffffffffffeffffffffeffffdfefffffffffffffffffffffffffffffffffffffdffffdf7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffffff37fffffffffffffffffffffffff7ffe7bfffff9fffffffffffffffffffffbfeffeff7fffffff7fffffffdffffeffbffffffffffffffffffffbfffffffffffffffffffffffdff7fffffffffffffffffffffffff7fffffbffffffffffffffffffe7fffffff7ffffffffffffeffffffffffffff7fffffffffdffffffeffffffffffffffffffbffffffffffffdffffffffffffffff3fff7ffeffffffffffffffffffffffffffffffffffffffdfffffffffffefffffffffffffffffffffffff3ffffffffffeffbfff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffe7fffffffffffffffffffffffbfffffffb7ffffffffffffbffffffff7fffcfff7ffffffffffffffffffffffefbf7ffffffffffffffff37f7f7e7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7bfffffffff7fffffffffffffffffffffbfff7fffffffffffffffffffffffffffbfefffffffffffffffffffff3fffffffffff7fffffdfffffffffffffffffffb7ffffffffbfbfffdffffe7feffffffdffbfff7ffffffffffcffffffffdffffcfe7ffffffffeffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffff7ffffffffffbfffffffef7fffffffffff9fff7fffff9fff9ffffffffff7ffbfffffffffffffdfffffffff3ffff7ffffffffffffffffffffffbfff3ffffffefffffffffffeffffffffffffffbfbffffffefdffbfff7fffffffffcffe7fffffffefffbfffffdffffffffffffffffe7fffffffffff9e3ffffffffe7fff9fffffdfffffffffffffffffffffffffffdff7ffffdeffffffbfffbffffffffffffff7ffffffbfffffffffffff7f7f9ffff7fdffffff3ffdfffffffffffffffffffff7ffffffffdfffffffef7fff7fffffffffff3f6fffff7f7fdfffcfffffffffffffdfffffbfffffbfffffffffffffffffffffffffffbf7fffffffffffffffbfeffefffe7fffffffffffff7fffffffffff7ffffffbffffffffffffffffffffffefbf7fff7fbfffffefffef7ffffff7ffffffffffffffffffffefffffffffffffffffffff7ff7ffffffffffefff7fdfffffffffff7ffffffffffffffffffffe7ffffeffffffffffffc7ffffffffffbfff7fffffff3ffffffffffffffffffffffffffffff77ffffffffefffffffffffffff7ffffffffdfffffffdfffffffff7fffffffffffff3fdfffffffffff7fffffffff7ffeffffcffdffffffffffffffffffffffbfff7fffdfffffffffffff7fbfffffffffff7fffffffffffffdffffffffffffffffffdfedfffe7fffffeffffffffffffff7fffffffffbffffffffffffff7e7ffffffffffffeffffff7fbffffffffffdfffffdfff7fffbffffbffffff9ff67fff7fffffbfffffffffffffffffffffff7fffffffefff7ffffffffe3effffffffffffffffffffffeffffefeff7fdfffffffffffffffefffffffffff7fff7ffffffeffffffffffffdfffffffffffbfffffffff7fffffffffffffdfffff7fff9fffffdfbfff7fffbfff3ff67fffffffffffe7bfffff7fffff3fbfffffffffff3fffffffffff3fdfffdfdffbfefffffffffffbffffffffbf7fffffffffff7fffffdeffffff9fbffffffffffeffff3fffffffffffff6efcffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffbfffffff7f7ffffbffffffffffffefffffffdfffffffffb7f77ffffff7fffffff7ffffff7fffffbfffffffffffffffff7fffdf3fffffffbffffe7fffffffffffffff87ff7ffffff7ffffffffffffffffffffffffffffdffff77fffffdfff7fffbffffdfffffffff9fffffffffe7ffffeffffffffffffc79fffffffffdfffffffff7fffffb7ef7ffbffffff3fffffdfffdffffdfffffffcf7ffffffffffffffdfffffffffffff7ffffffffffffffffffffff7ff7f1fbfffdffffffff9ffffff7fffffffbfffff7fffff7ffffbfffffffe3fffffbfffffff3fffffefffdffffff7ffff7fefffff3fffffffffffffffffffffdfff9fbfffffbfffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffbffffffff77fffffffffffdffffffffffffff7dffeff3fffffffffffffffffbffe67ffffc7bfff7ffffffffffbffdfffffff7ffffefffeffffbfbfffbfffffffffffdfffefdfff7fdfffffffffffffffffdf9fffffffffffffffbfffffffffffbffffff7ffffffffbfffffffbfffcfffffff7ffbffffffe7ffffbeffdffeffffffffffffff7ffffffffffffffffffffffff7ffffffffffffff7fffffffffff7fffdffffffffdfffeffffffffffffffff7fe77ffffffffcffffffbfffdfff9fffffffffffffffeffffffffffffffffdffffffff3fffffdeffffbffffffffffbdf3fffffff7ffdffffffff1fffffffdfffbf7f77ffffffffffffffdfffffffffffffefffff377fbfbfffffffffffffffff3fffffffbfff1ffffffe7fffffffffffffffffffffb7ffffdfffffffffff8fffb3ffffff7ffffffffbfffff7dffe7fffffffefffffffffffffdfbfefffffffffffffffbfff7ffffffe7effffffffffdffffffdffff71fffffffffffdffffffffffff7fff7fffff6ffeff7fffffffffffffffddffff7ffffdbffffffffffffe7fffdf7fffdfffffbfff7fffffffffff7fdfffffffffbffffcffffff3fffdfffff7ffffffffffffffffedf3fffefffffefdfffff7fffffffbffffff7ffff7f7ffffffeffffff7ffffffefedfffffffffefffffffffbfbfff7ffffedfbfb7dfcf7fffffffffffffffffffdfdfffffffffffffbf9fffb77fdfffffefffffffffffff1fffffbfffffdfffffffffffffffffffffffffff3fbdfffeffffffdfff7ff7fffffe7fffeffffffffd9f3ffffffffffffffefffffffeffffffeff7fffffffffffffeffffffffffffffbff7fffeffff8fffffffffbffffb7ffffffc7fbfdfcfffffff7fff3ffffffffb9ffffffff7ff3ffffffcffbf7fdfffffffdfffbffffffffffffffff7fffdffff7ffffffeffff7fffffffffffffffffff7ffffdffffffffffffffffffbffcfffffedfffffffbfdffdfffffffffffffbffeffeffffffffffffffffffffffdffffffefffcffffdf3fffffffffbfffffffffffdf7bb7ffefffbfeff7ffffffffff7fbfdefffffefbfbffffffffbffffffefffffffffffffffffffffffffffffffffffefffeff7fdffe7fefffffffbfffffffffffffffffbfffefff7ffffffff9efffbfffff87f9fff7ffffffff9fffffffffff3fffff7c7fffffffffffffffffffff7efffeffffffffffffffffffffffffdfffffff7fffffffeffffffbfeffffefeefffffffffffffbfeffbfffbffffffdffff7ffffffffffffdff6ffffffffffbfffeefffffffcfffffffffffffffff7cffffffff7edbffef7ffffffffffffffffe7f1fffffffffffffffffffbfffffffbffff7ffff7f3ffffcffffffffffffeffffefffeffffff8fffffffffbffcff7dffffffffe73fffffee7feffffffffffff73fbfffffffffffff7fbfffbfffff9ffffffffff7df1fff6fff8fee3fffffdfffffefffefffdffffffffffffffffb7f7fffffdf3f7ffffffdfe7fff6fffffffff9ffffffff7ffffffffffffbffeffff9fcef7ffffffffcfffffffff3fffffffffffffffffffffbfffefdfffbfffff7fbffffe6fbf9ffffffe7f9dff7ffffeffffbfbf77ffffbf7fffffffff877effbfffffffffffdf7eff7fdfbfff3fffffdfffffff7fffffdf3effefcfffefff3b7fffffffff7fffbfffedff7fffffffffdffffffef6fffffffbcffffffffffe1ffffffffbfbffff7ffffc7fffffffffffffffbffffe7fff9f3fffff9ffe3ffffffffffeffff87ffdfffef6fbbffffffffdfffbffefe7fbe7fffdfffffffbfdf3ffefffffff7ffff7fff7ffffffeffffffffffffffdfff7ffff8f7fff7fff7cc3ffff7feffff7f7ffdffffffffffffffffffffbfffffbffffffbffffffdfb7ffffffbffffffff7fffffffffffffff7ffffdf3fbffffefeffffffffffeffffeff7fffbfffffefdf3fbfffe7fffef7ffffff9feffffff7ddff3fffdffeffdfbeff3fffbfffffffffff0fffffff6fffffffff9fffffedffffffde37dffffffffffeff7ffffff7fffefbffffffffffffffffff9fff07dfffbfffcffffffffffffefffffffffef7fffffffffff77fb77fe7dfffefffdfffff7fbfcfefffffdfffffff7f7ffffffffff7ffcfffffed9ffffffffffffff63fbfffffff7fdf67ffffb7ffffbffffff7ffffffff1f7ffffffffd9fffffffdfffff7f7fffff9ffcfffffffefb7fffffffff7b3ffffffc7e7ffffeffffffff9fffff3ff7ffff9ffffffffefefffffffffffeffffff0fff87efffffffff7fbfc7ffffffffffffffffdfffffff1fffffffffff3f1fdffffe7e7fdf7effffdffffffff6ffffffffcffdfffffffefffffffffff7ffff7e7f7f7f7fbffbffffeffffeffff7fffff99fffffffff1ff3fffffffdfffffe7fffffffe7fffffffffffffbfffffcfdf9fbbfffffffffff79fbfffeffeffcfff7f7fff3ffe3fffff1ffffff6feffffff9f3fffffdfb7ffff3ffff67fefffffbfcfffff6c7ef7fe7fffffffffffffffffffffef9ffffffe7f3ffff3ffffffffff7fff6ffffe37feffffffffdffffeffff9f79ffeff7fefffdbbfeffffffff7ff3ffffffffffdfff7fffff3fffffdfffffbfffffefffdf9e7bf7ff9fe7ffdff7fffffffffff73fffff7f9f7fdefcfeffffbfffbf9fc3f7feffbffffffffeffe7fffffffcfc7e3fffffffffffffcfffdfffffffcfffffdf7f7fffff8fffffffffffff7ffdff7fff7ffeefffffffefffdffdbf1b9fdfffffff7ffffbf7fffffffff7ff3ffe7ffffffffffffb7fff1fdffffffffffefeff7ffef7ffffbffff7fffffcdf07fe7ef73dffffb7fb7fdfdfffdffeffe7ff9bffffdffe7f7fffffffefffffffeffffc7ff9feffffffffff8fbffffffffcdfffffefc71efffdffffffdfffffffff7fffb7bffffbfff7ffffeffffeff3f9ffb9bffffe7bfffe3ffffbfffffffdfbffffefffefffffee7ffdf9ffefffff9f8ffbfe7efbffeffffbffffffeffffffff7f7eff9fffffffffbfdf8f7ffeee3fffffbfdfffdfffff7fffffdfcf7fffdfffbb6e7ff87effdf8fdb9f9fffdfff3ffeffffffdfffffde3ffffffffffdff7e7ffd9fffbfffe3fc3ffffe7f7ffffffffeff7fcffffdf30ffbf77fffff7fe7ffbff3bfffffffefbffbfb9ffffffffe1bbfff7fffeffdfe1fbfffefffffffef7e7f7f9ff73fefff1fbfffde7ffeffff9f3fffefcfff87ff3fffffbfffffffff6fffb3ef7cfeffffbffff71eff3fbffffffeffdfefff1fbfdfbffffffffefffe7e7fb7dff63f9efffffffffffffeffff9f3eff1ff7fff7b7bfffe7ffffbe7fffc7ffb77fff9fefffffe7beffbfdfffffffffffffffff1e3f3fffbfff7f0eee7e7effb7dfff3defff7f77ffff8dfffff7bfdf7fcfcffffeff3fff7f9fffc1effffeefbffdfcdfffefffbfbffeef7ffbffffffcfffffffff1fedbfbfff7ffefffffe7fffdfffffffffffc3ffffdffffffffc1fff7ff3fff77c3fff1e3fffbfefe3fe7f37efffdffffffffb7ffe1ffffffffffffef63fff9e37f7ffbffff3feffcc6f7f3ffeffff7fbff7f87ed9d9fffffffbff7dfff7ffdefcffffffffe7fdb7fbf6fffffe3efdfefeffff3fffffbfbffffe7ccfffbfff1f1ff7ffbffdf7ffffdf7fff7fffb7bffff3fffbffdfdfff1ffeff9f7fbef77ffffdb7fbffbfff9fffffff9fbffe7ffeffff3fb73fb79fffdfffffffffffffefc3feff99ff7ff7ceefefffffffefffdf1ff7ffb67f98db777ff3bfb7fff7c6f77ffeffff7fffcf0c3ffbfefff9ff9fffffffff9fdb1edfffdff7ff7f79fdbfdf9fffc67e3fffffffffef7e7fff8ff7ffbfeffcfdfffe1f77fffff737ffff37ffffff8efffeffffdfffefffffbfbffffffedfcdbf33b7dffffdff9f3f3f7fffffceff07bfff7ff3fcffeffeff7feff73f6fff3fbfff1cdfff7ffb9bbf7c6fcfffefdffeffffffffffffbf77fff7fc7fdfee1fffbf3739dfffdf7f7b7f77fe7fff1fbff71fffffbffeff7f7fff8fffff3e1ffffffffffedfffdf7f9b87f79f7ffe679fbfffe7bfbfcfeffff7ffb7fffffeffcfff8f873fbff79bf0ff677fffffff7efb3fff9fff7e1cce7f7eff87ffbf3c7fdb7fffbe1f8ff8feff9bffffffbffffedffeff1f9ffffffffff6eff6ff7e03feffffcfbefecf87dfffff1fc7ff3fff7fdfffcffffb7fdfffffefdfff8fb7fefffffff3bcffffffffffcfb7fe3fbfffffec7ffd9fbf77efffc3f67f77bf3ffeffceff639fb67fe7fffbffe3eef7ffffdefbf7fffef777f8ce7f7ffb6f1fb7bf1f83ffe63ec6dffe1dbffbf37fffbbffdfffff7f3ffffffdbf03f7ff77ff9effffffffee3ffe03be3feffffeef7f7f6f1ffeffcfbefe71be3f8fefff7fdfb7fe1fffffffffdefbff1fceffff7fbf77fe7ffc7e7f77bfffbf3fcfffff3fbe7ffedffefd8e0fbfe7fefbffffff6ffe7fcfdffefc1fec7fe666ffef6fbf7f9e06cf1ff3ff8fbdd9dfe71fe7dfbf3fe3dbf79fffdcff31bfef0e3f63fefff7fc7fffffffdf1e03dedb33fff0de1efe763fc7df7fde1e70fffe3fffbfce7f7fbfc73fdffffffffffe1e7fffc7ff77bfff3737ef6f0e7e76ffbf0fffcf6ffe31bf7ff7fedfdd9fffffb7f6fdff9f3b1fff3fdfdfdf1c7ffc7f7e30ffeffeff777fb6377ffffe7efc719e671fbb9ffb3e7fc7b7ffff1fff7c3ffff9ff0f3ffff7fc7fcefe3fdfffdbf7c3f6cfb3187fc767b6f77e3eff7ff0ff783eff7f6fff07bfff3edffffffeef3f9ffec7f6df87ff8f3fffffce1dffe7bfffc7678ff3df8fff7f367fcfffe79bf7f7c6dff7ffffdfffffdf9edffe7f80fffe1eefff77ff8fff7f3fdbcf7ffe3dd99878dfff1ddfdf7ff1c3f8ff9bff1fffff7fff33fcffefff7e0feeffffff1cf6c786dff70f0fc7fe3ffffecff703b3ff7bdfefff6f1f03cfb63fd8ffefffff3e7fffdbfecf9f9fff7f9bfeff3c7ffffff77fffcfb06f7ef33ffe1ffffc639bb67ff61fffffe1cefe7fffdefbf77ffcfffe7efeff07ef6f67bbffdf1b7bfffd879fff39bfdfefff619ffffcff3fffffcfbffbbe1bc6fcffedbfff1e3fff7f9ff6073eff37dbeecf361fef3ccff779bfdf7e3fe7ffcf070fd9b7bfbf6ff3ffff867efe3bb7dfffcf9fe7ff3dfcfe7f77d9b6077bfdc7ff3c3e3fff1ffcf9fe3fbfbffe7fffdfffef3f9fffdfdffe1f7dfffe6effefefff6f0786ff1bff7bffff801fff3fc7df8f0fffdfff98fbd8df7dcfff8fbc1bdeffb37c7fff1effdf7fc3f6df37dfffde0e7fbe3fcfc0e3c0787ce3fe3ff7ffce6671bf363f9fffd9fffff7fe7fdfffff63fdfe06ffc6ef36ff76ffe787ffcfe7ee7f3e3cf6dfdf3ffff3ffbfb7cfff9f1ffeffc0ffdffb061efc6f7fbbc6fffffbff7e37f31fffdffeff6c1e3fcfff9fe7cfe6def780fb9fff7fcf6781ff339feff3fc7ecccf3fdfffcff7f7b6ff731f06e787b7fe0e3bc3dff6e37e3fe7bdeffec7dfbfbe1ff3d9feff3ff73edff79f18e18787ffe7fffdff7e3ffe07f363ffff8f7ffcc6360fffff18fff3bec7ef7ff8dffff0df9edbe01f1cfffe3fe7ff7fff9e667f301ff7dbbf3dfe663fdfdf0cff0366f8f18efbbffb0efff7c7ffb7cfffffef7f36c6fffff7cffee1bff7f30f06f7f631ff1ec3f31fe0fffeffe7ff8f1b0cc7b3b61ef0fdfbff3e607fdfdfbf78cce67f3f9ffb7e7f3edff7b7ff6fff3ffcf83f0e1f3ffc67f8fe77b6f67f1f03feff7f7f1ffbfb7ffeffffbefe7c370f6ff9bfb01f3bfbf3ffb67fb73e1f0e1f67e6dff606fe7f7bfeffffb3fe3bc6ff7fffbfb0c6fcff77f3f666363e3f1f1e3eff83ef01feef7bbefffe3ff66e0f330cdfb38f9f77fff0ffbfe37f3e3f3f78ff3bffff31fefe633e3f86077f7fe33b3f1c1c3f1bfdffe3ff9e3737787fdf07ff39deff7bdedf876df9fe0fff6effff7f8cfff01bf71f83fb9f98ff1ef6f7ff3f30def700fbdf1b3767ffbffe3bfcd83fbc7c33c6f0df0fff7fbe7f1f7f3e667f3f9f8f07f8061ffe63fefef78e7e7873d8360f8f73dee0ff3dbe7e1fee7f7bfe79e63e31ff9f07fe7fffb3ff6f7bc0ff0c0e00dbff9f7fff7c3f3600ff3807fe7fc6361bfb1b1eec67b9bfff0c3feff71cff0ecf373fc7ff3c183f3ef71bdfc60dc63ef0361f7f37ff3187ff3b1fc33ffdfe3cdf33dfff1f3c370e36731f06ff07b7be1e3e0cdf8e3f38ffcf833ffbc3d83fbf8c77cfe6fe3e337e1fe71b1edf79e73e1f9f8e7f1e3ffe33b773ffe33f9df7c03f61df671c79b33e07ff38feff3f87e61e1e1b7f9c1f9bffe7c33fff1ddc77c006f7f31f3c3e003f1fe70d9c0feee1b60ec03f7f861f60ffc7ffffdb3fee77b31f73cf6fff3f06cef3f71c19e7f661c01e00cc1ffcffe0fff7c33f1f00f8778d9ef1ff6ffc3c607f1fc7303fc07e633e199bbe7f001fe63fff3bff0ffffe37301f01ff7f18061e3ffe7e1b0fe63ec376defe3f7fbe6f833fe6183f0f0efc37f38677f76cf30e1e7f383e19fc0eeee73607c61e7f8cef8e0f363bc7c33efe37bdb770d80fff0606663f3e1b1be6ff63f987be1e79bcf9867f70f6cf0f30d87fed83f71f60f80d87633e7efffbe03be77e03be1e631c1fe60f703bffcffb1c00f0373fdb1cdf181e0f7bfe1f8fec3ec0f6603f1b1f3c63801f781bffdf360cc7ff8077038fc31e1e7f1f3ef9c36018c03e0cc0fedf3fefe6cc333fe7c0730c063d8770001fff7d9e6e3f763b1b707fc7bfb639861b7c7fe6fc36067f1b37001e6f9e77367bc30ffe773e667f33031fe63e01b9ee1b8ffffe1830637fd83700dfcc3f77381f1f7e183e07f03f006e7ec7be0eff0c183fe31e3c00033fdb371bdf3e07373f0f03de183606631fc660c0c1be0ef33edf03de0efe060737c373181fcc37301b1f031c01be07f01b1860071fbe07b60c1b601f18fc0663331b03181fce3f601f07007e033607e33f36631f00fe3fc73e03031f06d833e733db031e07c03fe0fb07187f007e01e63818600607800ec63f1f761f07fc1807371b001807331ec03f37001e00f60c073630000601f00fc73e07601f0cce0607001b001e03831f033807781e01ce060001bb661f01f01fde0c1b761f00cc1803003b001803301f803f30181f033001830c30601f0f301fdb3e183e1f0f001f033303781e03001fc0fb007e07000000060003761f033007c63f03361f0f001e0033030718033007c03f0000060f3006000e03601f0e3007c61e0300180e0306001803061f06000786dc000007030001860c03619f000003861c03001807031b031803631b03000380db00601b070061860003619b07800386c603001806031b06c0036318c3000306c003600600007806600360060003180700031800180318030303 : ℕ).testBit n = true) :
    ∃ (δ : ℕ) (L : List (ℕ × ℕ)), δ ≤ 1 ∧
      (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 ≤ 40 ∧ 3 ≤ p.2 ∧ p.2 ≤ 15) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      δ + (L.map (fun p => p.1 ^ p.2)).sum = n := by
  let cap : ℕ := 65535
  let mask := (1 <<< (cap + 1)) - 1
  let go (b e prev cur : ℕ) (xs : List ℕ) : List ℕ :=
    xs.foldr (fun v next e prev cur =>
      let z := cur ||| (if b^e ≤ cap ∧ e ≤ 15 then (prev <<< (b^e)) &&& mask else 0)
      (v ||| z) :: next (e+1) v z) (fun _ _ _ => []) e prev cur
  let build (j : ℕ) : List ℕ := Nat.rec (List.replicate 13 1)
    (fun k prev => go (40-k) 3 1 0 prev) j
  let raw := (build 39).getLastD 1
  let result := raw ||| ((raw <<< 1) &&& mask)
  let Valid (b e m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
    (∀ p ∈ L, b ≤ p.1 ∧ p.1 ≤ 40 ∧ 3 ≤ p.2 ∧ p.2 ≤ e ∧ p.2 ≤ 15) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (L.map (fun p => p.1^p.2)).sum = m
  let Sound (b e x : ℕ) : Prop := ∀ m, x.testBit m = true → ∃ L, Valid b e m L
  let Row (b e : ℕ) (xs : List ℕ) : Prop :=
    xs.foldr (fun x tail k => Sound b k x ∧ tail (k+1)) (fun _ => True) e
  have mono {b e b' e' x : ℕ} (h : Sound b e x) (hb : b' ≤ b) (he : e ≤ e') :
      Sound b' e' x := by
    intro m hm
    obtain ⟨L,hl,hs,hv⟩ := h m hm
    exact ⟨L,fun p hp => let ⟨h1,h2,h3,h4,h5⟩ := hl p hp;
      ⟨hb.trans h1,h2,h3,h4.trans he,h5⟩,hs,hv⟩
  have one (b e : ℕ) : Sound b e 1 := by
    intro m hm
    have hm0 : m = 0 := by
      rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hm
      omega
    subst m
    exact ⟨[],by simp [Valid]⟩
  have merge {b e x y : ℕ} (hx : Sound b e x) (hy : Sound b e y) :
      Sound b e (x ||| y) := by
    intro m hm
    rw [Nat.testBit_or, Bool.or_eq_true] at hm
    exact hm.elim (hx m) (hy m)
  have shift {b e x : ℕ} (h : Sound (b+1) (e-1) x) (hb : b ≤ 40)
      (he : 3 ≤ e) (he' : e ≤ 15) : Sound b e ((x <<< (b^e)) &&& mask) := by
    intro m hm
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨L,hp,hs,hv⟩ := h _ hm.1.2
    refine ⟨(b,e)::L, ?_, ?_, ?_⟩
    · intro p hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨le_rfl,hb,he,le_rfl,he'⟩
      · obtain ⟨h1,h2,h3,h4,h5⟩ := hp p hj
        exact ⟨by omega,h2,h3,by omega,h5⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun p hj => let v := hp p hj;
        ⟨by change b < p.1; omega,by change p.2 < e; omega⟩,hs⟩
    · simp only [List.map_cons,List.sum_cons,hv]
      omega
  have goSound (b : ℕ) (hb : b ≤ 40) (xs : List ℕ) (e prev cur : ℕ)
      (he : 3 ≤ e) (hp : Sound (b+1) (e-1) prev) (hc : Sound b (e-1) cur)
      (hx : Row (b+1) e xs) : Row b e (go b e prev cur xs) := by
    induction xs generalizing e prev cur with
    | nil => trivial
    | cons x xs ih =>
      change Sound (b+1) e x ∧ Row (b+1) (e+1) xs at hx
      let z := cur ||| (if b^e ≤ cap ∧ e ≤ 15 then (prev <<< (b^e)) &&& mask else 0)
      have hz : Sound b e z := by
        dsimp only [z]
        apply merge (mono hc le_rfl (by omega))
        split
        next h => exact shift hp hb he h.2
        next => intro m hm; simp at hm
      change Sound b e (x ||| z) ∧ Row b (e+1) (go b (e+1) x z xs)
      exact ⟨merge (mono hx.1 (by omega) le_rfl) hz,
        ih (e+1) x z (by omega) (by simpa using hx.1) (by simpa using hz) hx.2⟩
  have init (b e k : ℕ) : Row b e (List.replicate k 1) := by
    induction k generalizing e with
    | zero => trivial
    | succ k ih => exact ⟨one b e,ih (e+1)⟩
  have rows (j : ℕ) (hj : j ≤ 39) : Row (41-j) 3 (build j) := by
    induction j with
    | zero => exact init 41 3 13
    | succ j ih =>
      have ha : 41 - (j+1) = 40-j := by omega
      have hb : 40-j+1 = 41-j := by omega
      rw [ha]
      refine goSound (40-j) (by omega) (build j) 3 1 0 le_rfl (one _ _) ?_ ?_
      · intro m hm; simp at hm
      · rw [hb]; exact ih (by omega)
  have last (b e : ℕ) (xs : List ℕ) (h : Row b e xs) :
      ∃ e', Sound b e' (xs.getLastD 1) := by
    induction xs generalizing e with
    | nil => exact ⟨e,one b e⟩
    | cons x xs ih =>
      change Sound b e x ∧ Row b (e+1) xs at h
      cases xs with
      | nil => exact ⟨e,h.1⟩
      | cons y ys =>
        simpa only [List.getLastD_eq_getLast?,List.getLast?_cons_cons] using ih (e+1) h.2
  have all_last (j : ℕ) (hj : j ≤ 39) : ∃ e, Sound (41-j) e ((build j).getLastD 1) :=
    last (41-j) 3 (build j) (rows j hj)
  obtain ⟨e,hs⟩ := all_last 39 (by decide)
  rw [show 41 - 39 = 2 by decide] at hs
  change Sound 2 e raw at hs
  have cert : result = 0xbfffffffffffffffffffffffffffffffffffffffffbffffffbffffefffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffff7fffffffff7fffffffffffffffffffffffffffff7fffffffffde7fffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffffbfffffffffffffffffffff7fffff7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffff7fffffffffffffffffffffbffffeffffffffffdeffff7ffffffffffffffffffffffffff7ffffbffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffbfffff3fffffffffff7ddf7fffffffffffbf7fffffffff7fffffffffffffffffffffffffffffff7fffff9fffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfefbfffffff3fffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffbfdfffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffeffffffffbffeff7fffffffffffbfffffffffffffffff7fffffffffff7fffffffffff7fffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffbfffffffff3ffffffeffff7fffffffffffffffcfffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffff7f7fffffffffffff7f1f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffff9fef77fffffbfffffffbfffffffffffffffffffffdfffffbfffdfffffffffffffff3e7fffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffe6ffffffffffffffffffe7fffffffffbffffffffffbffffffffffffffffffffbffffe7fffffffffffff7ffffeffff7fffffffffffffffffdfffffbfffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffbfffffffffffffffffffff7ffffffeffffffffffffffffdffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffeffffffffffff7fffbffffffffffefffffffffffffffffffffffffffff79fffffffffffffffffffffffffffffffffffffffffff8ffffffffffffffffffffffeffffffffefffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffefffffff7ffffffffff3f3fff3fffffffffffdf73ffffffffffffdfffff7ffffffffffffffefffffffffffffbffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffefffffffffeffffffffffffffffffffffefffffffffbfff7fffffffffffffffffffffffffbfffffffffffffffff7fffdfffffffdfff9ffffefffffffe7ffffffffffeffffffffffffffffffdf7fffffffffffffffffffffffffffffdfffffffbfffffffffffffffffff7fffffffffffffffffffdeffbfff7fffffffffffffffffbefffffffffffffffffffffe7fffffffffffffffffffffffffffffb7ffffffefbfffffffffffdfffff9fffffffffff3fffffff7fffb7fffffffffffffffffffff7ffffffffffffffffe7ffffffffffffefffff7fffffff7fbfff7fffffffffffffffffffffffffdfffff7fffffffffffffffffdfffffffffff7fffff1fffffffffffffdfffffffffffffffffffbfbfffeffffffffffefffffffffffffffe7fffffffffffffdfcfffffffffffffffffff7ffffffffffbfffeffffffffffffffffffffffffffffffff7feffffffdffffff7ffffffffffeffffffffeffffdfefffffffffffffffffffffffffffffffffffffdffffdf7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffffff37fffffffffffffffffffffffff7ffe7bfffff9fffffffffffffffffffffbfeffeff7fffffff7fffffffdffffeffbffffffffffffffffffffbfffffffffffffffffffffffdff7fffffffffffffffffffffffff7fffffbffffffffffffffffffe7fffffff7ffffffffffffeffffffffffffff7fffffffffdffffffeffffffffffffffffffbffffffffffffdffffffffffffffff3fff7ffeffffffffffffffffffffffffffffffffffffffdfffffffffffefffffffffffffffffffffffff3ffffffffffeffbfff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffe7fffffffffffffffffffffffbfffffffb7ffffffffffffbffffffff7fffcfff7ffffffffffffffffffffffefbf7ffffffffffffffff37f7f7e7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7bfffffffff7fffffffffffffffffffffbfff7fffffffffffffffffffffffffffbfefffffffffffffffffffff3fffffffffff7fffffdfffffffffffffffffffb7ffffffffbfbfffdffffe7feffffffdffbfff7ffffffffffcffffffffdffffcfe7ffffffffeffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffff7ffffffffffbfffffffef7fffffffffff9fff7fffff9fff9ffffffffff7ffbfffffffffffffdfffffffff3ffff7ffffffffffffffffffffffbfff3ffffffefffffffffffeffffffffffffffbfbffffffefdffbfff7fffffffffcffe7fffffffefffbfffffdffffffffffffffffe7fffffffffff9e3ffffffffe7fff9fffffdfffffffffffffffffffffffffffdff7ffffdeffffffbfffbffffffffffffff7ffffffbfffffffffffff7f7f9ffff7fdffffff3ffdfffffffffffffffffffff7ffffffffdfffffffef7fff7fffffffffff3f6fffff7f7fdfffcfffffffffffffdfffffbfffffbfffffffffffffffffffffffffffbf7fffffffffffffffbfeffefffe7fffffffffffff7fffffffffff7ffffffbffffffffffffffffffffffefbf7fff7fbfffffefffef7ffffff7ffffffffffffffffffffefffffffffffffffffffff7ff7ffffffffffefff7fdfffffffffff7ffffffffffffffffffffe7ffffeffffffffffffc7ffffffffffbfff7fffffff3ffffffffffffffffffffffffffffff77ffffffffefffffffffffffff7ffffffffdfffffffdfffffffff7fffffffffffff3fdfffffffffff7fffffffff7ffeffffcffdffffffffffffffffffffffbfff7fffdfffffffffffff7fbfffffffffff7fffffffffffffdffffffffffffffffffdfedfffe7fffffeffffffffffffff7fffffffffbffffffffffffff7e7ffffffffffffeffffff7fbffffffffffdfffffdfff7fffbffffbffffff9ff67fff7fffffbfffffffffffffffffffffff7fffffffefff7ffffffffe3effffffffffffffffffffffeffffefeff7fdfffffffffffffffefffffffffff7fff7ffffffeffffffffffffdfffffffffffbfffffffff7fffffffffffffdfffff7fff9fffffdfbfff7fffbfff3ff67fffffffffffe7bfffff7fffff3fbfffffffffff3fffffffffff3fdfffdfdffbfefffffffffffbffffffffbf7fffffffffff7fffffdeffffff9fbffffffffffeffff3fffffffffffff6efcffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffbfffffff7f7ffffbffffffffffffefffffffdfffffffffb7f77ffffff7fffffff7ffffff7fffffbfffffffffffffffff7fffdf3fffffffbffffe7fffffffffffffff87ff7ffffff7ffffffffffffffffffffffffffffdffff77fffffdfff7fffbffffdfffffffff9fffffffffe7ffffeffffffffffffc79fffffffffdfffffffff7fffffb7ef7ffbffffff3fffffdfffdffffdfffffffcf7ffffffffffffffdfffffffffffff7ffffffffffffffffffffff7ff7f1fbfffdffffffff9ffffff7fffffffbfffff7fffff7ffffbfffffffe3fffffbfffffff3fffffefffdffffff7ffff7fefffff3fffffffffffffffffffffdfff9fbfffffbfffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffbffffffff77fffffffffffdffffffffffffff7dffeff3fffffffffffffffffbffe67ffffc7bfff7ffffffffffbffdfffffff7ffffefffeffffbfbfffbfffffffffffdfffefdfff7fdfffffffffffffffffdf9fffffffffffffffbfffffffffffbffffff7ffffffffbfffffffbfffcfffffff7ffbffffffe7ffffbeffdffeffffffffffffff7ffffffffffffffffffffffff7ffffffffffffff7fffffffffff7fffdffffffffdfffeffffffffffffffff7fe77ffffffffcffffffbfffdfff9fffffffffffffffeffffffffffffffffdffffffff3fffffdeffffbffffffffffbdf3fffffff7ffdffffffff1fffffffdfffbf7f77ffffffffffffffdfffffffffffffefffff377fbfbfffffffffffffffff3fffffffbfff1ffffffe7fffffffffffffffffffffb7ffffdfffffffffff8fffb3ffffff7ffffffffbfffff7dffe7fffffffefffffffffffffdfbfefffffffffffffffbfff7ffffffe7effffffffffdffffffdffff71fffffffffffdffffffffffff7fff7fffff6ffeff7fffffffffffffffddffff7ffffdbffffffffffffe7fffdf7fffdfffffbfff7fffffffffff7fdfffffffffbffffcffffff3fffdfffff7ffffffffffffffffedf3fffefffffefdfffff7fffffffbffffff7ffff7f7ffffffeffffff7ffffffefedfffffffffefffffffffbfbfff7ffffedfbfb7dfcf7fffffffffffffffffffdfdfffffffffffffbf9fffb77fdfffffefffffffffffff1fffffbfffffdfffffffffffffffffffffffffff3fbdfffeffffffdfff7ff7fffffe7fffeffffffffd9f3ffffffffffffffefffffffeffffffeff7fffffffffffffeffffffffffffffbff7fffeffff8fffffffffbffffb7ffffffc7fbfdfcfffffff7fff3ffffffffb9ffffffff7ff3ffffffcffbf7fdfffffffdfffbffffffffffffffff7fffdffff7ffffffeffff7fffffffffffffffffff7ffffdffffffffffffffffffbffcfffffedfffffffbfdffdfffffffffffffbffeffeffffffffffffffffffffffdffffffefffcffffdf3fffffffffbfffffffffffdf7bb7ffefffbfeff7ffffffffff7fbfdefffffefbfbffffffffbffffffefffffffffffffffffffffffffffffffffffefffeff7fdffe7fefffffffbfffffffffffffffffbfffefff7ffffffff9efffbfffff87f9fff7ffffffff9fffffffffff3fffff7c7fffffffffffffffffffff7efffeffffffffffffffffffffffffdfffffff7fffffffeffffffbfeffffefeefffffffffffffbfeffbfffbffffffdffff7ffffffffffffdff6ffffffffffbfffeefffffffcfffffffffffffffff7cffffffff7edbffef7ffffffffffffffffe7f1fffffffffffffffffffbfffffffbffff7ffff7f3ffffcffffffffffffeffffefffeffffff8fffffffffbffcff7dffffffffe73fffffee7feffffffffffff73fbfffffffffffff7fbfffbfffff9ffffffffff7df1fff6fff8fee3fffffdfffffefffefffdffffffffffffffffb7f7fffffdf3f7ffffffdfe7fff6fffffffff9ffffffff7ffffffffffffbffeffff9fcef7ffffffffcfffffffff3fffffffffffffffffffffbfffefdfffbfffff7fbffffe6fbf9ffffffe7f9dff7ffffeffffbfbf77ffffbf7fffffffff877effbfffffffffffdf7eff7fdfbfff3fffffdfffffff7fffffdf3effefcfffefff3b7fffffffff7fffbfffedff7fffffffffdffffffef6fffffffbcffffffffffe1ffffffffbfbffff7ffffc7fffffffffffffffbffffe7fff9f3fffff9ffe3ffffffffffeffff87ffdfffef6fbbffffffffdfffbffefe7fbe7fffdfffffffbfdf3ffefffffff7ffff7fff7ffffffeffffffffffffffdfff7ffff8f7fff7fff7cc3ffff7feffff7f7ffdffffffffffffffffffffbfffffbffffffbffffffdfb7ffffffbffffffff7fffffffffffffff7ffffdf3fbffffefeffffffffffeffffeff7fffbfffffefdf3fbfffe7fffef7ffffff9feffffff7ddff3fffdffeffdfbeff3fffbfffffffffff0fffffff6fffffffff9fffffedffffffde37dffffffffffeff7ffffff7fffefbffffffffffffffffff9fff07dfffbfffcffffffffffffefffffffffef7fffffffffff77fb77fe7dfffefffdfffff7fbfcfefffffdfffffff7f7ffffffffff7ffcfffffed9ffffffffffffff63fbfffffff7fdf67ffffb7ffffbffffff7ffffffff1f7ffffffffd9fffffffdfffff7f7fffff9ffcfffffffefb7fffffffff7b3ffffffc7e7ffffeffffffff9fffff3ff7ffff9ffffffffefefffffffffffeffffff0fff87efffffffff7fbfc7ffffffffffffffffdfffffff1fffffffffff3f1fdffffe7e7fdf7effffdffffffff6ffffffffcffdfffffffefffffffffff7ffff7e7f7f7f7fbffbffffeffffeffff7fffff99fffffffff1ff3fffffffdfffffe7fffffffe7fffffffffffffbfffffcfdf9fbbfffffffffff79fbfffeffeffcfff7f7fff3ffe3fffff1ffffff6feffffff9f3fffffdfb7ffff3ffff67fefffffbfcfffff6c7ef7fe7fffffffffffffffffffffef9ffffffe7f3ffff3ffffffffff7fff6ffffe37feffffffffdffffeffff9f79ffeff7fefffdbbfeffffffff7ff3ffffffffffdfff7fffff3fffffdfffffbfffffefffdf9e7bf7ff9fe7ffdff7fffffffffff73fffff7f9f7fdefcfeffffbfffbf9fc3f7feffbffffffffeffe7fffffffcfc7e3fffffffffffffcfffdfffffffcfffffdf7f7fffff8fffffffffffff7ffdff7fff7ffeefffffffefffdffdbf1b9fdfffffff7ffffbf7fffffffff7ff3ffe7ffffffffffffb7fff1fdffffffffffefeff7ffef7ffffbffff7fffffcdf07fe7ef73dffffb7fb7fdfdfffdffeffe7ff9bffffdffe7f7fffffffefffffffeffffc7ff9feffffffffff8fbffffffffcdfffffefc71efffdffffffdfffffffff7fffb7bffffbfff7ffffeffffeff3f9ffb9bffffe7bfffe3ffffbfffffffdfbffffefffefffffee7ffdf9ffefffff9f8ffbfe7efbffeffffbffffffeffffffff7f7eff9fffffffffbfdf8f7ffeee3fffffbfdfffdfffff7fffffdfcf7fffdfffbb6e7ff87effdf8fdb9f9fffdfff3ffeffffffdfffffde3ffffffffffdff7e7ffd9fffbfffe3fc3ffffe7f7ffffffffeff7fcffffdf30ffbf77fffff7fe7ffbff3bfffffffefbffbfb9ffffffffe1bbfff7fffeffdfe1fbfffefffffffef7e7f7f9ff73fefff1fbfffde7ffeffff9f3fffefcfff87ff3fffffbfffffffff6fffb3ef7cfeffffbffff71eff3fbffffffeffdfefff1fbfdfbffffffffefffe7e7fb7dff63f9efffffffffffffeffff9f3eff1ff7fff7b7bfffe7ffffbe7fffc7ffb77fff9fefffffe7beffbfdfffffffffffffffff1e3f3fffbfff7f0eee7e7effb7dfff3defff7f77ffff8dfffff7bfdf7fcfcffffeff3fff7f9fffc1effffeefbffdfcdfffefffbfbffeef7ffbffffffcfffffffff1fedbfbfff7ffefffffe7fffdfffffffffffc3ffffdffffffffc1fff7ff3fff77c3fff1e3fffbfefe3fe7f37efffdffffffffb7ffe1ffffffffffffef63fff9e37f7ffbffff3feffcc6f7f3ffeffff7fbff7f87ed9d9fffffffbff7dfff7ffdefcffffffffe7fdb7fbf6fffffe3efdfefeffff3fffffbfbffffe7ccfffbfff1f1ff7ffbffdf7ffffdf7fff7fffb7bffff3fffbffdfdfff1ffeff9f7fbef77ffffdb7fbffbfff9fffffff9fbffe7ffeffff3fb73fb79fffdfffffffffffffefc3feff99ff7ff7ceefefffffffefffdf1ff7ffb67f98db777ff3bfb7fff7c6f77ffeffff7fffcf0c3ffbfefff9ff9fffffffff9fdb1edfffdff7ff7f79fdbfdf9fffc67e3fffffffffef7e7fff8ff7ffbfeffcfdfffe1f77fffff737ffff37ffffff8efffeffffdfffefffffbfbffffffedfcdbf33b7dffffdff9f3f3f7fffffceff07bfff7ff3fcffeffeff7feff73f6fff3fbfff1cdfff7ffb9bbf7c6fcfffefdffeffffffffffffbf77fff7fc7fdfee1fffbf3739dfffdf7f7b7f77fe7fff1fbff71fffffbffeff7f7fff8fffff3e1ffffffffffedfffdf7f9b87f79f7ffe679fbfffe7bfbfcfeffff7ffb7fffffeffcfff8f873fbff79bf0ff677fffffff7efb3fff9fff7e1cce7f7eff87ffbf3c7fdb7fffbe1f8ff8feff9bffffffbffffedffeff1f9ffffffffff6eff6ff7e03feffffcfbefecf87dfffff1fc7ff3fff7fdfffcffffb7fdfffffefdfff8fb7fefffffff3bcffffffffffcfb7fe3fbfffffec7ffd9fbf77efffc3f67f77bf3ffeffceff639fb67fe7fffbffe3eef7ffffdefbf7fffef777f8ce7f7ffb6f1fb7bf1f83ffe63ec6dffe1dbffbf37fffbbffdfffff7f3ffffffdbf03f7ff77ff9effffffffee3ffe03be3feffffeef7f7f6f1ffeffcfbefe71be3f8fefff7fdfb7fe1fffffffffdefbff1fceffff7fbf77fe7ffc7e7f77bfffbf3fcfffff3fbe7ffedffefd8e0fbfe7fefbffffff6ffe7fcfdffefc1fec7fe666ffef6fbf7f9e06cf1ff3ff8fbdd9dfe71fe7dfbf3fe3dbf79fffdcff31bfef0e3f63fefff7fc7fffffffdf1e03dedb33fff0de1efe763fc7df7fde1e70fffe3fffbfce7f7fbfc73fdffffffffffe1e7fffc7ff77bfff3737ef6f0e7e76ffbf0fffcf6ffe31bf7ff7fedfdd9fffffb7f6fdff9f3b1fff3fdfdfdf1c7ffc7f7e30ffeffeff777fb6377ffffe7efc719e671fbb9ffb3e7fc7b7ffff1fff7c3ffff9ff0f3ffff7fc7fcefe3fdfffdbf7c3f6cfb3187fc767b6f77e3eff7ff0ff783eff7f6fff07bfff3edffffffeef3f9ffec7f6df87ff8f3fffffce1dffe7bfffc7678ff3df8fff7f367fcfffe79bf7f7c6dff7ffffdfffffdf9edffe7f80fffe1eefff77ff8fff7f3fdbcf7ffe3dd99878dfff1ddfdf7ff1c3f8ff9bff1fffff7fff33fcffefff7e0feeffffff1cf6c786dff70f0fc7fe3ffffecff703b3ff7bdfefff6f1f03cfb63fd8ffefffff3e7fffdbfecf9f9fff7f9bfeff3c7ffffff77fffcfb06f7ef33ffe1ffffc639bb67ff61fffffe1cefe7fffdefbf77ffcfffe7efeff07ef6f67bbffdf1b7bfffd879fff39bfdfefff619ffffcff3fffffcfbffbbe1bc6fcffedbfff1e3fff7f9ff6073eff37dbeecf361fef3ccff779bfdf7e3fe7ffcf070fd9b7bfbf6ff3ffff867efe3bb7dfffcf9fe7ff3dfcfe7f77d9b6077bfdc7ff3c3e3fff1ffcf9fe3fbfbffe7fffdfffef3f9fffdfdffe1f7dfffe6effefefff6f0786ff1bff7bffff801fff3fc7df8f0fffdfff98fbd8df7dcfff8fbc1bdeffb37c7fff1effdf7fc3f6df37dfffde0e7fbe3fcfc0e3c0787ce3fe3ff7ffce6671bf363f9fffd9fffff7fe7fdfffff63fdfe06ffc6ef36ff76ffe787ffcfe7ee7f3e3cf6dfdf3ffff3ffbfb7cfff9f1ffeffc0ffdffb061efc6f7fbbc6fffffbff7e37f31fffdffeff6c1e3fcfff9fe7cfe6def780fb9fff7fcf6781ff339feff3fc7ecccf3fdfffcff7f7b6ff731f06e787b7fe0e3bc3dff6e37e3fe7bdeffec7dfbfbe1ff3d9feff3ff73edff79f18e18787ffe7fffdff7e3ffe07f363ffff8f7ffcc6360fffff18fff3bec7ef7ff8dffff0df9edbe01f1cfffe3fe7ff7fff9e667f301ff7dbbf3dfe663fdfdf0cff0366f8f18efbbffb0efff7c7ffb7cfffffef7f36c6fffff7cffee1bff7f30f06f7f631ff1ec3f31fe0fffeffe7ff8f1b0cc7b3b61ef0fdfbff3e607fdfdfbf78cce67f3f9ffb7e7f3edff7b7ff6fff3ffcf83f0e1f3ffc67f8fe77b6f67f1f03feff7f7f1ffbfb7ffeffffbefe7c370f6ff9bfb01f3bfbf3ffb67fb73e1f0e1f67e6dff606fe7f7bfeffffb3fe3bc6ff7fffbfb0c6fcff77f3f666363e3f1f1e3eff83ef01feef7bbefffe3ff66e0f330cdfb38f9f77fff0ffbfe37f3e3f3f78ff3bffff31fefe633e3f86077f7fe33b3f1c1c3f1bfdffe3ff9e3737787fdf07ff39deff7bdedf876df9fe0fff6effff7f8cfff01bf71f83fb9f98ff1ef6f7ff3f30def700fbdf1b3767ffbffe3bfcd83fbc7c33c6f0df0fff7fbe7f1f7f3e667f3f9f8f07f8061ffe63fefef78e7e7873d8360f8f73dee0ff3dbe7e1fee7f7bfe79e63e31ff9f07fe7fffb3ff6f7bc0ff0c0e00dbff9f7fff7c3f3600ff3807fe7fc6361bfb1b1eec67b9bfff0c3feff71cff0ecf373fc7ff3c183f3ef71bdfc60dc63ef0361f7f37ff3187ff3b1fc33ffdfe3cdf33dfff1f3c370e36731f06ff07b7be1e3e0cdf8e3f38ffcf833ffbc3d83fbf8c77cfe6fe3e337e1fe71b1edf79e73e1f9f8e7f1e3ffe33b773ffe33f9df7c03f61df671c79b33e07ff38feff3f87e61e1e1b7f9c1f9bffe7c33fff1ddc77c006f7f31f3c3e003f1fe70d9c0feee1b60ec03f7f861f60ffc7ffffdb3fee77b31f73cf6fff3f06cef3f71c19e7f661c01e00cc1ffcffe0fff7c33f1f00f8778d9ef1ff6ffc3c607f1fc7303fc07e633e199bbe7f001fe63fff3bff0ffffe37301f01ff7f18061e3ffe7e1b0fe63ec376defe3f7fbe6f833fe6183f0f0efc37f38677f76cf30e1e7f383e19fc0eeee73607c61e7f8cef8e0f363bc7c33efe37bdb770d80fff0606663f3e1b1be6ff63f987be1e79bcf9867f70f6cf0f30d87fed83f71f60f80d87633e7efffbe03be77e03be1e631c1fe60f703bffcffb1c00f0373fdb1cdf181e0f7bfe1f8fec3ec0f6603f1b1f3c63801f781bffdf360cc7ff8077038fc31e1e7f1f3ef9c36018c03e0cc0fedf3fefe6cc333fe7c0730c063d8770001fff7d9e6e3f763b1b707fc7bfb639861b7c7fe6fc36067f1b37001e6f9e77367bc30ffe773e667f33031fe63e01b9ee1b8ffffe1830637fd83700dfcc3f77381f1f7e183e07f03f006e7ec7be0eff0c183fe31e3c00033fdb371bdf3e07373f0f03de183606631fc660c0c1be0ef33edf03de0efe060737c373181fcc37301b1f031c01be07f01b1860071fbe07b60c1b601f18fc0663331b03181fce3f601f07007e033607e33f36631f00fe3fc73e03031f06d833e733db031e07c03fe0fb07187f007e01e63818600607800ec63f1f761f07fc1807371b001807331ec03f37001e00f60c073630000601f00fc73e07601f0cce0607001b001e03831f033807781e01ce060001bb661f01f01fde0c1b761f00cc1803003b001803301f803f30181f033001830c30601f0f301fdb3e183e1f0f001f033303781e03001fc0fb007e07000000060003761f033007c63f03361f0f001e0033030718033007c03f0000060f3006000e03601f0e3007c61e0300180e0306001803061f06000786dc000007030001860c03619f000003861c03001807031b031803631b03000380db00601b070061860003619b07800386c603001806031b06c0036318c3000306c003600600007806600360060003180700031800180318030303 := by
    dsimp only [result,raw,build,go,mask,cap]
    decide +kernel
  have mem : result.testBit n = true := cert ▸ hmem
  change (raw ||| ((raw <<< 1) &&& mask)).testBit n = true at mem
  rw [Nat.testBit_or, Bool.or_eq_true] at mem
  rcases mem with hm | hm
  · obtain ⟨L,hp,ho,hv⟩ := hs n hm
    exact ⟨0,L,by decide,fun p h => let a := hp p h; ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.2⟩,
      ho,by simpa only [Nat.zero_add] using hv⟩
  · simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨L,hp,ho,hv⟩ := hs _ hm.1.2
    exact ⟨1,L,by decide,fun p h => let a := hp p h; ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.2⟩,
      ho,by rw [hv, Nat.add_comm, Nat.sub_add_cancel hm.1.1]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/proofs/oeis-a393024.R1.H2.lean#L23-L51 (via LTS Wiki)
private theorem decorate_small {T : List (ℕ × ℕ)} {δ : ℕ}
    (hne : T ≠ []) (hd : δ ≤ 1)
    (hb : ∀ p ∈ T, 2 ≤ p.1 ∧ 1 < p.2)
    (ho : T.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2)) :
    ∃ W, Rep (δ + (T.map (fun p => p.1 ^ p.2)).sum) W ∧ W.getLast? = T.getLast? := by
  cases T with
  | nil => contradiction
  | cons a t =>
    have hay := hb a (by simp)
    have hp : ∀ p ∈ a::t, 0 < p.1 ∧ 1 < p.2 :=
      fun p h => ⟨by have := (hb p h).1; omega, (hb p h).2⟩
    rcases Nat.eq_zero_or_pos δ with rfl | hpos
    · refine ⟨a::t, ⟨by simp,ho,hp,by simp,?_,?_⟩,rfl⟩
      · intro x h
        have h₁ := (List.cons.inj h).1
        have h₂ := congrArg Prod.fst h₁
        dsimp at h₂
        omega
      · intro x b M h
        have h₁ := (List.cons.inj h).1
        have h₂ := congrArg Prod.fst h₁
        dsimp at h₂
        omega
    · have hδ : δ = 1 := by omega
      refine ⟨(1,a.2+1)::a::t, ⟨by simp,?_,?_,by simp [hδ],?_,?_⟩,by simp⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_,ho⟩
        intro p hm
        have hbase := (hb p hm).1
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨by change 1 < p.1; omega, Nat.lt_succ_self _⟩
        · exact ⟨by change 1 < p.1; omega,
            Nat.lt_succ_of_lt ((List.pairwise_cons.mp ho).1 p hm).2⟩
      · intro p h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨Nat.zero_lt_one,by change 1 < a.2+1; omega⟩
        · exact hp p h
      · intro x h; simp at h
      · intro x b M h; cases h; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/proofs/oeis-a393029.R1.H1.lean#L78-L88 (via LTS Wiki)
private theorem small_mem_le_sum : ∀ (L : List (ℕ × ℕ)) (a : ℕ × ℕ), a ∈ L →
    a.1 ^ a.2 ≤ (L.map (fun a => a.1 ^ a.2)).sum := by
  intro L
  induction L with
  | nil => intro a ha; simp at ha
  | cons b t ih =>
    intro a ha
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · have := ih a h; omega

private theorem small_suffix {n q m δ : ℕ} {T : List (ℕ × ℕ)}
    (hs : m + q^2 = n) (hq : 2 ≤ q) (hc : m < q^3) (hd : δ ≤ 1)
    (hb : ∀ p ∈ T, 2 ≤ p.1 ∧ p.1 ≤ 40 ∧ 3 ≤ p.2 ∧ p.2 ≤ 15)
    (ho : T.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    (ht : δ + (T.map (fun p => p.1^p.2)).sum = m) :
    ∃ W, Rep n W ∧ W.getLast? = some (q,2) := by
  have small (p : ℕ × ℕ) (hp : p ∈ T) : p.1 < q := by
    by_contra! hh
    have h₁ := Nat.pow_le_pow_left hh 3
    have h₂ := Nat.pow_le_pow_right (by have := (hb p hp).1; omega : 0 < p.1) (hb p hp).2.2.1
    have h₃ := small_mem_le_sum T p hp
    omega
  have ord : (T ++ [(q,2)]).Pairwise (fun (a b : ℕ × ℕ) => a.1 < b.1 ∧ b.2 < a.2) := by
    rw [List.pairwise_append]
    refine ⟨ho,by simp,?_⟩
    intro p hp v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨small p hp,by have := (hb p hp).2.2.1; change 2 < p.2; omega⟩
  have pos : ∀ p ∈ (T ++ [(q,2)]), 2 ≤ p.1 ∧ 1 < p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨(hb p h).1,by have := (hb p h).2.2.1; omega⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨hq, (by decide : 1 < (2:ℕ))⟩
  obtain ⟨W,hw,hl⟩ := decorate_small (T := T ++ [(q,2)]) (by simp) hd pos ord
  have hn : δ + ((T ++ [(q,2)]).map (fun (p : ℕ × ℕ) => p.1^p.2)).sum = n := by
    simpa only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Nat.add_zero,← Nat.add_assoc,ht] using hs
  exact ⟨W,hn ▸ hw,by simpa using hl⟩

private theorem six_hits (y : ℕ → ℕ) (k j : ℕ) :
    let a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := Nat.rec (0,0,0,0,0,0) (fun i a =>
      let z := y i
      (a.1 ||| z, a.2.1 ||| (a.1 &&& z), a.2.2.1 ||| (a.2.1 &&& z),
       a.2.2.2.1 ||| (a.2.2.1 &&& z), a.2.2.2.2.1 ||| (a.2.2.2.1 &&& z), a.2.2.2.2.2 ||| (a.2.2.2.2.1 &&& z))) k
    a.2.2.2.2.2.testBit j = true → 6 ≤ ((Finset.range k).filter (fun i => (y i).testBit j = true)).card := by
  let scan (r : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := Nat.rec (0,0,0,0,0,0) (fun i a =>
      let z := y i
      (a.1 ||| z, a.2.1 ||| (a.1 &&& z), a.2.2.1 ||| (a.2.1 &&& z),
       a.2.2.2.1 ||| (a.2.2.1 &&& z), a.2.2.2.2.1 ||| (a.2.2.2.1 &&& z), a.2.2.2.2.2 ||| (a.2.2.2.2.1 &&& z))) r
  let hits (r : ℕ) := ((Finset.range r).filter (fun i => (y i).testBit j = true)).card
  have lift (r : ℕ) : hits (r+1) = hits r + (if (y r).testBit j = true then 1 else 0) := by
    by_cases hr : (y r).testBit j = true
    · simp [hits,Finset.range_add_one,Finset.filter_insert,hr]
    · simp [hits,Finset.range_add_one,Finset.filter_insert,hr]
  have all (r : ℕ) :
      ((scan r).1.testBit j = true → 1 ≤ hits r) ∧
      ((scan r).2.1.testBit j = true → 2 ≤ hits r) ∧
      ((scan r).2.2.1.testBit j = true → 3 ≤ hits r) ∧
      ((scan r).2.2.2.1.testBit j = true → 4 ≤ hits r) ∧
      ((scan r).2.2.2.2.1.testBit j = true → 5 ≤ hits r) ∧
      ((scan r).2.2.2.2.2.testBit j = true → 6 ≤ hits r) := by
    induction r with
    | zero => simp [scan]
    | succ r ih =>
      have step : scan (r+1) =
          ((scan r).1 ||| y r,
           (scan r).2.1 ||| ((scan r).1 &&& y r),
           (scan r).2.2.1 ||| ((scan r).2.1 &&& y r),
           (scan r).2.2.2.1 ||| ((scan r).2.2.1 &&& y r),
           (scan r).2.2.2.2.1 ||| ((scan r).2.2.2.1 &&& y r),
           (scan r).2.2.2.2.2 ||| ((scan r).2.2.2.2.1 &&& y r)) := rfl
      rw [step, lift]
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
      rcases ih with ⟨h1,h2,h3,h4,h5,h6⟩
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · rintro (h | h)
        · exact (h1 h).trans (Nat.le_add_right _ _)
        · rw [if_pos h]; omega
      · rintro (h | ⟨prev,cur⟩)
        · exact (h2 h).trans (Nat.le_add_right _ _)
        · rw [if_pos cur]; have := h1 prev; omega
      · rintro (h | ⟨prev,cur⟩)
        · exact (h3 h).trans (Nat.le_add_right _ _)
        · rw [if_pos cur]; have := h2 prev; omega
      · rintro (h | ⟨prev,cur⟩)
        · exact (h4 h).trans (Nat.le_add_right _ _)
        · rw [if_pos cur]; have := h3 prev; omega
      · rintro (h | ⟨prev,cur⟩)
        · exact (h5 h).trans (Nat.le_add_right _ _)
        · rw [if_pos cur]; have := h4 prev; omega
      · rintro (h | ⟨prev,cur⟩)
        · exact (h6 h).trans (Nat.le_add_right _ _)
        · rw [if_pos cur]; have := h5 prev; omega
  exact (all k).2.2.2.2.2

private theorem marked_square {S base q n : ℕ} (hb : base ≤ n)
    (hit : (let bits := S &&& ((1 <<< min 65536 (q^3))-1)
            if q^2 ≤ base then bits >>> (base-q^2) else bits <<< (q^2-base)
           ).testBit (n-base) = true) :
    q^2 ≤ n ∧ S.testBit (n-q^2) = true ∧ n-q^2 < q^3 := by
  let bits := S &&& ((1 <<< min 65536 (q^3))-1)
  change (if q^2 ≤ base then bits >>> (base-q^2) else bits <<< (q^2-base)).testBit (n-base) = true at hit
  have hg : q^2 ≤ n ∧ bits.testBit (n-q^2) = true := by
    by_cases h : q^2 ≤ base
    · rw [if_pos h,Nat.testBit_shiftRight,show base-q^2+(n-base)=n-q^2 by omega] at hit
      exact ⟨by omega,hit⟩
    · rw [if_neg h,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
      exact ⟨by omega,by simpa only [show n-base-(q^2-base)=n-q^2 by omega] using hit.2⟩
  obtain ⟨hqn, hbit⟩ := hg
  change (S &&& ((1 <<< min 65536 (q^3))-1)).testBit (n-q^2) = true at hbit
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hbit
  exact ⟨hqn,hbit.1,lt_of_lt_of_le hbit.2 (min_le_right _ _)⟩

private theorem six_suffixes {n k q0 j : ℕ} (y : ℕ → ℕ)
    (count : 6 ≤ ((Finset.range k).filter (fun i => (y i).testBit j = true)).card)
    (hrep : ∀ i, (y i).testBit j = true →
      ∃ W, Rep n W ∧ W.getLast? = some (q0+i,2)) : ways n ≠ 5 := by
  classical
  let F := (Finset.range k).filter (fun i => (y i).testBit j = true)
  have have_witness (i : F) : ∃ W, Rep n W ∧ W.getLast? = some (q0+i.val,2) :=
    hrep i (Finset.mem_filter.mp i.property).2
  choose f hf using have_witness
  have inj : Function.Injective f := by
    intro i₁ i₂ h
    have e := congrArg List.getLast? h
    rw [(hf i₁).2,(hf i₂).2] at e
    have hh := congrArg Prod.fst (Option.some.inj e)
    apply Subtype.ext
    dsimp at hh
    omega
  have subset : Set.range f ⊆ {L | Rep n L} := by
    rintro _ ⟨i,rfl⟩
    exact (hf i).1
  intro five
  change Set.ncard {L | Rep n L} = 5 at five
  have card := Set.ncard_le_ncard subset (Set.finite_of_ncard_pos (by omega))
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_coe, five] at card
  change 6 ≤ F.card at count
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_other {n : ℕ} (lo : 2880 ≤ n) (hi : n ≤ 4100000)
    (hn : n ∉ [3135,3199]) : ways n ≠ 5 := by
  let S : Nat := 0xbfffffffffffffffffffffffffffffffffffffffffbffffffbffffefffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffff7fffffffff7fffffffffffffffffffffffffffff7fffffffffde7fffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffffbfffffffffffffffffffff7fffff7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffff7fffffffffffffffffffffbffffeffffffffffdeffff7ffffffffffffffffffffffffff7ffffbffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffbfffff3fffffffffff7ddf7fffffffffffbf7fffffffff7fffffffffffffffffffffffffffffff7fffff9fffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfefbfffffff3fffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffbfdfffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffeffffffffbffeff7fffffffffffbfffffffffffffffff7fffffffffff7fffffffffff7fffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffbfffffffff3ffffffeffff7fffffffffffffffcfffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffff7f7fffffffffffff7f1f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffff9fef77fffffbfffffffbfffffffffffffffffffffdfffffbfffdfffffffffffffff3e7fffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffe6ffffffffffffffffffe7fffffffffbffffffffffbffffffffffffffffffffbffffe7fffffffffffff7ffffeffff7fffffffffffffffffdfffffbfffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffbfffffffffffffffffffff7ffffffeffffffffffffffffdffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffeffffffffffff7fffbffffffffffefffffffffffffffffffffffffffff79fffffffffffffffffffffffffffffffffffffffffff8ffffffffffffffffffffffeffffffffefffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffefffffff7ffffffffff3f3fff3fffffffffffdf73ffffffffffffdfffff7ffffffffffffffefffffffffffffbffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffefffffffffeffffffffffffffffffffffefffffffffbfff7fffffffffffffffffffffffffbfffffffffffffffff7fffdfffffffdfff9ffffefffffffe7ffffffffffeffffffffffffffffffdf7fffffffffffffffffffffffffffffdfffffffbfffffffffffffffffff7fffffffffffffffffffdeffbfff7fffffffffffffffffbefffffffffffffffffffffe7fffffffffffffffffffffffffffffb7ffffffefbfffffffffffdfffff9fffffffffff3fffffff7fffb7fffffffffffffffffffff7ffffffffffffffffe7ffffffffffffefffff7fffffff7fbfff7fffffffffffffffffffffffffdfffff7fffffffffffffffffdfffffffffff7fffff1fffffffffffffdfffffffffffffffffffbfbfffeffffffffffefffffffffffffffe7fffffffffffffdfcfffffffffffffffffff7ffffffffffbfffeffffffffffffffffffffffffffffffff7feffffffdffffff7ffffffffffeffffffffeffffdfefffffffffffffffffffffffffffffffffffffdffffdf7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffffff37fffffffffffffffffffffffff7ffe7bfffff9fffffffffffffffffffffbfeffeff7fffffff7fffffffdffffeffbffffffffffffffffffffbfffffffffffffffffffffffdff7fffffffffffffffffffffffff7fffffbffffffffffffffffffe7fffffff7ffffffffffffeffffffffffffff7fffffffffdffffffeffffffffffffffffffbffffffffffffdffffffffffffffff3fff7ffeffffffffffffffffffffffffffffffffffffffdfffffffffffefffffffffffffffffffffffff3ffffffffffeffbfff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffe7fffffffffffffffffffffffbfffffffb7ffffffffffffbffffffff7fffcfff7ffffffffffffffffffffffefbf7ffffffffffffffff37f7f7e7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7bfffffffff7fffffffffffffffffffffbfff7fffffffffffffffffffffffffffbfefffffffffffffffffffff3fffffffffff7fffffdfffffffffffffffffffb7ffffffffbfbfffdffffe7feffffffdffbfff7ffffffffffcffffffffdffffcfe7ffffffffeffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffff7ffffffffffbfffffffef7fffffffffff9fff7fffff9fff9ffffffffff7ffbfffffffffffffdfffffffff3ffff7ffffffffffffffffffffffbfff3ffffffefffffffffffeffffffffffffffbfbffffffefdffbfff7fffffffffcffe7fffffffefffbfffffdffffffffffffffffe7fffffffffff9e3ffffffffe7fff9fffffdfffffffffffffffffffffffffffdff7ffffdeffffffbfffbffffffffffffff7ffffffbfffffffffffff7f7f9ffff7fdffffff3ffdfffffffffffffffffffff7ffffffffdfffffffef7fff7fffffffffff3f6fffff7f7fdfffcfffffffffffffdfffffbfffffbfffffffffffffffffffffffffffbf7fffffffffffffffbfeffefffe7fffffffffffff7fffffffffff7ffffffbffffffffffffffffffffffefbf7fff7fbfffffefffef7ffffff7ffffffffffffffffffffefffffffffffffffffffff7ff7ffffffffffefff7fdfffffffffff7ffffffffffffffffffffe7ffffeffffffffffffc7ffffffffffbfff7fffffff3ffffffffffffffffffffffffffffff77ffffffffefffffffffffffff7ffffffffdfffffffdfffffffff7fffffffffffff3fdfffffffffff7fffffffff7ffeffffcffdffffffffffffffffffffffbfff7fffdfffffffffffff7fbfffffffffff7fffffffffffffdffffffffffffffffffdfedfffe7fffffeffffffffffffff7fffffffffbffffffffffffff7e7ffffffffffffeffffff7fbffffffffffdfffffdfff7fffbffffbffffff9ff67fff7fffffbfffffffffffffffffffffff7fffffffefff7ffffffffe3effffffffffffffffffffffeffffefeff7fdfffffffffffffffefffffffffff7fff7ffffffeffffffffffffdfffffffffffbfffffffff7fffffffffffffdfffff7fff9fffffdfbfff7fffbfff3ff67fffffffffffe7bfffff7fffff3fbfffffffffff3fffffffffff3fdfffdfdffbfefffffffffffbffffffffbf7fffffffffff7fffffdeffffff9fbffffffffffeffff3fffffffffffff6efcffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffbfffffff7f7ffffbffffffffffffefffffffdfffffffffb7f77ffffff7fffffff7ffffff7fffffbfffffffffffffffff7fffdf3fffffffbffffe7fffffffffffffff87ff7ffffff7ffffffffffffffffffffffffffffdffff77fffffdfff7fffbffffdfffffffff9fffffffffe7ffffeffffffffffffc79fffffffffdfffffffff7fffffb7ef7ffbffffff3fffffdfffdffffdfffffffcf7ffffffffffffffdfffffffffffff7ffffffffffffffffffffff7ff7f1fbfffdffffffff9ffffff7fffffffbfffff7fffff7ffffbfffffffe3fffffbfffffff3fffffefffdffffff7ffff7fefffff3fffffffffffffffffffffdfff9fbfffffbfffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffbffffffff77fffffffffffdffffffffffffff7dffeff3fffffffffffffffffbffe67ffffc7bfff7ffffffffffbffdfffffff7ffffefffeffffbfbfffbfffffffffffdfffefdfff7fdfffffffffffffffffdf9fffffffffffffffbfffffffffffbffffff7ffffffffbfffffffbfffcfffffff7ffbffffffe7ffffbeffdffeffffffffffffff7ffffffffffffffffffffffff7ffffffffffffff7fffffffffff7fffdffffffffdfffeffffffffffffffff7fe77ffffffffcffffffbfffdfff9fffffffffffffffeffffffffffffffffdffffffff3fffffdeffffbffffffffffbdf3fffffff7ffdffffffff1fffffffdfffbf7f77ffffffffffffffdfffffffffffffefffff377fbfbfffffffffffffffff3fffffffbfff1ffffffe7fffffffffffffffffffffb7ffffdfffffffffff8fffb3ffffff7ffffffffbfffff7dffe7fffffffefffffffffffffdfbfefffffffffffffffbfff7ffffffe7effffffffffdffffffdffff71fffffffffffdffffffffffff7fff7fffff6ffeff7fffffffffffffffddffff7ffffdbffffffffffffe7fffdf7fffdfffffbfff7fffffffffff7fdfffffffffbffffcffffff3fffdfffff7ffffffffffffffffedf3fffefffffefdfffff7fffffffbffffff7ffff7f7ffffffeffffff7ffffffefedfffffffffefffffffffbfbfff7ffffedfbfb7dfcf7fffffffffffffffffffdfdfffffffffffffbf9fffb77fdfffffefffffffffffff1fffffbfffffdfffffffffffffffffffffffffff3fbdfffeffffffdfff7ff7fffffe7fffeffffffffd9f3ffffffffffffffefffffffeffffffeff7fffffffffffffeffffffffffffffbff7fffeffff8fffffffffbffffb7ffffffc7fbfdfcfffffff7fff3ffffffffb9ffffffff7ff3ffffffcffbf7fdfffffffdfffbffffffffffffffff7fffdffff7ffffffeffff7fffffffffffffffffff7ffffdffffffffffffffffffbffcfffffedfffffffbfdffdfffffffffffffbffeffeffffffffffffffffffffffdffffffefffcffffdf3fffffffffbfffffffffffdf7bb7ffefffbfeff7ffffffffff7fbfdefffffefbfbffffffffbffffffefffffffffffffffffffffffffffffffffffefffeff7fdffe7fefffffffbfffffffffffffffffbfffefff7ffffffff9efffbfffff87f9fff7ffffffff9fffffffffff3fffff7c7fffffffffffffffffffff7efffeffffffffffffffffffffffffdfffffff7fffffffeffffffbfeffffefeefffffffffffffbfeffbfffbffffffdffff7ffffffffffffdff6ffffffffffbfffeefffffffcfffffffffffffffff7cffffffff7edbffef7ffffffffffffffffe7f1fffffffffffffffffffbfffffffbffff7ffff7f3ffffcffffffffffffeffffefffeffffff8fffffffffbffcff7dffffffffe73fffffee7feffffffffffff73fbfffffffffffff7fbfffbfffff9ffffffffff7df1fff6fff8fee3fffffdfffffefffefffdffffffffffffffffb7f7fffffdf3f7ffffffdfe7fff6fffffffff9ffffffff7ffffffffffffbffeffff9fcef7ffffffffcfffffffff3fffffffffffffffffffffbfffefdfffbfffff7fbffffe6fbf9ffffffe7f9dff7ffffeffffbfbf77ffffbf7fffffffff877effbfffffffffffdf7eff7fdfbfff3fffffdfffffff7fffffdf3effefcfffefff3b7fffffffff7fffbfffedff7fffffffffdffffffef6fffffffbcffffffffffe1ffffffffbfbffff7ffffc7fffffffffffffffbffffe7fff9f3fffff9ffe3ffffffffffeffff87ffdfffef6fbbffffffffdfffbffefe7fbe7fffdfffffffbfdf3ffefffffff7ffff7fff7ffffffeffffffffffffffdfff7ffff8f7fff7fff7cc3ffff7feffff7f7ffdffffffffffffffffffffbfffffbffffffbffffffdfb7ffffffbffffffff7fffffffffffffff7ffffdf3fbffffefeffffffffffeffffeff7fffbfffffefdf3fbfffe7fffef7ffffff9feffffff7ddff3fffdffeffdfbeff3fffbfffffffffff0fffffff6fffffffff9fffffedffffffde37dffffffffffeff7ffffff7fffefbffffffffffffffffff9fff07dfffbfffcffffffffffffefffffffffef7fffffffffff77fb77fe7dfffefffdfffff7fbfcfefffffdfffffff7f7ffffffffff7ffcfffffed9ffffffffffffff63fbfffffff7fdf67ffffb7ffffbffffff7ffffffff1f7ffffffffd9fffffffdfffff7f7fffff9ffcfffffffefb7fffffffff7b3ffffffc7e7ffffeffffffff9fffff3ff7ffff9ffffffffefefffffffffffeffffff0fff87efffffffff7fbfc7ffffffffffffffffdfffffff1fffffffffff3f1fdffffe7e7fdf7effffdffffffff6ffffffffcffdfffffffefffffffffff7ffff7e7f7f7f7fbffbffffeffffeffff7fffff99fffffffff1ff3fffffffdfffffe7fffffffe7fffffffffffffbfffffcfdf9fbbfffffffffff79fbfffeffeffcfff7f7fff3ffe3fffff1ffffff6feffffff9f3fffffdfb7ffff3ffff67fefffffbfcfffff6c7ef7fe7fffffffffffffffffffffef9ffffffe7f3ffff3ffffffffff7fff6ffffe37feffffffffdffffeffff9f79ffeff7fefffdbbfeffffffff7ff3ffffffffffdfff7fffff3fffffdfffffbfffffefffdf9e7bf7ff9fe7ffdff7fffffffffff73fffff7f9f7fdefcfeffffbfffbf9fc3f7feffbffffffffeffe7fffffffcfc7e3fffffffffffffcfffdfffffffcfffffdf7f7fffff8fffffffffffff7ffdff7fff7ffeefffffffefffdffdbf1b9fdfffffff7ffffbf7fffffffff7ff3ffe7ffffffffffffb7fff1fdffffffffffefeff7ffef7ffffbffff7fffffcdf07fe7ef73dffffb7fb7fdfdfffdffeffe7ff9bffffdffe7f7fffffffefffffffeffffc7ff9feffffffffff8fbffffffffcdfffffefc71efffdffffffdfffffffff7fffb7bffffbfff7ffffeffffeff3f9ffb9bffffe7bfffe3ffffbfffffffdfbffffefffefffffee7ffdf9ffefffff9f8ffbfe7efbffeffffbffffffeffffffff7f7eff9fffffffffbfdf8f7ffeee3fffffbfdfffdfffff7fffffdfcf7fffdfffbb6e7ff87effdf8fdb9f9fffdfff3ffeffffffdfffffde3ffffffffffdff7e7ffd9fffbfffe3fc3ffffe7f7ffffffffeff7fcffffdf30ffbf77fffff7fe7ffbff3bfffffffefbffbfb9ffffffffe1bbfff7fffeffdfe1fbfffefffffffef7e7f7f9ff73fefff1fbfffde7ffeffff9f3fffefcfff87ff3fffffbfffffffff6fffb3ef7cfeffffbffff71eff3fbffffffeffdfefff1fbfdfbffffffffefffe7e7fb7dff63f9efffffffffffffeffff9f3eff1ff7fff7b7bfffe7ffffbe7fffc7ffb77fff9fefffffe7beffbfdfffffffffffffffff1e3f3fffbfff7f0eee7e7effb7dfff3defff7f77ffff8dfffff7bfdf7fcfcffffeff3fff7f9fffc1effffeefbffdfcdfffefffbfbffeef7ffbffffffcfffffffff1fedbfbfff7ffefffffe7fffdfffffffffffc3ffffdffffffffc1fff7ff3fff77c3fff1e3fffbfefe3fe7f37efffdffffffffb7ffe1ffffffffffffef63fff9e37f7ffbffff3feffcc6f7f3ffeffff7fbff7f87ed9d9fffffffbff7dfff7ffdefcffffffffe7fdb7fbf6fffffe3efdfefeffff3fffffbfbffffe7ccfffbfff1f1ff7ffbffdf7ffffdf7fff7fffb7bffff3fffbffdfdfff1ffeff9f7fbef77ffffdb7fbffbfff9fffffff9fbffe7ffeffff3fb73fb79fffdfffffffffffffefc3feff99ff7ff7ceefefffffffefffdf1ff7ffb67f98db777ff3bfb7fff7c6f77ffeffff7fffcf0c3ffbfefff9ff9fffffffff9fdb1edfffdff7ff7f79fdbfdf9fffc67e3fffffffffef7e7fff8ff7ffbfeffcfdfffe1f77fffff737ffff37ffffff8efffeffffdfffefffffbfbffffffedfcdbf33b7dffffdff9f3f3f7fffffceff07bfff7ff3fcffeffeff7feff73f6fff3fbfff1cdfff7ffb9bbf7c6fcfffefdffeffffffffffffbf77fff7fc7fdfee1fffbf3739dfffdf7f7b7f77fe7fff1fbff71fffffbffeff7f7fff8fffff3e1ffffffffffedfffdf7f9b87f79f7ffe679fbfffe7bfbfcfeffff7ffb7fffffeffcfff8f873fbff79bf0ff677fffffff7efb3fff9fff7e1cce7f7eff87ffbf3c7fdb7fffbe1f8ff8feff9bffffffbffffedffeff1f9ffffffffff6eff6ff7e03feffffcfbefecf87dfffff1fc7ff3fff7fdfffcffffb7fdfffffefdfff8fb7fefffffff3bcffffffffffcfb7fe3fbfffffec7ffd9fbf77efffc3f67f77bf3ffeffceff639fb67fe7fffbffe3eef7ffffdefbf7fffef777f8ce7f7ffb6f1fb7bf1f83ffe63ec6dffe1dbffbf37fffbbffdfffff7f3ffffffdbf03f7ff77ff9effffffffee3ffe03be3feffffeef7f7f6f1ffeffcfbefe71be3f8fefff7fdfb7fe1fffffffffdefbff1fceffff7fbf77fe7ffc7e7f77bfffbf3fcfffff3fbe7ffedffefd8e0fbfe7fefbffffff6ffe7fcfdffefc1fec7fe666ffef6fbf7f9e06cf1ff3ff8fbdd9dfe71fe7dfbf3fe3dbf79fffdcff31bfef0e3f63fefff7fc7fffffffdf1e03dedb33fff0de1efe763fc7df7fde1e70fffe3fffbfce7f7fbfc73fdffffffffffe1e7fffc7ff77bfff3737ef6f0e7e76ffbf0fffcf6ffe31bf7ff7fedfdd9fffffb7f6fdff9f3b1fff3fdfdfdf1c7ffc7f7e30ffeffeff777fb6377ffffe7efc719e671fbb9ffb3e7fc7b7ffff1fff7c3ffff9ff0f3ffff7fc7fcefe3fdfffdbf7c3f6cfb3187fc767b6f77e3eff7ff0ff783eff7f6fff07bfff3edffffffeef3f9ffec7f6df87ff8f3fffffce1dffe7bfffc7678ff3df8fff7f367fcfffe79bf7f7c6dff7ffffdfffffdf9edffe7f80fffe1eefff77ff8fff7f3fdbcf7ffe3dd99878dfff1ddfdf7ff1c3f8ff9bff1fffff7fff33fcffefff7e0feeffffff1cf6c786dff70f0fc7fe3ffffecff703b3ff7bdfefff6f1f03cfb63fd8ffefffff3e7fffdbfecf9f9fff7f9bfeff3c7ffffff77fffcfb06f7ef33ffe1ffffc639bb67ff61fffffe1cefe7fffdefbf77ffcfffe7efeff07ef6f67bbffdf1b7bfffd879fff39bfdfefff619ffffcff3fffffcfbffbbe1bc6fcffedbfff1e3fff7f9ff6073eff37dbeecf361fef3ccff779bfdf7e3fe7ffcf070fd9b7bfbf6ff3ffff867efe3bb7dfffcf9fe7ff3dfcfe7f77d9b6077bfdc7ff3c3e3fff1ffcf9fe3fbfbffe7fffdfffef3f9fffdfdffe1f7dfffe6effefefff6f0786ff1bff7bffff801fff3fc7df8f0fffdfff98fbd8df7dcfff8fbc1bdeffb37c7fff1effdf7fc3f6df37dfffde0e7fbe3fcfc0e3c0787ce3fe3ff7ffce6671bf363f9fffd9fffff7fe7fdfffff63fdfe06ffc6ef36ff76ffe787ffcfe7ee7f3e3cf6dfdf3ffff3ffbfb7cfff9f1ffeffc0ffdffb061efc6f7fbbc6fffffbff7e37f31fffdffeff6c1e3fcfff9fe7cfe6def780fb9fff7fcf6781ff339feff3fc7ecccf3fdfffcff7f7b6ff731f06e787b7fe0e3bc3dff6e37e3fe7bdeffec7dfbfbe1ff3d9feff3ff73edff79f18e18787ffe7fffdff7e3ffe07f363ffff8f7ffcc6360fffff18fff3bec7ef7ff8dffff0df9edbe01f1cfffe3fe7ff7fff9e667f301ff7dbbf3dfe663fdfdf0cff0366f8f18efbbffb0efff7c7ffb7cfffffef7f36c6fffff7cffee1bff7f30f06f7f631ff1ec3f31fe0fffeffe7ff8f1b0cc7b3b61ef0fdfbff3e607fdfdfbf78cce67f3f9ffb7e7f3edff7b7ff6fff3ffcf83f0e1f3ffc67f8fe77b6f67f1f03feff7f7f1ffbfb7ffeffffbefe7c370f6ff9bfb01f3bfbf3ffb67fb73e1f0e1f67e6dff606fe7f7bfeffffb3fe3bc6ff7fffbfb0c6fcff77f3f666363e3f1f1e3eff83ef01feef7bbefffe3ff66e0f330cdfb38f9f77fff0ffbfe37f3e3f3f78ff3bffff31fefe633e3f86077f7fe33b3f1c1c3f1bfdffe3ff9e3737787fdf07ff39deff7bdedf876df9fe0fff6effff7f8cfff01bf71f83fb9f98ff1ef6f7ff3f30def700fbdf1b3767ffbffe3bfcd83fbc7c33c6f0df0fff7fbe7f1f7f3e667f3f9f8f07f8061ffe63fefef78e7e7873d8360f8f73dee0ff3dbe7e1fee7f7bfe79e63e31ff9f07fe7fffb3ff6f7bc0ff0c0e00dbff9f7fff7c3f3600ff3807fe7fc6361bfb1b1eec67b9bfff0c3feff71cff0ecf373fc7ff3c183f3ef71bdfc60dc63ef0361f7f37ff3187ff3b1fc33ffdfe3cdf33dfff1f3c370e36731f06ff07b7be1e3e0cdf8e3f38ffcf833ffbc3d83fbf8c77cfe6fe3e337e1fe71b1edf79e73e1f9f8e7f1e3ffe33b773ffe33f9df7c03f61df671c79b33e07ff38feff3f87e61e1e1b7f9c1f9bffe7c33fff1ddc77c006f7f31f3c3e003f1fe70d9c0feee1b60ec03f7f861f60ffc7ffffdb3fee77b31f73cf6fff3f06cef3f71c19e7f661c01e00cc1ffcffe0fff7c33f1f00f8778d9ef1ff6ffc3c607f1fc7303fc07e633e199bbe7f001fe63fff3bff0ffffe37301f01ff7f18061e3ffe7e1b0fe63ec376defe3f7fbe6f833fe6183f0f0efc37f38677f76cf30e1e7f383e19fc0eeee73607c61e7f8cef8e0f363bc7c33efe37bdb770d80fff0606663f3e1b1be6ff63f987be1e79bcf9867f70f6cf0f30d87fed83f71f60f80d87633e7efffbe03be77e03be1e631c1fe60f703bffcffb1c00f0373fdb1cdf181e0f7bfe1f8fec3ec0f6603f1b1f3c63801f781bffdf360cc7ff8077038fc31e1e7f1f3ef9c36018c03e0cc0fedf3fefe6cc333fe7c0730c063d8770001fff7d9e6e3f763b1b707fc7bfb639861b7c7fe6fc36067f1b37001e6f9e77367bc30ffe773e667f33031fe63e01b9ee1b8ffffe1830637fd83700dfcc3f77381f1f7e183e07f03f006e7ec7be0eff0c183fe31e3c00033fdb371bdf3e07373f0f03de183606631fc660c0c1be0ef33edf03de0efe060737c373181fcc37301b1f031c01be07f01b1860071fbe07b60c1b601f18fc0663331b03181fce3f601f07007e033607e33f36631f00fe3fc73e03031f06d833e733db031e07c03fe0fb07187f007e01e63818600607800ec63f1f761f07fc1807371b001807331ec03f37001e00f60c073630000601f00fc73e07601f0cce0607001b001e03831f033807781e01ce060001bb661f01f01fde0c1b761f00cc1803003b001803301f803f30181f033001830c30601f0f301fdb3e183e1f0f001f033303781e03001fc0fb007e07000000060003761f033007c63f03361f0f001e0033030718033007c03f0000060f3006000e03601f0e3007c61e0300180e0306001803061f06000786dc000007030001860c03619f000003861c03001807031b031803631b03000380db00601b070061860003619b07800386c603001806031b06c0036318c3000306c003600600007806600360060003180700031800180318030303
  let sd (base q : Nat) : Nat :=
    let coreBits := S &&& ((1 <<< (min 65536 (q^3))) - 1)
    if q^2 ≤ base then coreBits >>> (base - q^2)
    else coreBits <<< (q^2 - base)
  let scan (base q0 count : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
    Nat.rec (0,0,0,0,0,0) (fun i a =>
      let y := sd base (q0+i)
      (a.1 ||| y, a.2.1 ||| (a.1 &&& y), a.2.2.1 ||| (a.2.1 &&& y),
       a.2.2.2.1 ||| (a.2.2.1 &&& y), a.2.2.2.2.1 ||| (a.2.2.2.1 &&& y), a.2.2.2.2.2 ||| (a.2.2.2.2.1 &&& y))) count
  let ex : Nat := 2^3135 ||| 2^3199
  let blockCheck (base width q0 count : ℕ) : Bool :=
    let mask := (1 <<< width)-1
    decide (((((scan base q0 count).2.2.2.2.2) ||| (ex >>> base)) &&& mask) = mask)
  let winBase (i : ℕ) := 2880+65536*i
  let winWidth (i : ℕ) := min 65536 (4100001-winBase i)
  let winQ (i : ℕ) := max 2 ((winBase i-65535).sqrt)
  let winCount (i : ℕ) := (winBase i+winWidth i-1).sqrt+1-winQ i
  let check (i : ℕ) := blockCheck (winBase i) (winWidth i) (winQ i) (winCount i)
  have cert : (List.range 63).all check = true := by
    dsimp only [check,blockCheck,winCount,winQ,winWidth,winBase,scan,sd,S,ex]
    decide +kernel
  have accepted (base width q0 count : ℕ) (hq0 : 2 ≤ q0)
      (hb : base ≤ n) (hw : n-base < width)
      (ok : blockCheck base width q0 count = true) : ways n ≠ 5 := by
    have good := of_decide_eq_true ok
    have hmask : ((1 <<< width)-1 : ℕ).testBit (n-base) = true := by
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hw]
    have hex : ex.testBit n = false := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      simp only [ex,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    have bit := congrArg (fun v : ℕ => v.testBit (n-base)) good
    rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,show base+(n-base) = n by omega,
      hex,hmask,Bool.or_false,Bool.and_true] at bit
    let y (r : ℕ) := sd base (q0+r)
    have scan_count (b q k j : ℕ) : (scan b q k).2.2.2.2.2.testBit j = true →
        6 ≤ ((Finset.range k).filter (fun r => (sd b (q+r)).testBit j = true)).card :=
      six_hits (fun r => sd b (q+r)) k j
    apply six_suffixes (q0 := q0) y (scan_count base q0 count (n-base) bit)
    intro r hr
    obtain ⟨hqn,hs,hc⟩ := marked_square (S := S) (q := q0+r) hb hr
    obtain ⟨δ,L,hd,hl,ho,ht⟩ := small_core _ hs
    have hq : 2 ≤ q0+r := by omega
    exact small_suffix (T := L) (Nat.sub_add_cancel hqn) hq hc hd hl ho ht
  let i := (n-2880)/65536
  have h₁ : i < 63 := by dsimp only [i]; omega
  have checked : check i = true := List.all_eq_true.mp cert i (List.mem_range.mpr h₁)
  apply accepted (winBase i) (winWidth i) (winQ i) (winCount i) (le_max_left 2 _) _ _ checked
  · dsimp only [winBase,i]; omega
  · dsimp only [winWidth,winBase,i]; omega

private theorem not_five_of_six_rows {n : ℕ} (rows : List (List (ℕ × ℕ)))
    (count : rows.length = 6) (unique : rows.Nodup) (valid : ∀ L ∈ rows, Rep n L) :
    ways n ≠ 5 := by
  let f : Fin rows.length → List (ℕ × ℕ) := rows.get
  have hf : Function.Injective f := List.nodup_iff_injective_get.mp unique
  have sub : Set.range f ⊆ {L | Rep n L} := by
    rintro _ ⟨i, rfl⟩
    exact valid _ (List.get_mem _ _)
  intro four
  change Set.ncard {L | Rep n L} = 5 at four
  have h := Set.ncard_le_ncard sub (Set.finite_of_ncard_pos (by omega))
  rw [Set.ncard_range_of_injective hf, Nat.card_fin, count, four] at h
  omega

private theorem two_small {n : ℕ}
    (h : n ∈ [3135, 3199]) : ways n ≠ 5 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine not_five_of_six_rows [[(2, 7), (3, 4), (13, 3), (27, 2)],
      [(2, 7), (3, 5), (10, 3), (42, 2)],
      [(2, 8), (3, 6), (5, 3), (45, 2)],
      [(3, 6), (4, 4), (5, 3), (45, 2)],
      [(2, 10), (3, 5), (5, 4), (7, 3), (30, 2)],
      [(1, 12), (2, 11), (5, 3), (31, 2)]] rfl (by decide) ?_
    intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [OMA.S_oeis_a393032.Rep, List.pairwise_cons] <;> decide
  · refine not_five_of_six_rows [[(2, 8), (3, 3), (54, 2)],
      [(2, 8), (3, 5), (11, 3), (37, 2)],
      [(2, 9), (3, 5), (10, 3), (38, 2)],
      [(3, 5), (4, 4), (11, 3), (37, 2)],
      [(2, 8), (3, 5), (4, 4), (10, 3), (38, 2)],
      [(2, 10), (3, 5), (4, 4), (10, 3), (26, 2)]] rfl (by decide) ?_
    intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [OMA.S_oeis_a393032.Rep, List.pairwise_cons] <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a393028.R1.H1.lean#L284-L292 (via LTS Wiki)
private theorem bit_of_tail {x start width n : ℕ}
    (h : x >>> start = (1 <<< width)-1) (h₁ : start ≤ n) (h₂ : n < start+width) :
    x.testBit n = true := by
  have hb := congrArg (fun a : ℕ => a.testBit (n-start)) h
  change (x >>> start).testBit (n-start) = ((1 <<< width)-1).testBit (n-start) at hb
  rw [Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one] at hb
  have he : start + (n-start) = n := by omega
  rw [he, decide_eq_true (by omega : n-start < width)] at hb
  exact hb


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a393028.R1.H1.lean#L75-L77 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a393028.R1.H1.lean#L79-L91 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a393028.R1.H1.lean#L142-L172 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a393028.R1.H1.lean#L174-L176 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a393028.R1.H1.lean#L191-L200 (via LTS Wiki)
/- In the indicated interval, removing zero or one leaves a sum of powers
with bases from 3 to 150 and exponents from 3 to 12. The bit mask records
existence. Processing a base once enforces strict increase of bases. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefix_cover (n : ℕ) (hn : 3125328 ≤ n) (hcap : n ≤ 100000000) :
    ∃ (δ : ℕ) (L : List (ℕ × ℕ)), δ ≤ 1 ∧
      (∀ p ∈ L, 3 ≤ p.1 ∧ p.1 ≤ 150 ∧ 3 ≤ p.2 ∧ p.2 ≤ 12) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      δ + (L.map (fun p => p.1 ^ p.2)).sum = n := by
  let cap : ℕ := 100000000
  let band (b : ℕ) := if b ≤ 20 then cap else if b ≤ 40 then 40000000 else 12000000
  let bmask (b : ℕ) := (1 <<< (band b + 1)) - 1
  let mask := (1 <<< (cap + 1)) - 1
  let go (b e prev cur : ℕ) (xs : List ℕ) : List ℕ :=
    xs.foldr (fun v next e prev cur =>
      let z := cur ||| (if b^e ≤ band b ∧ e ≤ 12 then (prev <<< (b^e)) &&& bmask b else 0)
      (v ||| z) :: next (e+1) v z) (fun _ _ _ => []) e prev cur
  let build (j : ℕ) : List ℕ := Nat.rec (List.replicate 10 1)
    (fun k prev => go (150-k) 3 1 0 prev) j
  let raw := (build 148).getLastD 1
  let result := raw ||| ((raw <<< 1) &&& mask)
  let Valid (b e m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
    (∀ p ∈ L, b ≤ p.1 ∧ p.1 ≤ 150 ∧ 3 ≤ p.2 ∧ p.2 ≤ e ∧ p.2 ≤ 12) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (L.map (fun p => p.1^p.2)).sum = m
  let Sound (b e x : ℕ) : Prop := ∀ m, x.testBit m = true → ∃ L, Valid b e m L
  let Row (b e : ℕ) (xs : List ℕ) : Prop :=
    xs.foldr (fun x tail k => Sound b k x ∧ tail (k+1)) (fun _ => True) e
  have mono {b e b' e' x : ℕ} (h : Sound b e x) (hb : b' ≤ b) (he : e ≤ e') :
      Sound b' e' x := by
    intro m hm
    obtain ⟨L,hl,hs,hv⟩ := h m hm
    exact ⟨L,fun p hp => let ⟨h1,h2,h3,h4,h5⟩ := hl p hp;
      ⟨hb.trans h1,h2,h3,h4.trans he,h5⟩,hs,hv⟩
  have one (b e : ℕ) : Sound b e 1 := by
    intro m hm
    have hm0 : m = 0 := by
      rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hm
      omega
    subst m
    exact ⟨[],by simp [Valid]⟩
  have merge {b e x y : ℕ} (hx : Sound b e x) (hy : Sound b e y) :
      Sound b e (x ||| y) := by
    intro m hm
    rw [Nat.testBit_or, Bool.or_eq_true] at hm
    exact hm.elim (hx m) (hy m)
  have shift {b e x : ℕ} (h : Sound (b+1) (e-1) x) (hb : b ≤ 150)
      (he : 3 ≤ e) (he' : e ≤ 12) : Sound b e ((x <<< (b^e)) &&& bmask b) := by
    intro m hm
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨L,hp,hs,hv⟩ := h _ hm.1.2
    refine ⟨(b,e)::L, ?_, ?_, ?_⟩
    · intro p hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨le_rfl,hb,he,le_rfl,he'⟩
      · obtain ⟨h1,h2,h3,h4,h5⟩ := hp p hj
        exact ⟨by omega,h2,h3,by omega,h5⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun p hj => let v := hp p hj;
        ⟨by change b < p.1; omega,by change p.2 < e; omega⟩,hs⟩
    · simp only [List.map_cons,List.sum_cons,hv]
      omega
  have goSound (b : ℕ) (hb : b ≤ 150) (xs : List ℕ) (e prev cur : ℕ)
      (he : 3 ≤ e) (hp : Sound (b+1) (e-1) prev) (hc : Sound b (e-1) cur)
      (hx : Row (b+1) e xs) : Row b e (go b e prev cur xs) := by
    induction xs generalizing e prev cur with
    | nil => trivial
    | cons x xs ih =>
      change Sound (b+1) e x ∧ Row (b+1) (e+1) xs at hx
      let z := cur ||| (if b^e ≤ band b ∧ e ≤ 12 then (prev <<< (b^e)) &&& bmask b else 0)
      have hz : Sound b e z := by
        dsimp only [z]
        apply merge (mono hc le_rfl (by omega))
        split
        next h => exact shift hp hb he h.2
        next => intro m hm; simp at hm
      change Sound b e (x ||| z) ∧ Row b (e+1) (go b (e+1) x z xs)
      exact ⟨merge (mono hx.1 (by omega) le_rfl) hz,
        ih (e+1) x z (by omega) (by simpa using hx.1) (by simpa using hz) hx.2⟩
  have init (b e k : ℕ) : Row b e (List.replicate k 1) := by
    induction k generalizing e with
    | zero => trivial
    | succ k ih => exact ⟨one b e,ih (e+1)⟩
  have rows (j : ℕ) (hj : j ≤ 148) : Row (151-j) 3 (build j) := by
    induction j with
    | zero => exact init 151 3 10
    | succ j ih =>
      have ha : 151 - (j+1) = 150-j := by omega
      have hb : 150-j+1 = 151-j := by omega
      rw [ha]
      refine goSound (150-j) (by omega) (build j) 3 1 0 le_rfl (one _ _) ?_ ?_
      · intro m hm; simp at hm
      · rw [hb]; exact ih (by omega)
  have last (b e : ℕ) (xs : List ℕ) (h : Row b e xs) :
      ∃ e', Sound b e' (xs.getLastD 1) := by
    induction xs generalizing e with
    | nil => exact ⟨e,one b e⟩
    | cons x xs ih =>
      change Sound b e x ∧ Row b (e+1) xs at h
      cases xs with
      | nil => exact ⟨e,h.1⟩
      | cons y ys =>
        simpa only [List.getLastD_eq_getLast?,List.getLast?_cons_cons] using ih (e+1) h.2
  have all_last (j : ℕ) (hj : j ≤ 148) : ∃ e, Sound (151-j) e ((build j).getLastD 1) :=
    last (151-j) 3 (build j) (rows j hj)
  obtain ⟨e,hs⟩ := all_last 148 (by decide)
  rw [show 151 - 148 = 3 by decide] at hs
  change Sound 3 e raw at hs
  have cert : result >>> 3125328 = (1 <<< 96874673)-1 := by
    dsimp only [result,raw,build,go,mask,bmask,band,cap]
    decide +kernel
  have mem : result.testBit n = true := bit_of_tail cert hn (hcap.trans_lt (by decide : 100000000 < 3125328 + 96874673))
  change (raw ||| ((raw <<< 1) &&& mask)).testBit n = true at mem
  rw [Nat.testBit_or, Bool.or_eq_true] at mem
  rcases mem with hm | hm
  · obtain ⟨L,hp,ho,hv⟩ := hs n hm
    exact ⟨0,L,by decide,fun p h => let a := hp p h; ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.2⟩,
      ho,by simpa only [Nat.zero_add] using hv⟩
  · simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨L,hp,ho,hv⟩ := hs _ hm.1.2
    exact ⟨1,L,by decide,fun p h => let a := hp p h; ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.2⟩,
      ho,by rw [hv, Nat.add_comm, Nat.sub_add_cancel hm.1.1]⟩
/-- Prefixes with a prescribed exponent at base two. -/
private theorem tagged_prefix (r e : ℕ) (el : 13 ≤ e) (hl : 3125328 ≤ r-2^e) (hh : r-2^e ≤ 100000000) :
      ∃ L : List (ℕ × ℕ), (Rep r L ∧ ∀ p ∈ L, p.1 ≤ 150 ∧ 3 ≤ p.2) ∧
        (L.find? (fun p => p.1 == 2)).map Prod.snd = some e := by
    have ht : 2^e ≤ r := by omega
    obtain ⟨δ,L,hd,hs,ho,hm⟩ := prefix_cover (r-2^e) hl hh
    have ord : ((2,e)::L).Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) := by
      apply List.pairwise_cons.mpr
      refine ⟨?_,ho⟩
      intro p hp
      obtain ⟨b,_,_,x⟩ := hs p hp
      exact ⟨by change 2 < p.1; omega,by change p.2 < e; omega⟩
    have bounds : ∀ p ∈ (2,e)::L, p.1 ≤ 150 ∧ 3 ≤ p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨by norm_num,by change 3 ≤ e; omega⟩
      · exact ⟨(hs p hp).2.1,(hs p hp).2.2.1⟩
    have positive : ∀ p ∈ (2,e)::L, 0 < p.1 ∧ 1 < p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨by norm_num,by change 1 < e; omega⟩
      · have a := (hs p hp).1
        have b := (hs p hp).2.2.1
        omega
    by_cases hz : δ = 0
    · refine ⟨(2,e)::L,⟨⟨by simp,ord,positive,?_,?_,?_⟩,bounds⟩,by simp [List.find?]⟩
      · change 2^e + (L.map (fun p => p.1^p.2)).sum = r
        omega
      · intro x h
        simp at h
      · intro x b M h
        simp at h
    · have hd' : δ = 1 := by omega
      refine ⟨(1,e+1)::(2,e)::L, ⟨⟨by simp,?_,?_,?_,?_,?_⟩,?_⟩,
        by simp [List.find?]⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_,ord⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by norm_num,by change e < e+1; omega⟩
        · obtain ⟨b,_,_,x⟩ := hs p hp
          exact ⟨by change 1 < p.1; omega, by change p.2 < e+1; omega⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by norm_num,by change 1 < e+1; omega⟩
        · exact positive p hp
      · simp only [List.map_cons,List.sum_cons,one_pow]
        omega
      · intro x h
        simp at h
      · intro x b M h
        cases h
        rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by norm_num,by change 3 ≤ e+1; omega⟩
        · exact bounds p hp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/reductions/oeis-a393028.R1.lean#L80-L97 (via LTS Wiki), adapted from @minimumnz.
private theorem square_window {n : ℕ} (lo : 3148129 ≤ n) (hi : n ≤ 2346175715651569) :
    ∃ b r : ℕ, 150 < b ∧ 3125328 ≤ r ∧ r ≤ 100000000 ∧ n=r+b^2 := by
  let z := (n-3125328).sqrt
  have hz : z^2 ≤ n-3125328 := by simpa only [pow_two,z] using Nat.sqrt_le (n-3125328)
  have hu : n-3125328 < (z+1)^2 := by simpa only [pow_two,z,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (n-3125328)
  have hz' : 151 ≤ z := by
    by_contra! h
    have h' : z+1 ≤ 151 := by omega
    have := Nat.pow_le_pow_left h' 2
    norm_num at this
    omega
  by_cases cut : 48437337 ≤ z
  · have a := Nat.pow_le_pow_left cut 2
    norm_num at a
    exact ⟨48437337,n-48437337^2,by decide,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  · refine ⟨z,n-z^2,by omega,by omega,?_,by omega⟩
    have := (show (z+1)^2=z^2+2*z+1 by ring)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/reductions/oeis-a393028.R1.lean#L24-L56 (via LTS Wiki), adapted from @minimumnz.
private theorem append_large_square {r q : ℕ} {L : List (ℕ × ℕ)}
    (h : Rep r L) (hq : 150 < q) (bounds : ∀ a ∈ L, a.1 ≤ 150 ∧ 3 ≤ a.2) :
    Rep (r + q ^ 2) (L ++ [(q, 2)]) := by
  obtain ⟨hn, ho, hp, hs, hone, hfirst⟩ := h
  refine ⟨by simp, ?_, ?_, by simp [hs], ?_, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨ho, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    have := bounds a ha
    exact ⟨by omega, by omega⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hp a h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by omega, (by decide : 1 < (2 : ℕ))⟩
  · intro x eq
    have size := congrArg List.length eq
    simp only [List.length_append, List.length_singleton] at size
    exact (hn (List.length_eq_zero_iff.mp (by omega))).elim
  · intro x b M eq
    cases L with
    | nil => contradiction
    | cons a T =>
      cases T with
      | nil =>
        have ha : a = (1, x) := (List.cons.inj eq).1
        subst a
        have ex := hone x rfl
        have lo := (bounds (1,x) (by simp)).2
        omega
      | cons v U =>
        obtain ⟨rfl, he⟩ := List.cons.inj eq
        have hv : v = b := (List.cons.inj he).1
        subst v
        exact hfirst x b U rfl


/-- Subtracting the chosen power of two first leaves freedom to choose the
square separately for each exponent. Thus the six squares need not coincide. -/
private theorem shifted_witness (n e : ℕ) (he : 13 ≤ e)
    (hl : 3148129 ≤ n-2^e) (hh : n-2^e ≤ 2346175715651569) :
    ∃ L : List (ℕ × ℕ), Rep n L ∧
      (L.find? (fun p => p.1 == 2)).map Prod.snd = some e := by
  obtain ⟨q,r,hq,hr,hr',heq⟩ := square_window hl hh
  obtain ⟨L,⟨hv,hb⟩,htag⟩ := tagged_prefix (r+2^e) e he (by omega) (by omega)
  have hn : n = (r+2^e)+q^2 := by omega
  refine ⟨L ++ [(q,2)],hn ▸ append_large_square hv hq hb,?_⟩
  have hne : q ≠ 2 := by omega
  have htest : (q == 2) = false := by simpa using hne
  rw [List.find?_append]
  simpa only [List.find?, htest, Option.or_none] using htag

private theorem middle_not_five {n : ℕ} (hl : 3410273 ≤ n) (hh : n ≤ 2416544459829233) : ways n ≠ 5 := by
  let e : ℕ := if n ≤ 2346175715659761 then 13 else 46
  have each (i : Fin 6) : ∃ L : List (ℕ × ℕ), Rep n L ∧
      (L.find? (fun p => p.1 == 2)).map Prod.snd = some (e+i.val) := by
    have hi : i.val ≤ 5 := by omega
    by_cases small : n ≤ 2346175715659761
    · have h : e = 13 := by simp [e,small]
      apply shifted_witness n (e+i.val) (by omega)
      · have hu : e+i.val ≤ 18 := by omega
        have p := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hu
        norm_num at p
        omega
      · have lu : 13 ≤ e+i.val := by omega
        have p := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) lu
        norm_num at p
        omega
    · have h : e = 46 := by simp [e,small]
      apply shifted_witness n (e+i.val) (by omega)
      · have hu : e+i.val ≤ 51 := by omega
        have p := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hu
        norm_num at p
        omega
      · have lu : 46 ≤ e+i.val := by omega
        have p := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) lu
        norm_num at p
        omega
  choose f hf ht using each
  have inj : Function.Injective f := by
    intro i j h
    have h' := ht i
    rw [h, ht j] at h'
    apply Fin.ext
    simpa using h'.symm
  have sub : Set.range f ⊆ {L | Rep n L} := by rintro _ ⟨i,rfl⟩; exact hf i
  intro five
  change Set.ncard {L | Rep n L} = 5 at five
  have bound := Set.ncard_le_ncard sub (Set.finite_of_ncard_pos (by omega))
  rw [Set.ncard_range_of_injective inj, Nat.card_fin, five] at bound
  omega


/-- Every translate of the checked interval by a square of base greater than
150 admits six distinct representations, distinguished by the exponent at base two. -/
private theorem square_translate_not_five {q r : ℕ} (hq : 150 < q)
    (hl : 3387472 ≤ r) (hu : r ≤ 100008192) : ways (r + q^2) ≠ 5 := by
  have each (i : Fin 6) : ∃ L : List (ℕ × ℕ),
      (Rep r L ∧ ∀ p ∈ L, p.1 ≤ 150 ∧ 3 ≤ p.2) ∧
      (L.find? (fun p => p.1 == 2)).map Prod.snd = some (13+i.val) := by
    apply tagged_prefix r (13+i.val) (by omega)
    · have hi : 13+i.val ≤ 18 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp
      omega
    · have hi : 13 ≤ 13+i.val := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp
      omega
  choose f hf ht using each
  let g (i : Fin 6) := f i ++ [(q,2)]
  have inj : Function.Injective g := by
    intro i j h
    have e : f i = f j := List.append_cancel_right h
    have tag := ht i
    rw [e, ht j] at tag
    apply Fin.ext
    simpa using tag.symm
  have sub : Set.range g ⊆ {L | Rep (r+q^2) L} := by
    rintro _ ⟨i,rfl⟩
    exact append_large_square (hf i).1 hq (hf i).2
  intro five
  change Set.ncard {L | Rep (r+q^2) L} = 5 at five
  have bound := Set.ncard_le_ncard sub (Set.finite_of_ncard_pos (by omega))
  rw [Set.ncard_range_of_injective inj, Nat.card_fin, five] at bound
  omega

-- The raw-sum decomposition and cardinal bound adapt the A393031 reduction
-- by sturdy4days, https://lefttosolve.com/r/75361.

private theorem finite_raw (n : ℕ) :
    {L : List (ℕ × ℕ) | Rep n L ∧ ∀ p ∈ L, 2 ≤ p.1}.Finite := by
  let down (p : Fin (n+1) × Fin (n+1)) : ℕ × ℕ := (p.1.val,p.2.val)
  apply ((List.finite_length_le (Fin (n+1) × Fin (n+1)) n).image (List.map down)).subset
  rintro L ⟨hrep, hbase⟩
  obtain ⟨_, _, hpos, hsum, _⟩ := hrep
  let w (p : ℕ × ℕ) := p.1 ^ p.2
  have bound (p : ℕ × ℕ) (hp : p ∈ L) : p.1 ≤ n ∧ p.2 ≤ n := by
    have hw : w p ≤ (L.map w).sum := List.le_sum_of_mem (List.mem_map_of_mem hp)
    change (L.map w).sum = n at hsum
    rw [hsum] at hw
    dsimp [w] at hw
    have hb := hbase p hp
    obtain ⟨hb', he⟩ := hpos p hp
    have a := Nat.pow_le_pow_right hb' (show 1 ≤ p.2 by omega)
    rw [pow_one] at a
    have b := (Nat.lt_two_pow_self (n := p.2)).le.trans (Nat.pow_le_pow_left hb p.2)
    exact ⟨a.trans hw, b.trans hw⟩
  let lift (p : {q // q ∈ L}) : Fin (n+1) × Fin (n+1) :=
    (⟨p.val.1, Nat.lt_succ_of_le (bound _ p.property).1⟩,
     ⟨p.val.2, Nat.lt_succ_of_le (bound _ p.property).2⟩)
  refine ⟨L.attach.map lift, ?_, ?_⟩
  · change (L.attach.map lift).length ≤ n
    rw [List.length_map, List.length_attach, ← hsum, ← List.length_map (f:=w)]
    apply List.length_le_sum_of_one_le
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact Nat.pow_pos (hpos q hq).1
  · simp only [List.map_map]
    change L.attach.map Subtype.val = L
    exact List.attach_map_subtype_val L

-- The insertion direction adapts the canonical decoration in A393028 to Rep.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a393028.R1.H1.lean#L220-L242 (via LTS Wiki)
private theorem prefix_rep {m : ℕ} {b : ℕ × ℕ} {T : List (ℕ × ℕ)} :
    Rep (m+1) ((1,b.2+1)::b::T) ↔
      Rep m (b::T) ∧ ∀ q ∈ b::T, 2 ≤ q.1 := by
  constructor
  · rintro ⟨_, ord, pos, hs, _⟩
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ord
    have lower (q) (hq : q ∈ b::T) : 2 ≤ q.1 := (head q hq).1
    refine ⟨⟨by simp, tail, (fun q hq => pos q (.tail _ hq)), ?_, ?_, ?_⟩, lower⟩
    · change (1:ℕ)^(b.2+1) + ((b::T).map (fun p => p.1^p.2)).sum = m+1 at hs
      rw [one_pow] at hs
      omega
    · intro x e
      have := lower (1,x) (by rw [e]; simp)
      omega
    · intro x q V e
      have := lower (1,x) (by rw [e]; simp)
      omega
  · rintro ⟨⟨_, ord, pos, hs, _⟩, lower⟩
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ord⟩
      intro q hq
      refine ⟨lower q hq,?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := ((List.pairwise_cons.mp ord).1 q hq).2
        omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · have := (pos b (by simp)).2
        exact ⟨Nat.zero_lt_one,by omega⟩
      · exact pos q hq
    · change 1^(b.2+1) + ((b::T).map (fun p => p.1^p.2)).sum = m+1
      rw [one_pow, hs]
      omega
    · intro x h
      simp at h
    · intro x q V h
      have h₁ := congrArg Prod.snd (List.cons.inj h).1
      have hb := (List.cons.inj (List.cons.inj h).2).1
      simpa [← hb] using h₁.symm

private theorem ways_eq_raw_add (n : ℕ) (hn : 2 ≤ n) :
    let raw := fun k : ℕ => {L : List (ℕ × ℕ) | Rep k L ∧ ∀ p ∈ L, 2 ≤ p.1}
    ways n = (raw n).ncard + (raw (n-1)).ncard := by
  classical
  let raw := fun k : ℕ => {L : List (ℕ × ℕ) | Rep k L ∧ ∀ p ∈ L, 2 ≤ p.1}
  change ways n = (raw n).ncard + (raw (n-1)).ncard
  let adjoin (L : List (ℕ × ℕ)) := (1,((L.head?.map Prod.snd).getD 1)+1) :: L
  have eqn : n-1+1 = n := by omega
  have inj : Function.Injective adjoin := fun _ _ h => (List.cons.inj h).2
  have parts : {L | Rep n L} = raw n ∪ adjoin '' raw (n-1) := by
    ext L
    constructor
    · intro h
      change Rep n L at h
      cases L with
      | nil => exact False.elim (h.1 rfl)
      | cons a T =>
        by_cases one : a.1 = 1
        · right
          cases T with
          | nil =>
            have s := h.2.2.2.1
            simp [one] at s
            omega
          | cons b V =>
            have ha : a = (1,a.2) := Prod.ext one rfl
            have he := h.2.2.2.2.2 a.2 b V (by rw [←ha])
            have hhead : a = (1,b.2+1) := Prod.ext one he
            refine ⟨b::V, prefix_rep.mp ?_, ?_⟩
            · rw [eqn, ←hhead]
              exact h
            · change (1,b.2+1)::b::V = a::b::V
              rw [←hhead]
        · left
          refine ⟨h,?_⟩
          intro q hq
          have ha := (h.2.2.1 a (by simp)).1
          rcases List.mem_cons.mp hq with rfl | hq
          · omega
          · have := ((List.pairwise_cons.mp h.2.1).1 q hq).1
            omega
    · rintro (h | ⟨T,h,rfl⟩)
      · exact h.1
      · cases T with
        | nil => exact False.elim (h.1.1 rfl)
        | cons b V =>
          change Rep n ((1,b.2+1)::b::V)
          rw [←eqn]
          exact prefix_rep.mpr h
  have disj : Disjoint (raw n) (adjoin '' raw (n-1)) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨T,_,rfl⟩
    have := h.2 _ (List.mem_cons_self (a := (1,((T.head?.map Prod.snd).getD 1)+1)) (l := T))
    omega
  rw [ways, parts, Set.ncard_union_eq disj (finite_raw n) ((finite_raw (n-1)).image adjoin),
    Set.ncard_image_of_injective _ inj]

/-- Beyond the finite interval and outside the certified square translates,
each of the two adjacent residual sums admits two representations with all bases at least two. -/
def H1 : Prop := ∀ n : ℕ, 2416544459829233 < n →
  (∀ q r : ℕ, 150 < q → 3387472 ≤ r → r ≤ 100008192 → n ≠ r + q^2) →
  ∀ m : ℕ, (m = n ∨ m = n-1) →
    ∃ f : Fin 2 → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep m (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1

/-- Outside the same square translates, each of the adjacent sums admits
three raw representations, or one of the sums admits four. -/
def H2 : Prop :=
  let enough := fun (k m : ℕ) =>
    ∃ f : Fin k → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep m (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1
  ∀ n : ℕ, 2416544459829233 < n →
    (∀ q r : ℕ, 150 < q → 3387472 ≤ r → r ≤ 100008192 → n ≠ r + q^2) →
    (enough 3 n ∧ enough 3 (n-1)) ∨ enough 4 n ∨ enough 4 (n-1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393032.main := by
  intro two extra
  have tail_not_five (two : H1) (extra : H2) (n : ℕ)
      (hn : 2416544459829233 < n)
      (outside : ∀ q r : ℕ, 150 < q → 3387472 ≤ r → r ≤ 100008192 → n ≠ r + q^2) :
      ways n ≠ 5 := by
    let raw := fun m : ℕ => {L : List (ℕ × ℕ) | Rep m L ∧ ∀ p ∈ L, 2 ≤ p.1}
    have lower (k m : ℕ) (w : ∃ f : Fin k → List (ℕ × ℕ),
        Function.Injective f ∧ ∀ i, Rep m (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1) :
        k ≤ (raw m).ncard := by
      obtain ⟨f, hf, hw⟩ := w
      have sub : Set.range f ⊆ raw m := by
        rintro _ ⟨i,rfl⟩
        exact hw i
      have bound := Set.ncard_le_ncard sub (finite_raw m)
      rwa [Set.ncard_range_of_injective hf, Nat.card_fin] at bound
    have sum : ways n = (raw n).ncard + (raw (n-1)).ncard := ways_eq_raw_add n (by omega)
    have a := lower 2 n (two n hn outside n (Or.inl rfl))
    have b := lower 2 (n-1) (two n hn outside (n-1) (Or.inr rfl))
    rcases extra n hn outside with ⟨c,d⟩ | c | d
    · have := lower 3 n c
      have := lower 3 (n-1) d
      omega
    · have := lower 4 n c
      omega
    · have := lower 4 (n-1) d
      omega
  refine ⟨equality_2879, ?_⟩
  intro n five
  by_contra! above
  by_cases lo : n ≤ 4100000
  · by_cases special : n ∈ [3135, 3199]
    · exact two_small special five
    · exact small_other (by omega) lo special five
  by_cases hi : n ≤ 2416544459829233
  · exact middle_not_five (by omega) hi five
  apply tail_not_five two extra n (by omega) _ five
  intro q r hq hl hu h
  exact square_translate_not_five hq hl hu (h ▸ five)

end OMA.R_oeis_a393032_R2
