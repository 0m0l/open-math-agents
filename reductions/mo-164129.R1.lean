import OMAStatements.S_mo_164129

-- Reduction mo-164129.R1 of improving known bounds for Pierce expansions; cash prize
-- Credit: @MatthewTomas
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_164129_R1

/-- Small-remainder tiny-drop steps in the Pierce orbit of (a, b):
    those with (Nat.log 2 a)^2 < x <= sqrt(a) and relative drop (x - a % x) / x < 1 / Nat.log 2 a. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
    ((Finset.range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      L ^ 2 < x ∧ x ^ 2 ≤ a ∧ (x - a % x) * L < x)).card ≤ C * (Nat.log 2 a) ^ 2

/-- Large-remainder (small-quotient) tiny-drop steps in the Pierce orbit of (a, b):
    those with sqrt(a) < x < a / (Nat.log 2 a)^2 and relative drop (x - a % x) / x < 1 / Nat.log 2 a. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
    ((Finset.range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      a < x ^ 2 ∧ x * L ^ 2 < a ∧ (x - a % x) * L < x)).card ≤ C * (Nat.log 2 a) ^ 2

lemma P_zero (a : ℕ) : OMA.S_mo_164129.P a 0 = 0 := by
  unfold OMA.S_mo_164129.P
  simp

lemma P_pos (a b : ℕ) (hb : b ≠ 0) :
    OMA.S_mo_164129.P a b = 1 + OMA.S_mo_164129.P a (a % b) := by
  conv_lhs => unfold OMA.S_mo_164129.P
  simp [hb]

lemma P_le (a b : ℕ) : OMA.S_mo_164129.P a b ≤ b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b = 0
    · subst hb; simp [P_zero]
    · rw [P_pos a b hb]
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hih := ih (a % b) hlt
      omega

lemma iter_step_pos (a : ℕ) :
    ∀ k b : ℕ, k < OMA.S_mo_164129.P a b →
      0 < (fun y => if y = 0 then 0 else a % y)^[k] b := by
  intro k
  induction k with
  | zero =>
    intro b hk
    simp only [Function.iterate_zero, id_eq]
    by_contra h
    have hb : b = 0 := by omega
    subst hb
    rw [P_zero] at hk
    omega
  | succ k ih =>
    intro b hk
    have hb : b ≠ 0 := by
      intro h0
      subst h0
      rw [P_zero] at hk
      omega
    rw [P_pos a b hb] at hk
    rw [Function.iterate_succ_apply]
    simp only [hb, ↓reduceIte]
    exact ih (a % b) (by omega)

lemma iter_step_succ_eq (a b k : ℕ) (hk : k < OMA.S_mo_164129.P a b) :
    (fun y => if y = 0 then 0 else a % y)^[k + 1] b =
      a % ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  rw [Function.iterate_succ_apply']
  have hpos := iter_step_pos a k b hk
  simp [Nat.ne_of_gt hpos]

lemma iter_step_lt (a b k : ℕ) (hk : k < OMA.S_mo_164129.P a b) :
    (fun y => if y = 0 then 0 else a % y)^[k + 1] b <
      (fun y => if y = 0 then 0 else a % y)^[k] b := by
  rw [iter_step_succ_eq a b k hk]
  exact Nat.mod_lt a (iter_step_pos a k b hk)

lemma iter_step_strictAnti (a b : ℕ) :
    ∀ i j : ℕ, i < j → j ≤ OMA.S_mo_164129.P a b →
      (fun y => if y = 0 then 0 else a % y)^[j] b <
        (fun y => if y = 0 then 0 else a % y)^[i] b := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := iter_step_lt a b j (by omega)
    by_cases h : i = j
    · subst h; exact hstep
    · exact lt_trans hstep (ih (by omega) (by omega))

lemma iter_step_le_b (a b k : ℕ) (hk : k ≤ OMA.S_mo_164129.P a b) :
    (fun y => if y = 0 then 0 else a % y)^[k] b ≤ b := by
  by_cases h0 : k = 0
  · subst h0; simp
  · exact le_of_lt (iter_step_strictAnti a b 0 k (by omega) hk)

lemma div_strictMono_step (a x : ℕ) (hx : 0 < x) (hxa : x < a) (hmod : 0 < a % x) :
    a / x < a / (a % x) := by
  have hq : 1 ≤ a / x := Nat.div_pos (le_of_lt hxa) hx
  have hlt : a % x < x := Nat.mod_lt a hx
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  have hmul : (a / x + 1) * (a % x) ≤ a := by nlinarith
  have hle : a / x + 1 ≤ a / (a % x) := (Nat.le_div_iff_mul_le hmod).mpr (by nlinarith)
  omega

lemma div_iter_strictMono (a b : ℕ) (hb : b < a) :
    ∀ i j : ℕ, i < j → j < OMA.S_mo_164129.P a b →
      a / ((fun y => if y = 0 then 0 else a % y)^[i] b) <
        a / ((fun y => if y = 0 then 0 else a % y)^[j] b) := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hjP : j < OMA.S_mo_164129.P a b := by omega
    have hxpos : 0 < (fun y => if y = 0 then 0 else a % y)^[j] b := iter_step_pos a j b hjP
    have hxlt : (fun y => if y = 0 then 0 else a % y)^[j] b < a :=
      lt_of_le_of_lt (iter_step_le_b a b j (le_of_lt hjP)) hb
    have hmodpos : 0 < a % ((fun y => if y = 0 then 0 else a % y)^[j] b) := by
      rw [← iter_step_succ_eq a b j hjP]
      exact iter_step_pos a (j + 1) b hj
    have hstep : a / ((fun y => if y = 0 then 0 else a % y)^[j] b) <
        a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] b) := by
      rw [iter_step_succ_eq a b j hjP]
      exact div_strictMono_step a _ hxpos hxlt hmodpos
    by_cases h : i = j
    · subst h; exact hstep
    · exact lt_trans (ih (by omega) hjP) hstep

lemma card_bot_le (a b M : ℕ) :
    ((Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
      (fun y => if y = 0 then 0 else a % y)^[k] b ≤ M)).card ≤ M := by
  let S := (Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
    (fun y => if y = 0 then 0 else a % y)^[k] b ≤ M)
  have hinj : Set.InjOn (fun k => (fun y => if y = 0 then 0 else a % y)^[k] b) (S : Set ℕ) := by
    intro i hi j hj heq
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · exact absurd heq (ne_of_gt (iter_step_strictAnti a b i j hlt (le_of_lt hj.1)))
    · exact hEq
    · exact absurd heq (ne_of_lt (iter_step_strictAnti a b j i hgt (le_of_lt hi.1)))
  have hmaps : Set.MapsTo (fun k => (fun y => if y = 0 then 0 else a % y)^[k] b)
      (S : Set ℕ) ((Finset.Icc 1 M : Finset ℕ) : Set ℕ) := by
    intro k hk
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨iter_step_pos a k b hk.1, hk.2⟩
  calc S.card
      ≤ (Finset.Icc 1 M).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = M := by simp

lemma card_top_le (a b M : ℕ) (hb : b < a) :
    ((Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
      a ≤ (fun y => if y = 0 then 0 else a % y)^[k] b * M)).card ≤ M := by
  let S := (Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
    a ≤ (fun y => if y = 0 then 0 else a % y)^[k] b * M)
  have hinj : Set.InjOn (fun k => a / ((fun y => if y = 0 then 0 else a % y)^[k] b))
      (S : Set ℕ) := by
    intro i hi j hj heq
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · exact absurd heq (ne_of_lt (div_iter_strictMono a b hb i j hlt hj.1))
    · exact hEq
    · exact absurd heq (ne_of_gt (div_iter_strictMono a b hb j i hgt hi.1))
  have hmaps : Set.MapsTo (fun k => a / ((fun y => if y = 0 then 0 else a % y)^[k] b))
      (S : Set ℕ) ((Finset.Icc 1 M : Finset ℕ) : Set ℕ) := by
    intro k hk
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have hxpos : 0 < (fun y => if y = 0 then 0 else a % y)^[k] b := iter_step_pos a k b hk.1
    have hxlt : (fun y => if y = 0 then 0 else a % y)^[k] b < a :=
      lt_of_le_of_lt (iter_step_le_b a b k (le_of_lt hk.1)) hb
    refine ⟨Nat.div_pos (le_of_lt hxlt) hxpos, ?_⟩
    exact Nat.div_le_of_le_mul (by nlinarith [hk.2])
  calc S.card
      ≤ (Finset.Icc 1 M).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = M := by simp

lemma iter_decay_bound (a b L : ℕ) (hL : 1 ≤ L) :
    ∀ n : ℕ, n < OMA.S_mo_164129.P a b →
      (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) ≤
        (b : ℝ) * (1 - 1 / (L : ℝ)) ^
          ((Finset.range n).filter (fun k =>
            let x := (fun y => if y = 0 then 0 else a % y)^[k] b
            x ≤ (x - a % x) * L)).card := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hn
    have hnP : n < OMA.S_mo_164129.P a b := by omega
    have hih := ih hnP
    have hstep_eq := iter_step_succ_eq a b n hnP
    have hxpos := iter_step_pos a n b hnP
    have hmod_lt : a % ((fun y => if y = 0 then 0 else a % y)^[n] b) <
        (fun y => if y = 0 then 0 else a % y)^[n] b := Nat.mod_lt a hxpos
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have h1sub : (0 : ℝ) ≤ 1 - 1 / (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      rw [sub_nonneg, div_le_one hLpos]
      exact this
    rw [Finset.range_add_one, Finset.filter_insert]
    rw [hstep_eq]
    by_cases hbig : (fun y => if y = 0 then 0 else a % y)^[n] b ≤
        ((fun y => if y = 0 then 0 else a % y)^[n] b -
          a % ((fun y => if y = 0 then 0 else a % y)^[n] b)) * L
    · simp only [hbig, ↓reduceIte]
      have hnotin : n ∉ (Finset.range n).filter (fun k =>
          let x := (fun y => if y = 0 then 0 else a % y)^[k] b
          x ≤ (x - a % x) * L) := by simp
      rw [Finset.card_insert_of_notMem hnotin, pow_succ]
      have hnat : a % ((fun y => if y = 0 then 0 else a % y)^[n] b) * L +
          (fun y => if y = 0 then 0 else a % y)^[n] b ≤
          (fun y => if y = 0 then 0 else a % y)^[n] b * L := by
        have hsub : ((fun y => if y = 0 then 0 else a % y)^[n] b -
            a % ((fun y => if y = 0 then 0 else a % y)^[n] b)) * L +
            a % ((fun y => if y = 0 then 0 else a % y)^[n] b) * L =
            (fun y => if y = 0 then 0 else a % y)^[n] b * L := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hmod_lt)]
        omega
      have hreal : ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) ≤
          (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) * (1 - 1 / (L : ℝ)) := by
        have hcast : ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) * (L : ℝ) +
            (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) ≤
            (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) * (L : ℝ) := by
          exact_mod_cast hnat
        rw [mul_sub, mul_one, mul_one_div]
        have : ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) * (L : ℝ) ≤
            (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) * (L : ℝ) -
            (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) := by linarith
        have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
        calc ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ)
            = ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) * (L : ℝ) / (L : ℝ) := by
                field_simp [hLne]
          _ ≤ ((((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) * (L : ℝ) -
                (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ)) / (L : ℝ) :=
                div_le_div_of_nonneg_right this hLpos.le
          _ = (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) -
                (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) / (L : ℝ) := by
                field_simp [hLne]
      calc ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ)
          ≤ (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) * (1 - 1 / (L : ℝ)) := hreal
        _ ≤ ((b : ℝ) * (1 - 1 / (L : ℝ)) ^ _) * (1 - 1 / (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hih h1sub
        _ = (b : ℝ) * ((1 - 1 / (L : ℝ)) ^ _ * (1 - 1 / (L : ℝ))) := by ring
    · simp only [hbig, ↓reduceIte]
      have hle : ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) ≤
          (((fun y => if y = 0 then 0 else a % y)^[n] b : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hmod_lt
      exact le_trans hle hih

lemma card_large_drop_le (a b : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) :
    (((Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      x ≤ (x - a % x) * Nat.log 2 a)).card : ℝ) ≤
      (Nat.log 2 a : ℝ) * Real.log (a : ℝ) + 1 := by
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hPpos : 1 ≤ OMA.S_mo_164129.P a b := by
    rw [P_pos a b (by omega)]
    omega
  set m := OMA.S_mo_164129.P a b - 1
  have hm_eq : m + 1 = OMA.S_mo_164129.P a b := by omega
  set c := ((Finset.range m).filter (fun k =>
    let x := (fun y => if y = 0 then 0 else a % y)^[k] b
    x ≤ (x - a % x) * L)).card
  have hdecay := iter_decay_bound a b L (by omega) m (by omega)
  have hxm_pos : (1 : ℝ) ≤ (((fun y => if y = 0 then 0 else a % y)^[m] b : ℕ) : ℝ) := by
    exact_mod_cast iter_step_pos a m b (by omega)
  have h1sub_nonneg : (0 : ℝ) ≤ 1 - 1 / (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    rw [sub_nonneg, div_le_one hLpos]
    exact this
  have hexp_step : 1 - 1 / (L : ℝ) ≤ Real.exp (-(1 / (L : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (L : ℝ)))
    linarith
  have hexp_pow : (1 - 1 / (L : ℝ)) ^ c ≤ Real.exp (-(c : ℝ) / (L : ℝ)) := by
    calc (1 - 1 / (L : ℝ)) ^ c
        ≤ (Real.exp (-(1 / (L : ℝ)))) ^ c := pow_le_pow_left₀ h1sub_nonneg hexp_step c
      _ = Real.exp ((c : ℝ) * (-(1 / (L : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(c : ℝ) / (L : ℝ)) := by ring_nf
  have hbaR : (b : ℝ) < (a : ℝ) := by exact_mod_cast hba
  have hexp_pos : 0 < Real.exp (-(c : ℝ) / (L : ℝ)) := Real.exp_pos _
  have h1_lt : (1 : ℝ) < (a : ℝ) * Real.exp (-(c : ℝ) / (L : ℝ)) := by
    calc (1 : ℝ)
        ≤ (((fun y => if y = 0 then 0 else a % y)^[m] b : ℕ) : ℝ) := hxm_pos
      _ ≤ (b : ℝ) * (1 - 1 / (L : ℝ)) ^ c := hdecay
      _ ≤ (b : ℝ) * Real.exp (-(c : ℝ) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_pow (by positivity)
      _ < (a : ℝ) * Real.exp (-(c : ℝ) / (L : ℝ)) :=
            mul_lt_mul_of_pos_right hbaR hexp_pos
  have hexp_lt_a : Real.exp ((c : ℝ) / (L : ℝ)) < (a : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right h1_lt (Real.exp_pos ((c : ℝ) / (L : ℝ)))
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    have hzero : -(c : ℝ) / (L : ℝ) + (c : ℝ) / (L : ℝ) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hc_lt : (c : ℝ) / (L : ℝ) < Real.log (a : ℝ) := by
    rw [← Real.log_exp ((c : ℝ) / (L : ℝ))]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt_a
  have hc_bound : (c : ℝ) < (L : ℝ) * Real.log (a : ℝ) := by
    have := (div_lt_iff₀ hLpos).mp hc_lt
    linarith
  have hcard_le : ((Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      x ≤ (x - a % x) * L)).card ≤ c + 1 := by
    rw [← hm_eq, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le _ _
    · omega
  have hcard_leR : (((Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      x ≤ (x - a % x) * L)).card : ℝ) ≤ (c : ℝ) + 1 := by
    exact_mod_cast hcard_le
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_164129.main := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩
  refine ⟨((3 + (C1 : ℝ) + (C2 : ℝ)) / Real.log 2 ^ 2 + 1 / Real.log 2), ?_⟩
  intro a b hb1 hba
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (a : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (by omega : 2 ≤ a)
  have hlog2_sq_le : Real.log (2 : ℝ) ^ 2 ≤ Real.log (a : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlog2_pos.le hlog2_le 2
  have h1_le_ratio : (1 : ℝ) ≤ Real.log (a : ℝ) ^ 2 / Real.log (2 : ℝ) ^ 2 := by
    rw [one_le_div (pow_pos hlog2_pos 2)]
    exact hlog2_sq_le
  by_cases ha4 : 4 ≤ a
  · set L := Nat.log 2 a
    have hL_le : (L : ℝ) ≤ Real.log (a : ℝ) / Real.log (2 : ℝ) := by
      have hpow : (2 : ℝ) ^ L ≤ (a : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : a ≠ 0)
      have hlogpow : (L : ℝ) * Real.log (2 : ℝ) ≤ Real.log (a : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      exact (le_div_iff₀ hlog2_pos).mpr hlogpow
    have hL_sq_le : (L : ℝ) ^ 2 ≤ Real.log (a : ℝ) ^ 2 / Real.log (2 : ℝ) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hL_le 2
    let R := Finset.range (OMA.S_mo_164129.P a b)
    let Sbot := R.filter (fun k => (fun y => if y = 0 then 0 else a % y)^[k] b ≤ L ^ 2)
    let Stop := R.filter (fun k => a ≤ (fun y => if y = 0 then 0 else a % y)^[k] b * L ^ 2)
    let Slarge := R.filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      x ≤ (x - a % x) * L)
    let S1 := R.filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      L ^ 2 < x ∧ x ^ 2 ≤ a ∧ (x - a % x) * L < x)
    let S2 := R.filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      a < x ^ 2 ∧ x * L ^ 2 < a ∧ (x - a % x) * L < x)
    have hcover : R ⊆ Sbot ∪ (Stop ∪ (Slarge ∪ (S1 ∪ S2))) := by
      intro k hk
      set x := (fun y => if y = 0 then 0 else a % y)^[k] b
      by_cases hbot : x ≤ L ^ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hbot⟩)
      · apply Finset.mem_union_right
        by_cases htop : a ≤ x * L ^ 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, htop⟩)
        · apply Finset.mem_union_right
          by_cases hlg : x ≤ (x - a % x) * L
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hlg⟩)
          · apply Finset.mem_union_right
            have hbot' : L ^ 2 < x := by omega
            have htop' : x * L ^ 2 < a := by omega
            have hlg' : (x - a % x) * L < x := by omega
            by_cases hsq : x ^ 2 ≤ a
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hk, hbot', hsq, hlg'⟩)
            · have hsq' : a < x ^ 2 := by omega
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hk, hsq', htop', hlg'⟩)
    have hcard_nat : OMA.S_mo_164129.P a b ≤
        Sbot.card + Stop.card + Slarge.card + S1.card + S2.card := by
      have h1 := Finset.card_le_card hcover
      rw [Finset.card_range] at h1
      have u1 := Finset.card_union_le Sbot (Stop ∪ (Slarge ∪ (S1 ∪ S2)))
      have u2 := Finset.card_union_le Stop (Slarge ∪ (S1 ∪ S2))
      have u3 := Finset.card_union_le Slarge (S1 ∪ S2)
      have u4 := Finset.card_union_le S1 S2
      omega
    have hbot_le : Sbot.card ≤ L ^ 2 := card_bot_le a b (L ^ 2)
    have htop_le : Stop.card ≤ L ^ 2 := card_top_le a b (L ^ 2) hba
    have hlarge_le : (Slarge.card : ℝ) ≤ (L : ℝ) * Real.log (a : ℝ) + 1 :=
      card_large_drop_le a b ha4 hb1 hba
    have hsub_range : R ⊆ Finset.range b := Finset.range_mono (P_le a b)
    have hS1_le : S1.card ≤ C1 * L ^ 2 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub_range))
        (hC1 a b ha4 hb1 hba)
    have hS2_le : S2.card ≤ C2 * L ^ 2 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub_range))
        (hC2 a b ha4 hb1 hba)
    have hP_R : (OMA.S_mo_164129.P a b : ℝ) ≤
        (Sbot.card : ℝ) + (Stop.card : ℝ) + (Slarge.card : ℝ) + (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast hcard_nat
    have hbotR : (Sbot.card : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hbot_le
    have htopR : (Stop.card : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast htop_le
    have hS1R : (S1.card : ℝ) ≤ (C1 : ℝ) * (L : ℝ) ^ 2 := by exact_mod_cast hS1_le
    have hS2R : (S2.card : ℝ) ≤ (C2 : ℝ) * (L : ℝ) ^ 2 := by exact_mod_cast hS2_le
    have hLlog : (L : ℝ) * Real.log (a : ℝ) ≤ (1 / Real.log (2 : ℝ)) * Real.log (a : ℝ) ^ 2 := by
      have hloga_nonneg : 0 ≤ Real.log (a : ℝ) := le_trans hlog2_pos.le hlog2_le
      calc (L : ℝ) * Real.log (a : ℝ)
          ≤ (Real.log (a : ℝ) / Real.log (2 : ℝ)) * Real.log (a : ℝ) :=
              mul_le_mul_of_nonneg_right hL_le hloga_nonneg
        _ = (1 / Real.log (2 : ℝ)) * Real.log (a : ℝ) ^ 2 := by ring
    have hcoeff_nonneg : (0 : ℝ) ≤ 2 + (C1 : ℝ) + (C2 : ℝ) := by positivity
    have hL2_term : (2 + (C1 : ℝ) + (C2 : ℝ)) * (L : ℝ) ^ 2 ≤
        ((2 + (C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2) * Real.log (a : ℝ) ^ 2 := by
      calc (2 + (C1 : ℝ) + (C2 : ℝ)) * (L : ℝ) ^ 2
          ≤ (2 + (C1 : ℝ) + (C2 : ℝ)) * (Real.log (a : ℝ) ^ 2 / Real.log (2 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hL_sq_le hcoeff_nonneg
        _ = ((2 + (C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2) * Real.log (a : ℝ) ^ 2 := by ring
    calc (OMA.S_mo_164129.P a b : ℝ)
        ≤ (2 + (C1 : ℝ) + (C2 : ℝ)) * (L : ℝ) ^ 2 + (L : ℝ) * Real.log (a : ℝ) + 1 := by linarith
      _ ≤ ((2 + (C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2) * Real.log (a : ℝ) ^ 2 +
            (1 / Real.log (2 : ℝ)) * Real.log (a : ℝ) ^ 2 +
            Real.log (a : ℝ) ^ 2 / Real.log (2 : ℝ) ^ 2 := by linarith
      _ = ((3 + (C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2 + 1 / Real.log (2 : ℝ)) *
            Real.log (a : ℝ) ^ 2 := by ring
  · have hPle3 : (OMA.S_mo_164129.P a b : ℝ) ≤ 3 := by
      have : OMA.S_mo_164129.P a b ≤ 3 := le_trans (P_le a b) (by omega)
      exact_mod_cast this
    have hnonneg : (0 : ℝ) ≤ ((C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2 + 1 / Real.log (2 : ℝ) := by
      positivity
    have hsq_nonneg : 0 ≤ Real.log (a : ℝ) ^ 2 := sq_nonneg _
    calc (OMA.S_mo_164129.P a b : ℝ)
        ≤ 3 := hPle3
      _ ≤ 3 * (Real.log (a : ℝ) ^ 2 / Real.log (2 : ℝ) ^ 2) := by linarith
      _ = (3 / Real.log (2 : ℝ) ^ 2) * Real.log (a : ℝ) ^ 2 := by ring
      _ ≤ ((3 + (C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2 + 1 / Real.log (2 : ℝ)) *
            Real.log (a : ℝ) ^ 2 := by
          have : (3 / Real.log (2 : ℝ) ^ 2) ≤
              ((3 + (C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2 + 1 / Real.log (2 : ℝ)) := by
            have : (3 + (C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2 =
                3 / Real.log (2 : ℝ) ^ 2 + ((C1 : ℝ) + (C2 : ℝ)) / Real.log (2 : ℝ) ^ 2 := by ring
            linarith
          exact mul_le_mul_of_nonneg_right this hsq_nonneg

end OMA.R_mo_164129_R1
