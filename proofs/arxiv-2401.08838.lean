import OMAStatements.S_arxiv_2401_08838

-- Viral phylogenetics stairs2 balance index: unique maximality of binary echelon trees (arXiv:2401.08838 Thm 1)
-- Credit: @dr-jun

namespace OMA.P_arxiv_2401_08838

open OMA.S_arxiv_2401_08838 OMA.S_arxiv_2401_08838.BTree

private def K (n : ℕ) : ℕ := 2 ^ Nat.log 2 (n - 1)
private def E (n : ℕ) : ℚ := (be n).ratioSum

private lemma K_spec {n : ℕ} (hn : 2 ≤ n) : K n < n ∧ n ≤ 2 * K n := by
  have h1 := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
  rw [pow_succ] at h2; exact ⟨by unfold K; omega, by unfold K; omega⟩

private lemma leaves_pos (T : BTree) : 1 ≤ T.leaves := by
  induction T with | leaf => simp [leaves] | node _ _ hl hr => simp only [leaves]; omega

private lemma fb_spec (h : ℕ) : (fb h).leaves = 2 ^ h ∧ (fb h).ratioSum = (2 : ℚ) ^ h - 1 := by
  induction h with
  | zero => simp [fb, leaves, ratioSum]
  | succ h ih =>
    refine ⟨by simp [fb, leaves, ih.1, pow_succ]; ring, ?_⟩
    simp only [fb, ratioSum, ih.2, ih.1, min_self, max_self, div_self (by positivity : ((2 ^ h : ℕ) : ℚ) ≠ 0)]
    ring

private lemma be_le_one {n : ℕ} (hn : n ≤ 1) : be n = leaf := by rw [be]; simp [hn]

private lemma be_eq {n : ℕ} (hn : 2 ≤ n) : be n = node (fb (Nat.log 2 (n - 1))) (be (n - K n)) := by
  rw [be]; simp [show ¬n ≤ 1 by omega, K]

private lemma be_pow (e : ℕ) : be (2 ^ e) = fb e := by
  induction e with
  | zero => exact be_le_one le_rfl
  | succ e ih =>
    have hp := Nat.two_pow_pos e
    have hlog : Nat.log 2 (2 ^ (e + 1) - 1) = e :=
      Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_succ]; omega) (by omega)
    rw [be_eq (by rw [pow_succ]; omega), K, hlog, show 2 ^ (e + 1) - 2 ^ e = 2 ^ e by rw [pow_succ]; omega, ih]; rfl

private lemma leaves_be : ∀ n, 1 ≤ n → (be n).leaves = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases lt_or_ge n 2 with h | h
    · rw [be_le_one (by omega)]; simp [leaves]; omega
    · have hs := K_spec h; have hp : 0 < K n := Nat.two_pow_pos _
      rw [be_eq h, leaves, (fb_spec _).1, ih _ (by omega) (by omega)]
      show K n + (n - K n) = n; omega

private lemma E_add (e r : ℕ) (hr : r ≤ 2 ^ e) :
    E (2 ^ e + r) = (2 ^ e : ℚ) - 1 + E r + (r : ℚ) / (2 ^ e : ℚ) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
  · simp [E, be_pow, (fb_spec e).2, be_le_one (Nat.zero_le 1), ratioSum]
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [show 2 ^ e + 2 ^ e = 2 ^ (e + 1) by ring, E, E, be_pow, be_pow, (fb_spec _).2, (fb_spec _).2]
    push_cast; rw [div_self (by positivity : (2 : ℚ) ^ e ≠ 0)]; ring
  · have hlog : Nat.log 2 (2 ^ e + r - 1) = e :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    have h2 : 2 ≤ 2 ^ e + r := by have := Nat.one_le_two_pow (n := e); omega
    unfold E
    rw [be_eq h2, K, hlog, show 2 ^ e + r - 2 ^ e = r by omega, ratioSum, (fb_spec e).2, (fb_spec e).1,
      leaves_be r hr0, Nat.min_eq_right hr, Nat.max_eq_left hr]
    push_cast; ring

private lemma split_asym : ∀ n, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = n →
    E a + E b + ((min a b : ℕ) : ℚ) / ((max a b : ℕ) : ℚ) ≤ E n ∧
      (E a + E b + ((min a b : ℕ) : ℚ) / ((max a b : ℕ) : ℚ) = E n → max a b = K n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    suffices asym : ∀ a b : ℕ, 1 ≤ b → b ≤ a → a + b = n →
        E a + E b + (b : ℚ) / a ≤ E n ∧ (E a + E b + (b : ℚ) / a = E n → a = K n) by
      intro a b ha hb hab
      rcases le_total b a with h | h
      · rw [Nat.min_eq_right h, Nat.max_eq_left h]; exact asym a b hb h hab
      · rw [Nat.min_eq_left h, Nat.max_eq_right h, add_comm (E a)]
        exact asym b a ha h (by omega)
    intro a b hb hba hab
    have hn : 2 ≤ n := by omega
    obtain ⟨hk1, hk2⟩ := K_spec hn
    set e := Nat.log 2 (n - 1)
    set k := K n
    set j := n - k
    have hke : k = 2 ^ e := rfl
    have hEn : E n = (k : ℚ) - 1 + E j + (j : ℚ) / k := by
      simpa [hke, show 2 ^ e + j = n by omega] using E_add e j (by omega)
    rcases lt_trichotomy a k with hlt | rfl | hgt
    · obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := by
        cases h0 : e with
        | zero => simp [h0] at hke; omega
        | succ e' => exact ⟨e', rfl⟩
      set c := 2 ^ e'
      have hkc : k = 2 * c := by rw [hke, he', pow_succ]; ring
      have hc1 : 1 ≤ c := Nat.one_le_two_pow
      set q := a - c
      have hEa : E a = (c : ℚ) - 1 + E q + (q : ℚ) / c := by
        simpa [c, show 2 ^ e' + q = a by omega] using E_add e' q (by omega)
      have hEn2 : E n = 2 * (c : ℚ) - 1 + E j + (j : ℚ) / (2 * c) := by rw [hEn, hkc]; push_cast; ring
      have hc0 : (0 : ℚ) < c := by positivity
      have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
      have hca : (a : ℚ) = c + q := by exact_mod_cast (show a = c + q by omega)
      suffices hlt' : E a + E b + (b : ℚ) / a < E n from ⟨hlt'.le, fun h => absurd h hlt'.ne⟩
      rcases lt_or_ge b c with hbc | hbc
      · have hP := (ih (c + j) (by omega) b q hb (by omega) (by omega)).1
        have hEcj : E (c + j) = (c : ℚ) - 1 + E j + (j : ℚ) / c := by simpa [c] using E_add e' j (by omega)
        have hbqj : (b : ℚ) + q = c + j := by exact_mod_cast (show b + q = c + j by omega)
        have hT1 : (b : ℚ) / a ≤ (j : ℚ) / (2 * c) + 1 - (q : ℚ) / c := by
          rw [show (j : ℚ) / (2 * c) + 1 - (q : ℚ) / c = (j + 2 * c - 2 * q) / (2 * c) by field_simp,
            div_le_div_iff₀ ha0 (by positivity)]
          have : (j : ℚ) < q := by exact_mod_cast (show j < q by omega)
          have : (q : ℚ) < c := by exact_mod_cast (show q < c by omega)
          have : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
          nlinarith
        have hT2 : (j : ℚ) / c < ((min b q : ℕ) : ℚ) / ((max b q : ℕ) : ℚ) := by
          have : (j : ℚ) < q := by exact_mod_cast (show j < q by omega)
          have : (q : ℚ) < c := by exact_mod_cast (show q < c by omega)
          have : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
          have : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
          rcases le_total b q with h | h
          · rw [Nat.min_eq_left h, Nat.max_eq_right h, div_lt_div_iff₀ hc0 (by linarith)]; nlinarith
          · rw [Nat.min_eq_right h, Nat.max_eq_left h, div_lt_div_iff₀ hc0 (by linarith)]; nlinarith
        linarith
      · set r := b - c
        have hEb : E b = (c : ℚ) - 1 + E r + (r : ℚ) / c := by
          simpa [c, show 2 ^ e' + r = b by omega] using E_add e' r (by omega)
        have hPj : E q + E r + (r : ℚ) / q ≤ E j := by
          rcases Nat.eq_zero_or_pos r with h0 | h0
          · rw [h0, show q = j by omega]; simp [E, be_le_one (Nat.zero_le 1), ratioSum]
          · have h1 := (ih j (by omega) q r (by omega) h0 (by omega)).1
            rwa [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at h1
        have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
        have hr0 : (0 : ℚ) ≤ r := by positivity
        have hrq : (r : ℚ) ≤ q := by exact_mod_cast (show r ≤ q by omega)
        have hqc : (q : ℚ) < c := by exact_mod_cast (show q < c by omega)
        have hbr : (b : ℚ) = c + r := by exact_mod_cast (show b = c + r by omega)
        have hjqr : (j : ℚ) = q + r := by exact_mod_cast (show j = q + r by omega)
        have hI3 : (q : ℚ) / c + (r : ℚ) / c - (r : ℚ) / q + (c + r) / (c + q) < 1 + (q + r) / (2 * c) := by
          have hd : 0 < 2 * (c : ℚ) * q * (c + q) := by positivity
          have hid : 2 * (c : ℚ) * q * (c + q) * (1 + (q + r) / (2 * c) - (q / c + r / c - r / q + (c + r) / (c + q))) =
              (c - q) * (q ^ 2 + q * r + 2 * c * r) := by field_simp; ring
          have hpos : 0 < ((c : ℚ) - q) * (q ^ 2 + q * r + 2 * c * r) :=
            mul_pos (by linarith) (by nlinarith)
          nlinarith
        rw [hEa, hEb, hEn2, hca, hbr, hjqr]; linarith
    · have hbj : b = j := by omega
      have hEk : E k = (k : ℚ) - 1 := by simp [E, hke, be_pow, (fb_spec e).2]
      exact ⟨by rw [hEn, hEk, hbj], fun _ => rfl⟩
    · set p := a - k
      have hEa : E a = (k : ℚ) - 1 + E p + (p : ℚ) / k := by
        simpa [hke, show 2 ^ e + p = a by omega] using E_add e p (by omega)
      have hP := (ih j (by omega) p b (by omega) hb (by omega)).1
      have hnn : (0 : ℚ) ≤ ((min p b : ℕ) : ℚ) / ((max p b : ℕ) : ℚ) := by positivity
      have hlt' : (b : ℚ) / a < (b : ℚ) / k :=
        div_lt_div_of_pos_left (by exact_mod_cast (show 0 < b by omega))
          (by exact_mod_cast (Nat.two_pow_pos e)) (by exact_mod_cast hgt)
      have hjpb : (j : ℚ) = p + b := by exact_mod_cast (show j = p + b by omega)
      have hdiv : (j : ℚ) / k = (p : ℚ) / k + (b : ℚ) / k := by rw [hjpb, add_div]
      have hltS : E a + E b + (b : ℚ) / a < E n := by linarith
      exact ⟨hltS.le, fun h => absurd h hltS.ne⟩

private lemma tree_bound (T : BTree) :
    T.ratioSum ≤ E T.leaves ∧ (T.ratioSum = E T.leaves → Iso T (be T.leaves)) := by
  induction T with
  | leaf =>
    refine ⟨by simp [ratioSum, leaves, E, be_le_one le_rfl], fun _ => ?_⟩
    rw [show leaf.leaves = 1 from rfl, be_le_one le_rfl]; exact .leaf
  | node l r ihl ihr =>
    have hP := split_asym (l.leaves + r.leaves) l.leaves r.leaves (leaves_pos l) (leaves_pos r) rfl
    refine ⟨by simp only [ratioSum, leaves]; linarith [ihl.1, ihr.1, hP.1], fun heq => ?_⟩
    simp only [ratioSum, leaves] at heq ⊢
    have hmax := hP.2 (by linarith [ihl.1, ihr.1, hP.1])
    have Il := ihl.2 (by linarith [ihl.1, ihr.1, hP.1])
    have Ir := ihr.2 (by linarith [ihl.1, ihr.1, hP.1])
    set n := l.leaves + r.leaves
    rw [be_eq (by have := leaves_pos l; have := leaves_pos r; omega), ← be_pow]
    rcases le_total l.leaves r.leaves with h | h
    · rw [Nat.max_eq_right h] at hmax
      rw [show l.leaves = n - K n by omega] at Il; rw [hmax] at Ir; exact .swap Il Ir
    · rw [Nat.max_eq_left h] at hmax
      rw [show r.leaves = n - K n by omega] at Ir; rw [hmax] at Il; exact .node Il Ir

end OMA.P_arxiv_2401_08838

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_08838.main := by
  intro n hn
  open OMA.S_arxiv_2401_08838 OMA.S_arxiv_2401_08838.BTree OMA.P_arxiv_2401_08838 in
  refine ⟨leaves_be n hn, fun T hT => ?_⟩
  have hb := tree_bound T; rw [hT] at hb
  simp only [stairs2, hT, leaves_be n hn]
  split_ifs with h1
  · exact ⟨le_rfl, fun _ => hb.2 (by
      cases T with
      | leaf => simp [ratioSum, E, be_le_one h1]
      | node l r => have := leaves_pos l; have := leaves_pos r; simp [leaves] at hT; omega)⟩
  · have hp : (0 : ℚ) < (n : ℚ) - 1 := by
      have : (2 : ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    exact ⟨div_le_div_of_nonneg_right hb.1 hp.le, fun heq => hb.2 ((div_left_inj' hp.ne').mp heq)⟩
