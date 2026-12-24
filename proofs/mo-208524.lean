import OMAStatements.S_mo_208524
import Mathlib
namespace OMA_H_O
open Finset OMA.S_mo_208524 Filter Topology
abbrev BT := BinaryTree Unit
abbrev T (n : ℕ) : Finset BT := BinaryTree.treesOfNumNodesEq n
noncomputable abbrev cc (n : ℕ) : ℝ := (catalan n : ℝ)
noncomputable abbrev B (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ)

def occ (s : BT) : BT → ℕ
  | .nil => 0
  | .node a l r => (if s = .node a l r then 1 else 0) + occ s l + occ s r
def Q (s : BT) : BT → ℕ
  | .nil => 0
  | .node _ l r => Q s l + Q s r + occ s l * occ s r

lemma occ_zero (s t : BT) (h : t.numNodes < s.numNodes) : occ s t = 0 := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    simp only [BinaryTree.numNodes] at h
    have : s ≠ .node a l r := by
      rintro rfl
      simp [BinaryTree.numNodes] at h
    simp [occ, this, hl (by omega), hr (by omega)]

lemma mem_occ (s t : BT) (h : s ∈ subtrees t) : 1 ≤ occ s t := by
  induction t with
  | nil => simp [subtrees] at h
  | node a l r hl hr =>
    simp only [subtrees, mem_insert, mem_union] at h
    simp only [occ]
    rcases h with h | h | h
    · simp [h]; omega
    · have := hl h; omega
    · have := hr h; omega

lemma occ_le (s t : BT) : occ s t ≤ Q s t + (if s ∈ subtrees t then 1 else 0) := by
  induction t with
  | nil => simp [occ]
  | node a l r hl hr =>
    by_cases e : s = .node a l r
    · have h1 := occ_zero s l (by rw [e]; simp only [BinaryTree.numNodes]; omega)
      have h2 := occ_zero s r (by rw [e]; simp only [BinaryTree.numNodes]; omega)
      have h3 : s ∈ subtrees (.node a l r) := by rw [e]; simp [subtrees]
      rw [if_pos h3]
      simp only [occ, h1, h2]
      split_ifs <;> omega
    · simp only [occ, Q, subtrees, mem_insert, mem_union, e, false_or, if_false]
      by_cases a1 : s ∈ subtrees l <;> by_cases a2 : s ∈ subtrees r
      · have := mem_occ s l a1
        have := mem_occ s r a2
        simp only [a1, a2, if_true, or_true] at *
        nlinarith
      all_goals simp only [a1, a2, if_true, if_false, or_true, true_or, or_false] at *
      all_goals have := Nat.zero_le (occ s l * occ s r)
      all_goals omega

lemma mem_size (s t : BT) (h : s ∈ subtrees t) : 1 ≤ s.numNodes ∧ s.numNodes ≤ t.numNodes := by
  induction t with
  | nil => simp [subtrees] at h
  | node a l r hl hr =>
    simp only [subtrees, mem_insert, mem_union] at h
    rcases h with h | h | h
    · subst h; simp [BinaryTree.numNodes]
    · have := hl h; simp only [BinaryTree.numNodes]; omega
    · have := hr h; simp only [BinaryTree.numNodes]; omega

lemma memT (t : BT) (n : ℕ) : t ∈ T n ↔ t.numNodes = n := BinaryTree.mem_treesOfNumNodesEq
lemma cardT (n : ℕ) : (T n).card = catalan n := BinaryTree.treesOfNumNodesEq_card_eq_catalan n

lemma sumT (n : ℕ) (f : BT → ℝ) : ∑ t ∈ T (n+1), f t =
    ∑ ij ∈ antidiagonal n, ∑ l ∈ T ij.1, ∑ r ∈ T ij.2, f (.node () l r) := by
  simp_rw [← sum_product']
  rw [sum_sigma']
  symm
  refine sum_bij (fun x _ => .node () x.2.1 x.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, l, r⟩ h
    simp only [mem_sigma, mem_product, memT, HasAntidiagonal.mem_antidiagonal] at h
    simp only [memT, BinaryTree.numNodes]; omega
  · rintro ⟨⟨i, j⟩, l, r⟩ h ⟨⟨i', j'⟩, l', r'⟩ h' e
    simp only [mem_sigma, mem_product, memT, HasAntidiagonal.mem_antidiagonal] at h h'
    simp only [BinaryTree.node.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨-, rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := h'
    rfl
  · intro t ht
    rw [memT] at ht
    cases t with
    | nil => simp [BinaryTree.numNodes] at ht
    | node a l r =>
      simp only [BinaryTree.numNodes] at ht
      exact ⟨⟨(l.numNodes, r.numNodes), (l, r)⟩, by simp [memT]; omega, rfl⟩
  · intros; rfl

noncomputable def c : PowerSeries ℝ := PowerSeries.mk cc
noncomputable def G : PowerSeries ℝ := PowerSeries.mk B
noncomputable def V : PowerSeries ℝ := PowerSeries.mk (fun m => (2*m+1) * B m)

noncomputable abbrev X : PowerSeries ℝ := PowerSeries.X

lemma Brec (n : ℕ) : ((n:ℝ)+1) * B (n+1) = 2*(2*n+1) * B n := by
  have := Nat.succ_mul_centralBinom_succ n
  simp only [B]; exact_mod_cast this
lemma cB (n : ℕ) : ((n:ℝ)+1) * cc n = B n := by
  have := succ_mul_catalan_eq_centralBinom n
  simp only [B, cc]; exact_mod_cast this
lemma Bpos (n : ℕ) : 0 < B n := by simp only [B]; exact_mod_cast Nat.centralBinom_pos n
lemma cpos (n : ℕ) : 0 < cc n := by
  have := cB n; have := Bpos n
  by_contra h
  have : ((n:ℝ)+1) * cc n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
  linarith

lemma c_eq : c = 1 + X * c^2 := by
  ext n
  cases n with
  | zero => simp [c, X]
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, pow_two, PowerSeries.coeff_mul]
    simp only [c, PowerSeries.coeff_mk, PowerSeries.coeff_one, cc, catalan_succ']
    push_cast; simp
lemma G1 : G - 4 * (X * G) = 1 - 2 * (X * c) := by
  have e4 : (4 : PowerSeries ℝ) = PowerSeries.C (4:ℝ) := (map_ofNat (PowerSeries.C (R := ℝ)) 4).symm
  have e2 : (2 : PowerSeries ℝ) = PowerSeries.C (2:ℝ) := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
  rw [e4, e2]
  ext n
  cases n with
  | zero => simp [G, X, B]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, G, c, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have h1 := Brec n; have h2 := cB n
    have : ((n:ℝ)+1) ≠ 0 := by positivity
    simp only [Nat.succ_ne_zero, if_false]
    apply mul_left_cancel₀ this
    linear_combination h1 + 2 * h2
lemma V1 : V - 4 * (X * V) = G := by
  have e4 : (4 : PowerSeries ℝ) = PowerSeries.C (4:ℝ) := (map_ofNat (PowerSeries.C (R := ℝ)) 4).symm
  rw [e4]
  ext n
  cases n with
  | zero => simp [G, V, X, B]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, G, V, PowerSeries.coeff_mk]
    have h1 := Brec n
    push_cast
    linear_combination 2 * h1
lemma u2 : (1 - 2 * (X * c))^2 = 1 - 4 * X := by linear_combination (-4 * X) * c_eq
lemma X4 : (1 - 4 * X) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp [X] at this
lemma uG : (1 - 2 * (X * c)) * G = 1 := by
  have hu : (1 - 2 * (X * c)) ≠ 0 := by
    intro h; apply X4; rw [← u2, h]; simp
  apply mul_left_cancel₀ hu
  linear_combination G * u2 + G1
lemma V3 : V = G^3 := by
  apply mul_left_cancel₀ X4
  have : (1 - 4 * X) * G^2 = 1 := by rw [← u2, ← mul_pow, uG, one_pow]
  linear_combination V1 - G * this

noncomputable def F (s : BT) : PowerSeries ℝ := PowerSeries.mk fun n => ∑ t ∈ T n, (occ s t : ℝ)
noncomputable def W (s : BT) : PowerSeries ℝ := PowerSeries.mk fun n => ∑ t ∈ T n, (Q s t : ℝ)

lemma T0 : T 0 = {.nil} := BinaryTree.treesOfNumNodesEq_zero

lemma F_eq (s : BT) (hs : 1 ≤ s.numNodes) : F s = X ^ s.numNodes * G := by
  have key : F s = X ^ s.numNodes + X * (c * F s + F s * c) := by
    ext n
    cases n with
    | zero =>
      have : ¬ (0 = s.numNodes) := by omega
      simp [F, X, T0, occ, PowerSeries.coeff_X_pow, this, zero_pow (show s.numNodes ≠ 0 by omega)]
    | succ n =>
      rw [map_add, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      simp only [F, PowerSeries.coeff_mk, c, X, PowerSeries.coeff_X_pow]
      have e1 : ∑ t ∈ T (n+1), (if s = t then (1:ℝ) else 0) = if n+1 = s.numNodes then 1 else 0 := by
        rw [sum_ite_eq]; simp only [memT, eq_comm]
      rw [← e1, sumT, sumT, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ij _ => ?_
      simp only [occ]
      push_cast
      simp only [sum_add_distrib, sum_const, cardT, nsmul_eq_mul, cc, ← mul_sum]
      ring
  linear_combination G * key - F s * uG

lemma W_eq (s : BT) (hs : 1 ≤ s.numNodes) : W s = X ^ (2 * s.numNodes + 1) * V := by
  have key : W s = X * (c * W s + W s * c + F s * F s) := by
    ext n
    cases n with
    | zero => simp [W, X, T0, Q]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_add, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      simp only [W, F, PowerSeries.coeff_mk, c]
      rw [sumT, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ij _ => ?_
      simp only [Q]
      push_cast
      simp only [sum_add_distrib, sum_const, cardT, nsmul_eq_mul, cc, ← mul_sum, ← sum_mul]
      ring
  rw [V3]
  have h := F_eq s hs
  have k2 : W s = G * X * (F s * F s) := by linear_combination G * key - W s * uG
  rw [k2, h]; ring

/-- total -/
noncomputable def E (n p : ℕ) : ℝ := ∑ s ∈ T p, ∑ t ∈ T n, (if s ∈ subtrees t then (1:ℝ) else 0)

lemma S_eq (n : ℕ) : ∑ t ∈ T n, ((subtrees t).card : ℝ) = ∑ p ∈ Icc 1 n, E n p := by
  have : ∀ t ∈ T n, ((subtrees t).card : ℝ) = ∑ p ∈ Icc 1 n, ∑ s ∈ T p, (if s ∈ subtrees t then (1:ℝ) else 0) := by
    intro t ht
    rw [memT] at ht
    rw [card_eq_sum_card_fiberwise (f := BinaryTree.numNodes) (t := Icc 1 n)]
    · push_cast
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext s; simp only [mem_filter, memT]; tauto
    · intro s hs
      have := mem_size s t hs
      simp only [coe_Icc, Set.mem_Icc]; omega
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]; rfl

lemma E1 (n p : ℕ) : E n p ≤ cc p * cc n := by
  calc E n p ≤ ∑ s ∈ T p, ∑ t ∈ T n, (1:ℝ) := by
        refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
        split_ifs <;> norm_num
    _ = _ := by simp [cardT, cc]
lemma Fc (s : BT) (n : ℕ) (hs : 1 ≤ s.numNodes) (h : s.numNodes ≤ n) :
    ∑ t ∈ T n, (occ s t : ℝ) = B (n - s.numNodes) := by
  have := congrArg (PowerSeries.coeff n) (F_eq s hs)
  rw [PowerSeries.coeff_X_pow_mul', if_pos h] at this
  simpa [F, G] using this
lemma Wc (s : BT) (n : ℕ) (hs : 1 ≤ s.numNodes) :
    ∑ t ∈ T n, (Q s t : ℝ) = if 2 * s.numNodes + 1 ≤ n then (2*((n - (2*s.numNodes+1) : ℕ):ℝ)+1) * B (n - (2*s.numNodes+1)) else 0 := by
  have := congrArg (PowerSeries.coeff n) (W_eq s hs)
  rw [PowerSeries.coeff_X_pow_mul'] at this
  simpa [W, V] using this
lemma E2 (n p : ℕ) (hp : 1 ≤ p) (h : p ≤ n) : E n p ≤ cc p * B (n-p) := by
  calc E n p ≤ ∑ s ∈ T p, B (n-p) := by
        refine sum_le_sum fun s hs => ?_
        rw [memT] at hs; subst hs
        rw [← Fc s n hp h]
        refine sum_le_sum fun t _ => ?_
        split_ifs with q
        · exact_mod_cast mem_occ s t q
        · positivity
    _ = _ := by simp [cardT, cc]
noncomputable def R (n p : ℕ) : ℝ := if 2 * p + 1 ≤ n then (2*((n - (2*p+1) : ℕ):ℝ)+1) * B (n - (2*p+1)) else 0
lemma E3 (n p : ℕ) (hp : 1 ≤ p) (h : p ≤ n) : cc p * B (n-p) - cc p * R n p ≤ E n p := by
  have : ∑ s ∈ T p, (B (n-p) - R n p) ≤ E n p := by
    refine sum_le_sum fun s hs => ?_
    rw [memT] at hs; subst hs
    rw [← Fc s n hp h, R, ← Wc s n hp, ← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    have := occ_le s t
    have h2 : (occ s t : ℝ) ≤ Q s t + (if s ∈ subtrees t then (1:ℝ) else 0) := by exact_mod_cast this
    linarith
  simp only [sum_const, cardT, nsmul_eq_mul] at this
  simp only [cc]; linarith

lemma sum_Icc_shift (n : ℕ) (f : ℕ → ℝ) : ∑ k ∈ range n, f (k+1) = ∑ p ∈ Icc 1 n, f p := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]

lemma tot (n : ℕ) : ∑ p ∈ Icc 1 n, cc p * B (n-p) = n * cc n := by
  have h := congrArg (PowerSeries.coeff (n+1)) (show G = 1 + X * (PowerSeries.C (2:ℝ) * (c * G)) by
    have e2 : PowerSeries.C (2:ℝ) = (2 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 2
    rw [e2]; linear_combination uG)
  rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', sum_Icc_shift n (fun k => (PowerSeries.coeff k) c * (PowerSeries.coeff (n-k)) G)] at h
  simp only [G, c, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, Nat.sub_zero] at h
  have h1 := Brec n; have h2 := cB n
  have : ((n:ℝ)+1) ≠ 0 := by positivity
  have h0 : cc 0 = 1 := by simp [cc]
  rw [h0] at h
  apply mul_left_cancel₀ this
  linear_combination (-(n+1)/2 : ℝ) * h + h1/2 - n * h2

noncomputable def b (m : ℕ) : ℝ := B m / 4^m
noncomputable def a (m : ℕ) : ℝ := b m / (m+1)
lemma bpos (m : ℕ) : 0 < b m := div_pos (Bpos m) (by positivity)
lemma Bb (m : ℕ) : B m = 4^m * b m := by unfold b; field_simp
lemma ca (m : ℕ) : cc m = 4^m * a m := by
  have := cB m
  have h : ((m:ℝ)+1) ≠ 0 := by positivity
  apply mul_left_cancel₀ h
  rw [this, Bb]; unfold a; field_simp
lemma bs (m : ℕ) : b (m+1) * (2*m+2) = b m * (2*m+1) := by
  have h := Brec m
  rw [Bb, Bb, pow_succ] at h
  have h4 : (4:ℝ)^m ≠ 0 := by positivity
  apply mul_left_cancel₀ h4
  linear_combination h/2
lemma apos (m : ℕ) : 0 < a m := div_pos (bpos m) (by positivity)
lemma b_anti : Antitone b := antitone_nat_of_succ_le fun m => by
  have := bs m; have := bpos m; have := bpos (m+1)
  have : (0:ℝ) ≤ m := by positivity
  nlinarith
lemma mb_mono : Monotone (fun m : ℕ => (m:ℝ) * b m) := monotone_nat_of_le_succ fun m => by
  have := bs m; have := bpos m
  push_cast; nlinarith
lemma vb_mono : Monotone (fun m : ℕ => (2*(m:ℝ)+1) * b m) := monotone_nat_of_le_succ fun m => by
  have := bs m; have := bpos (m+1)
  push_cast; nlinarith
lemma a_anti : Antitone a := fun m n h => by
  unfold a
  have h' : (m:ℝ) ≤ n := by exact_mod_cast h
  exact div_le_div₀ (bpos m).le (b_anti h) (by positivity) (by linarith)
lemma a_sum (P : ℕ) : ∑ p ∈ Icc 1 P, a p = 1 - 2 * b (P+1) := by
  induction P with
  | zero =>
    have := bs 0
    have h0 : b 0 = 1 := by simp [b, B]
    rw [h0] at this; norm_num at this ⊢; linarith
  | succ P ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have := bs (P+1)
    unfold a; push_cast at *
    field_simp; linarith
lemma c_sum (P : ℕ) (h : 1 ≤ P) : ∑ p ∈ Icc 1 P, cc p ≤ 2 * cc P := by
  induction P, h using Nat.le_induction with
  | base => simp [cpos 1]
  | succ P h ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 := bs P
    have h2 : 2 * cc P ≤ cc (P+1) := by
      have e1 := cB P; have e2 := cB (P+1); have e3 := Brec P
      have := cpos P
      have hP : (1:ℝ) ≤ P := by exact_mod_cast h
      push_cast at e2
      have e4 : ((P:ℝ)+2) * cc (P+1) = (4*P+2) * cc P := by
        have : ((P:ℝ)+1) ≠ 0 := by positivity
        apply mul_left_cancel₀ this
        linear_combination ((P:ℝ)+1) * e2 + e3 - 2*(2*P+1)*e1
      by_contra q
      push_neg at q
      nlinarith
    linarith
lemma g_sum (P n : ℕ) (h : P ≤ n) : ∑ p ∈ Ioc P n, 1/(4:ℝ)^(p+1) ≤ 1/4^(P+1) - 1/4^(n+1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ioc_succ_top (by omega)]
    have : 1/(4:ℝ)^(n+1) = 4 * (1/4^(n+1+1)) := by rw [pow_succ (4:ℝ) (n+1)]; field_simp
    have : 0 < 1/(4:ℝ)^(n+1+1) := by positivity
    linarith
lemma R_le (n p : ℕ) : cc p * R n p ≤ a p * ((2*n+1)*(n+1)) * cc n * (1/4^(p+1)) := by
  have hr : R n p ≤ (2*n+1) * (4^n * b n) / 4^(2*p+1) := by
    unfold R
    split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      have := vb_mono (show m ≤ 2*p+1+m by omega)
      rw [Nat.add_sub_cancel_left, Bb, le_div_iff₀ (by positivity), pow_add (4:ℝ) (2*p+1) m]
      have h4 : 0 < (4:ℝ)^m * 4^(2*p+1) := by positivity
      have := mul_le_mul_of_nonneg_left this h4.le
      simp only at this
      linarith
    · have := bpos n; positivity
  calc _ ≤ cc p * ((2*n+1) * (4^n * b n) / 4^(2*p+1)) := mul_le_mul_of_nonneg_left hr (cpos p).le
    _ = _ := by
      rw [← Bb, ← cB, ca p, show 2*p+1 = p + (p+1) by ring, pow_add]; field_simp
lemma split (n P : ℕ) (h : P ≤ n) (f : ℕ → ℝ) : ∑ p ∈ Icc 1 n, f p = ∑ p ∈ Icc 1 P, f p + ∑ p ∈ Ioc P n, f p := by
  have e : ∀ m, Icc 1 m = Ioc 0 m := fun m => by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, e, sum_Ioc_consecutive _ (Nat.zero_le _) h]

lemma main_bd (n P : ℕ) (hP : 1 ≤ P) (h1 : 4^P ≤ n) (h2 : n < 4^(P+1)) (h3 : 2*P ≤ n) :
    |D n - 2*n*b (P+1)| ≤ 2 + 2*P + 12*n*b (P+1)/(P+1) := by
  have hPn : P ≤ n := by omega
  have cn := cpos n
  have hD : D n = (∑ p ∈ Icc 1 n, E n p) / cc n := by rw [← S_eq]; rfl
  have t := tot n
  rw [split n P hPn] at t
  have rP : (1:ℝ) ≤ P := by exact_mod_cast hP
  have r1 : (4:ℝ)^P ≤ n := by exact_mod_cast h1
  have r2 : (n:ℝ) < 4^(P+1) := by exact_mod_cast h2
  have r3 : 2*(P:ℝ) ≤ n := by exact_mod_cast h3
  have bp := bpos (P+1)
  have b1 : b (P+1) ≤ 1 := by
    have := b_anti (Nat.zero_le (P+1)); have h0 : b 0 = 1 := by simp [b, B]
    linarith
  have aP : a P ≤ 2 * b (P+1) / (P+1) := by
    unfold a
    have := bs P; have := bpos P
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have naP : n * a P ≤ 2 * (n * b (P+1) / (P+1)) := by
    calc n * a P ≤ n * (2 * b (P+1) / (P+1)) := mul_le_mul_of_nonneg_left aP (by positivity)
      _ = _ := by ring
  have kpos : 0 ≤ n * b (P+1) / (P+1) := by positivity
  have as := a_sum P
  have lo : (n+1) * cc n * (1 - 2*b (P+1)) ≤ ∑ p ∈ Icc 1 P, cc p * B (n-p) := by
    rw [← as, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp' : p ≤ n := (mem_Icc.1 hp).2.trans hPn
    rw [cB, ca p, Bb, Bb (n-p), show (4:ℝ)^n = 4^p * 4^(n-p) by rw [← pow_add]; congr 1; omega]
    have := mul_le_mul_of_nonneg_left (b_anti (Nat.sub_le n p)) (show 0 ≤ (4:ℝ)^p * 4^(n-p) * a p by have := apos p; positivity)
    linarith
  have hi : ∑ p ∈ Icc 1 P, cc p * B (n-p) ≤ (n+2+2*P) * cc n * (1 - 2*b (P+1)) := by
    rw [← as, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpP := (mem_Icc.1 hp).2
    have hp' : p ≤ n := hpP.trans hPn
    have m1 := mb_mono (Nat.sub_le n p)
    simp only [Nat.cast_sub hp'] at m1
    have hpr : (p:ℝ) ≤ P := by exact_mod_cast hpP
    have bn := bpos n
    have bq := bpos (n-p)
    have m2 : ((n:ℝ)+1) * b (n-p) ≤ (n+2+2*P) * b n := by
      have pos : 0 < (n:ℝ) - P := by linarith
      have m3 : ((n:ℝ)-P) * b (n-p) ≤ n * b n := by nlinarith
      have m4 : ((n:ℝ)+1) * n ≤ (n+2+2*P) * (n-P) := by nlinarith
      apply le_of_mul_le_mul_left _ pos
      nlinarith [mul_le_mul_of_nonneg_left m3 (show 0 ≤ (n:ℝ)+1 by positivity), mul_le_mul_of_nonneg_right m4 bn.le]
    have e := cB n
    rw [Bb] at e
    have np : (0:ℝ) < n+1 := by positivity
    apply le_of_mul_le_mul_left _ np
    have q := mul_le_mul_of_nonneg_left m2 (show 0 ≤ (4:ℝ)^n * a p by have := apos p; positivity)
    have e4 : (4:ℝ)^n = 4^p * 4^(n-p) := by rw [← pow_add]; congr 1; omega
    calc _ = (4:ℝ)^n * a p * ((n+1) * b (n-p)) := by rw [ca p, Bb (n-p), e4]; ring
      _ ≤ _ := q
      _ = _ := by linear_combination (-(a p * (n+2+2*P))) * e
  rw [abs_le, hD]
  constructor
  · have low : ∑ p ∈ Icc 1 n, (cc p * B (n-p)) - ∑ p ∈ Ioc P n, cc p * R n p ≤ ∑ p ∈ Icc 1 n, E n p + ∑ p ∈ Icc 1 P, cc p * B (n-p) := by
      rw [split n P hPn, split n P hPn (E n)]
      have p1 : 0 ≤ ∑ p ∈ Icc 1 P, E n p := sum_nonneg fun p _ => sum_nonneg fun s _ => sum_nonneg fun t _ => by split_ifs <;> norm_num
      have p2 : ∑ p ∈ Ioc P n, (cc p * B (n-p) - cc p * R n p) ≤ ∑ p ∈ Ioc P n, E n p :=
        sum_le_sum fun p hp => E3 n p (by have := mem_Ioc.1 hp; omega) (mem_Ioc.1 hp).2
      rw [sum_sub_distrib] at p2
      linarith
    have tail : ∑ p ∈ Ioc P n, cc p * R n p ≤ 6 * (n * a P) * cc n := by
      have K : 0 ≤ a P * ((2*n+1)*(n+1)) * cc n := by have := apos P; positivity
      calc _ ≤ ∑ p ∈ Ioc P n, a P * ((2*n+1)*(n+1)) * cc n * (1/4^(p+1)) := by
            refine sum_le_sum fun p hp => (R_le n p).trans ?_
            have := a_anti (mem_Ioc.1 hp).1.le
            gcongr
        _ = a P * ((2*n+1)*(n+1)) * cc n * ∑ p ∈ Ioc P n, 1/(4:ℝ)^(p+1) := by rw [mul_sum]
        _ ≤ a P * ((2*n+1)*(n+1)) * cc n * (1/4^(P+1)) := by
            apply mul_le_mul_of_nonneg_left _ K
            have := g_sum P n hPn
            have : 0 < 1/(4:ℝ)^(n+1) := by positivity
            linarith
        _ = a P * cc n * (((2*n+1)*(n+1)) / 4^(P+1)) := by ring
        _ ≤ a P * cc n * (6*n) := by
            apply mul_le_mul_of_nonneg_left _ (mul_pos (apos P) cn).le
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ = _ := by ring
    rw [split n P hPn, t] at low
    have : n - (n+2+2*P) * (1 - 2*b (P+1)) - 6 * (n * a P) ≤ (∑ p ∈ Icc 1 n, E n p) / cc n := by
      rw [le_div_iff₀ cn]; linarith
    have e : 12*n*b (P+1)/(P+1) = 12 * (n * b (P+1) / (P+1)) := by ring
    rw [e]
    nlinarith
  · have up : ∑ p ∈ Icc 1 n, E n p ≤ (∑ p ∈ Icc 1 P, cc p) * cc n + ∑ p ∈ Ioc P n, cc p * B (n-p) := by
      rw [split n P hPn, sum_mul]
      exact add_le_add (sum_le_sum fun p _ => E1 n p) (sum_le_sum fun p hp => E2 n p (by have := mem_Ioc.1 hp; omega) (mem_Ioc.1 hp).2)
    have cs := mul_le_mul_of_nonneg_right (c_sum P hP) cn.le
    have : (∑ p ∈ Icc 1 n, E n p) / cc n ≤ 2 * cc P + n - (n+1) * (1 - 2*b (P+1)) := by
      rw [div_le_iff₀ cn]; linarith
    have cP : cc P ≤ n * a P := by rw [ca]; exact mul_le_mul_of_nonneg_right r1 (apos P).le
    have e : 12*n*b (P+1)/(P+1) = 12 * (n * b (P+1) / (P+1)) := by ring
    rw [e]
    nlinarith

lemma wal (k : ℕ) : Real.Wallis.W k * ((b k)^2 * (2*k+1)) = 1 := by
  induction k with
  | zero => simp [Real.Wallis.W, b, B]
  | succ k ih =>
    rw [Real.Wallis.W_succ]
    have h := bs k
    have h' : b (k+1) = b k * (2*k+1) / (2*k+2) := by rw [eq_div_iff (by positivity)]; exact h
    rw [h']; refine Eq.trans ?_ ih; push_cast; field_simp; try ring
lemma blim : Tendsto (fun m : ℕ => b m * √m) atTop (𝓝 (√(1/Real.pi))) := by
  have h1 : Tendsto (fun m : ℕ => (m:ℝ)/(m+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun m : ℕ => (m:ℝ)/(2*m+1)) atTop (𝓝 (1/2)) := by
    have := (tendsto_natCast_div_add_atTop (1/2:ℝ)).div_const 2
    refine this.congr fun m => ?_
    field_simp
  have h3 := (h2.div Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)).sqrt
  have e : (1/2:ℝ)/(Real.pi/2) = 1/Real.pi := by field_simp
  rw [e] at h3
  refine h3.congr fun m => ?_
  have w := wal m
  have wp := Real.Wallis.W_pos m
  have : (m:ℝ)/(2*m+1)/Real.Wallis.W m = (b m)^2 * m := by
    rw [div_div, div_eq_iff (by positivity)]
    linear_combination (-(m:ℝ)) * w
  simp only [Pi.div_apply]
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (bpos m).le]
lemma b_low (m : ℕ) (h : 0 < m) : 1/(2*m) ≤ b m := by
  have := Nat.four_pow_le_two_mul_self_mul_centralBinom m h
  have h' : (4:ℝ)^m ≤ 2*m*B m := by simp only [B]; exact_mod_cast this
  have : (0:ℝ) < m := by exact_mod_cast h
  unfold b
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
lemma Plim : Tendsto (fun n => Nat.log 4 n + 1) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_ge_atTop (4^K)] with n hn
  have := Nat.le_log_of_pow_le (by norm_num : 1 < 4) hn
  omega
end OMA_H_O
open OMA_H_O Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_208524.main := by
  have inv : Tendsto (fun n : ℕ => 1/((Nat.log 4 n + 1 : ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp Plim
  have pw : Tendsto (fun n : ℕ => ((Nat.log 4 n + 1 : ℕ):ℝ)^2/4^(Nat.log 4 n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 4)).comp Plim
  have ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Nat.log 4 n ∧ 1 ≤ n ∧ 4^(Nat.log 4 n) ≤ n ∧ n < 4^(Nat.log 4 n+1) ∧ 2 * Nat.log 4 n ≤ n := by
    filter_upwards [Plim.eventually_ge_atTop 2, eventually_ge_atTop 1] with n h1 h2
    have h3 := Nat.pow_log_le_self 4 (show n ≠ 0 by omega)
    refine ⟨by omega, h2, h3, Nat.lt_pow_succ_log_self (by norm_num) n, le_trans ?_ h3⟩
    have : ∀ k : ℕ, 2*k ≤ 4^k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; have := Nat.one_le_pow k 4 (by norm_num); omega
    exact this _
  have r : Tendsto (fun n : ℕ => OMA.S_mo_208524.D n / (n * b (Nat.log 4 n + 1))) atTop (𝓝 2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z := (pw.const_mul 16).add (inv.const_mul 12)
    simp only [mul_zero, add_zero] at z
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [ev] with n ⟨h1, h2, h3, h4, h5⟩
    have m := main_bd n _ h1 h3 h4 h5
    set P := Nat.log 4 n
    have bp := bpos (P+1)
    have bl := b_low (P+1) (by omega)
    have np : (0:ℝ) < n := by exact_mod_cast h2
    have r1 : (4:ℝ)^P ≤ n := by exact_mod_cast h3
    have e : OMA.S_mo_208524.D n / (n * b (P+1)) - 2 = (OMA.S_mo_208524.D n - 2*n*b (P+1)) / (n * b (P+1)) := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos np bp), div_le_iff₀ (mul_pos np bp)]
    refine m.trans ?_
    push_cast at bl ⊢
    have q : (4:ℝ)^P * (1/(2*(P+1))) ≤ n * b (P+1) := mul_le_mul r1 bl (by positivity) np.le
    have q2 := mul_le_mul_of_nonneg_left q (show 0 ≤ 16 * (((P:ℝ)+1)^2/4^(P+1)) by positivity)
    have q3 : 16 * (((P:ℝ)+1)^2/4^(P+1)) * ((4:ℝ)^P * (1/(2*(P+1)))) = 2 + 2*P := by
      rw [pow_succ]; field_simp; ring
    rw [q3] at q2
    have q4 : 12*n*b (P+1)/((P:ℝ)+1) = 12 * (1/((P:ℝ)+1)) * (n * b (P+1)) := by ring
    rw [q4, add_mul]; linarith
  have l : Tendsto (fun n : ℕ => Real.log n / ((Nat.log 4 n + 1 : ℕ):ℝ)) atTop (𝓝 (Real.log 4)) := by
    have z := (inv.const_sub 1).mul_const (Real.log 4)
    simp only [sub_zero, one_mul] at z
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds ?_ ?_
    · filter_upwards [ev] with n ⟨h1, h2, h3, h4, h5⟩
      have r1 : (4:ℝ)^(Nat.log 4 n) ≤ n := by exact_mod_cast h3
      have := Real.log_le_log (by positivity) r1
      rw [Real.log_pow] at this
      rw [le_div_iff₀ (by positivity)]
      push_cast
      calc _ = (Nat.log 4 n : ℝ) * Real.log 4 := by field_simp; ring
        _ ≤ _ := this
    · filter_upwards [ev] with n ⟨h1, h2, h3, h4, h5⟩
      have r1 : (n:ℝ) ≤ 4^(Nat.log 4 n+1) := by exact_mod_cast h4.le
      have := Real.log_le_log (by exact_mod_cast h2) r1
      rw [Real.log_pow] at this
      rw [div_le_iff₀ (by positivity)]; linarith
  have f := r.mul ((blim.comp Plim).mul l.sqrt)
  have e : 2 * (√(1/Real.pi) * √(Real.log 4)) = 2 * √(Real.log 4 / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 2; ring
  rw [e] at f
  refine f.congr' ?_
  filter_upwards [ev] with n ⟨h1, h2, h3, h4, h5⟩
  have bp := bpos (Nat.log 4 n + 1)
  have np : (0:ℝ) < n := by exact_mod_cast h2
  have sp : 0 < √((Nat.log 4 n + 1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
  simp only [Function.comp]
  rw [Real.sqrt_div' _ (by positivity)]
  field_simp
