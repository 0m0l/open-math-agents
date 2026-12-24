import OMAReductions.R_oeis_a000959_R2
import Mathlib.Tactic

-- Reduction oeis-a000959.R2.H1.R1 of step oeis-a000959.R2.H1
-- Credit: @kumoricc1222
-- Sharp paraboloid + F2 binomial sparsity reduction of `oeis-a000959.R2.H1`:
-- * Finite corner `t + i < 240` is verified directly inside the kernel via a 47-stage
--   backward sieve evaluation (`evalFrom` / `buildDs`) and a structural linear-memory diagonal scan.
-- * Deep narrow paraboloid `240 ≤ t + i`, `i ≤ 5 * (lucky (t + i)).sqrt + 20` reduces
--   to binarity `gilbreath (b 2) t (i + 1) ≤ 2` (`H1`).
-- * Wide tail region `240 ≤ t + i`, `5 * (lucky (t + i)).sqrt + 20 < i` reduces via
--   cone monotonicity and the exact F2 Pascal-Lucas identity to a pure F2 binomial
--   sparsity lower bound dominating `lucky (i + 2 + r) - lucky (i + 1 + r)` (`H2`),
--   completely free of the nonlinear `gilbreath` recurrence.

namespace OMA.R_oeis_a000959_R2_H1_R1

open Finset OMA.S_oeis_a000959

/-- Deep narrow paraboloid binarity for `240 ≤ t + i` and `i ≤ 5 * (lucky (t + i)).sqrt + 20`. -/
def H1 : Prop :=
  ∀ t i : ℕ, 1 ≤ t → 1 ≤ i → 240 ≤ t + i →
    i ≤ 5 * (lucky (t + i)).sqrt + 20 →
    gilbreath (b 2) t (i + 1) ≤ 2

/-- Pure F2 Pascal-Lucas sparsity lower bound on the wide region `5 * (lucky (t + i)).sqrt + 20 < i`. -/
def H2 : Prop :=
  ∀ t i : ℕ, 1 ≤ t → 1 ≤ i → 240 ≤ t + i →
    5 * (lucky (t + i)).sqrt + 20 < i →
    ∀ r : ℕ, r < t →
      lucky (i + 2 + r) - lucky (i + 1 + r) ≤
        2 + 2 * ((Finset.range i).filter (fun j =>
          (∑ s ∈ Finset.range (t + 2 + j),
            ((t + 1 + j).choose s : ZMod 2) *
              (((b 2 (i - j + s) - 1) / 2 : ℤ) : ZMod 2)) ≠ 0)).card

lemma sieve_odd (k i : ℕ) : s k i % 2 = 1 := by
  induction k generalizing i with
  | zero => simp [s]
  | succ k ih => exact ih _

lemma s_strictMono (k : ℕ) : StrictMono (s k) := by
  induction k with
  | zero =>
    intro i j hij
    simp only [s]
    omega
  | succ k ih =>
    intro i j hij
    simp only [s]
    apply ih
    have hdiv : i / (s k (k + 1) - 1) ≤ j / (s k (k + 1) - 1) :=
      Nat.div_le_div_right (Nat.le_of_lt hij)
    omega

lemma s_ge_two_mul (k i : ℕ) : 2 * i + 1 ≤ s k i := by
  induction k generalizing i with
  | zero => simp [s]
  | succ k ih =>
    simp only [s]
    have h := ih (i + i / (s k (k + 1) - 1))
    calc
      2 * i + 1 ≤ 2 * (i + i / (s k (k + 1) - 1)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 1
      _ ≤ s k (i + i / (s k (k + 1) - 1)) := h

lemma s_le_succ_stage (k i : ℕ) : s k i ≤ s (k + 1) i := by
  simp only [s]
  exact (s_strictMono k).monotone (Nat.le_add_right _ _)

lemma s_le_stage_of_le {k m : ℕ} (hkm : k ≤ m) (i : ℕ) : s k i ≤ s m i := by
  induction hkm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (s_le_succ_stage _ i)

lemma s_step_eq (k i : ℕ) (hi : i < s k (k + 1) - 1) : s (k + 1) i = s k i := by
  simp only [s, Nat.div_eq_of_lt hi, Nat.add_zero]

lemma s_eq_of_le_of_lt {k m i : ℕ} (hkm : k ≤ m) (hi : i < s k (k + 1) - 1) :
    s m i = s k i := by
  induction hkm with
  | refl => rfl
  | @step m hkm' ih =>
    have h1 : s k (k + 1) ≤ s m (k + 1) := s_le_stage_of_le hkm' (k + 1)
    have h2 : s m (k + 1) ≤ s m (m + 1) := (s_strictMono m).monotone (Nat.succ_le_succ hkm')
    rw [s_step_eq m i (by omega), ih]

lemma lucky_eq_s_of_lt (k i : ℕ) (hi : i < s k (k + 1) - 1) : lucky i = s k i := by
  unfold lucky
  by_cases hik : i ≤ k
  · have hbound : i < s i (i + 1) - 1 := by
      have := s_ge_two_mul i (i + 1)
      omega
    exact (s_eq_of_le_of_lt hik hbound).symm
  · exact s_eq_of_le_of_lt (by omega) hi

lemma lucky_strictMono (i : ℕ) : lucky i < lucky (i + 1) := by
  have h1 : lucky i = s (i + 1) i := by
    have hbound : i < s i (i + 1) - 1 := by
      have := s_ge_two_mul i (i + 1)
      omega
    unfold lucky
    exact (s_step_eq i i hbound).symm
  rw [h1]
  exact s_strictMono (i + 1) (Nat.lt_succ_self i)

lemma row_nonneg (t i : ℕ) (ht : 1 ≤ t) : 0 ≤ gilbreath (b 2) t i := by
  cases t with
  | zero => omega
  | succ t => exact abs_nonneg _

lemma cone_bounds (x : ℕ → ℤ) (t i w : ℕ) (B : ℤ)
    (h : ∀ j ≤ w, 0 ≤ gilbreath x t (i + j) ∧ gilbreath x t (i + j) ≤ B)
    (d j : ℕ) (hw : d + j ≤ w) :
    0 ≤ gilbreath x (t + d) (i + j) ∧ gilbreath x (t + d) (i + j) ≤ B := by
  induction d generalizing j with
  | zero => exact h j (by omega)
  | succ d ih =>
    have left := ih j (by omega)
    have right := ih (j + 1) (by omega)
    rw [← Nat.add_assoc] at right
    change 0 ≤ |gilbreath x (t + d) (i + j + 1) - gilbreath x (t + d) (i + j)| ∧
      |gilbreath x (t + d) (i + j + 1) - gilbreath x (t + d) (i + j)| ≤ B
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by omega, by omega⟩⟩

lemma cone_max_bound (t i : ℕ) (B : ℤ) (ht : 1 ≤ t) (hi : 2 ≤ i)
    (hB : ∀ r : ℕ, r < t → ((lucky (i + 2 + r) - lucky (i + 1 + r) : ℕ) : ℤ) ≤ B) :
    gilbreath (b 2) t (i + 1) ≤ B := by
  have hbase : ∀ j ≤ t - 1, 0 ≤ gilbreath (b 2) 1 (i + 1 + j) ∧
      gilbreath (b 2) 1 (i + 1 + j) ≤ B := by
    intro j hj
    have hlt : lucky (i + 1 + j) < lucky (i + 2 + j) := by
      rw [show i + 2 + j = (i + 1 + j) + 1 by omega]
      exact lucky_strictMono _
    have hne1 : i + 1 + j ≠ 0 := by omega
    have hne2 : i + 1 + j ≠ 2 := by omega
    have hne3 : i + 1 + j + 1 ≠ 0 := by omega
    have hne4 : i + 1 + j + 1 ≠ 2 := by omega
    have heq : gilbreath (b 2) 1 (i + 1 + j) = ((lucky (i + 2 + j) - lucky (i + 1 + j) : ℕ) : ℤ) := by
      change |b 2 (i + 1 + j + 1) - b 2 (i + 1 + j)| = _
      simp only [b, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
      rw [show i + 1 + j + 1 = i + 2 + j by omega, abs_of_nonneg (by omega)]
      omega
    rw [heq]
    exact ⟨by omega, hB j (by omega)⟩
  have hcone := cone_bounds (b 2) 1 (i + 1) (t - 1) B hbase (t - 1) 0 (by omega)
  rw [show 1 + (t - 1) = t by omega, Nat.add_zero] at hcone
  exact hcone.2

lemma tail_residue (t i : ℕ) (hi : 0 < i) :
    gilbreath (b 2) t i % 2 = if t = 0 then 1 else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [gilbreath, b, if_neg (Nat.ne_of_gt hi), if_true]
    split
    · decide
    · have h := sieve_odd i i
      unfold lucky
      omega
  | succ t ih =>
    simp only [gilbreath, Nat.succ_ne_zero, if_false]
    have hl := ih i hi
    have hr := ih (i + 1) (by omega)
    rcases le_total 0 (gilbreath (b 2) t (i + 1) - gilbreath (b 2) t i) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega

lemma parity_base (n : ℕ) (hn : 1 ≤ n) :
    ((gilbreath (b 2) 1 n / 2 : ℤ) : ZMod 2) =
      (((b 2 n - 1) / 2 : ℤ) : ZMod 2) + (((b 2 (n + 1) - 1) / 2 : ℤ) : ZMod 2) := by
  have hl := tail_residue 0 n (by omega)
  have hr := tail_residue 0 (n + 1) (by omega)
  simp only [gilbreath, if_true] at hl hr ⊢
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff]
  change (|b 2 (n + 1) - b 2 n| / 2) % 2 = ((b 2 n - 1) / 2 + (b 2 (n + 1) - 1) / 2) % 2
  rcases le_total (b 2 n) (b 2 (n + 1)) with h | h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

lemma parity_step (t n : ℕ) (hn : 1 ≤ n) :
    ((gilbreath (b 2) (t + 2) n / 2 : ℤ) : ZMod 2) =
      ((gilbreath (b 2) (t + 1) n / 2 : ℤ) : ZMod 2) +
        ((gilbreath (b 2) (t + 1) (n + 1) / 2 : ℤ) : ZMod 2) := by
  have hl := tail_residue (t + 1) n (by omega)
  have hr := tail_residue (t + 1) (n + 1) (by omega)
  simp only [Nat.succ_ne_zero, if_false] at hl hr
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff]
  change (|gilbreath (b 2) (t + 1) (n + 1) - gilbreath (b 2) (t + 1) n| / 2) % 2 =
    (gilbreath (b 2) (t + 1) n / 2 + gilbreath (b 2) (t + 1) (n + 1) / 2) % 2
  rcases le_total (gilbreath (b 2) (t + 1) n) (gilbreath (b 2) (t + 1) (n + 1)) with h | h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

lemma pascal_zmod2 (m : ℕ) (v : ℕ → ZMod 2) :
    (∑ s ∈ Finset.range (m + 2), ((m + 1).choose s : ZMod 2) * v s) =
      (∑ s ∈ Finset.range (m + 1), (m.choose s : ZMod 2) * v s) +
        ∑ s ∈ Finset.range (m + 1), (m.choose s : ZMod 2) * v (s + 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hshift :
      (∑ s ∈ Finset.range (m + 1), (m.choose (s + 1) : ZMod 2) * v (s + 1)) + v 0 =
        ∑ s ∈ Finset.range (m + 1), (m.choose s : ZMod 2) * v s := by
    calc
      _ = ∑ s ∈ Finset.range (m + 2), (m.choose s : ZMod 2) * v s := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp
      _ = _ := by rw [Finset.sum_range_succ]; simp
  linear_combination hshift

lemma parity_binom (m n : ℕ) (hn : 1 ≤ n) :
    ((gilbreath (b 2) (1 + m) n / 2 : ℤ) : ZMod 2) =
      ∑ s ∈ Finset.range (m + 2),
        ((m + 1).choose s : ZMod 2) * (((b 2 (n + s) - 1) / 2 : ℤ) : ZMod 2) := by
  induction m generalizing n with
  | zero =>
    simpa [Finset.sum_range_succ, add_comm] using parity_base n hn
  | succ m ih =>
    have hstep := parity_step m n hn
    have hrow : 1 + m = m + 1 := by omega
    rw [← hrow] at hstep
    rw [show 1 + (m + 1) = m + 2 by omega, hstep, ih n hn, ih (n + 1) (by omega),
      pascal_zmod2 (m + 1) (fun s => (((b 2 (n + s) - 1) / 2 : ℤ) : ZMod 2))]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [show n + 1 + s = n + (s + 1) by omega]

lemma odd_edge_le_sum (t i : ℕ) :
    (2 * ((Finset.range i).filter (fun j =>
      ((gilbreath (b 2) (t + 1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)).card : ℤ) ≤
      ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
  classical
  let S := (Finset.range i).filter (fun j =>
    ((gilbreath (b 2) (t + 1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)
  calc
    (2 * S.card : ℤ) = ∑ j ∈ Finset.range i,
        (if ((gilbreath (b 2) (t + 1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0 then (2 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp [S, mul_comm]
    _ ≤ ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hnn := row_nonneg (t + 1 + j) (i - j) (by omega)
      split_ifs with hodd
      · by_contra! hlt
        have hzero : gilbreath (b 2) (t + 1 + j) (i - j) / 2 = 0 := by omega
        exact hodd (by rw [hzero]; rfl)
      · exact hnn

lemma natDiff_eq_sub_add (x y : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
      (fun a ih c => match c with | 0 => a + 1 | c' + 1 => ih c') x y =
      (x - y) + (y - x) := by
  induction x generalizing y with
  | zero => simp
  | succ x ih =>
    cases y with
    | zero => simp
    | succ y =>
      change Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
        (fun a ih c => match c with | 0 => a + 1 | c' + 1 => ih c') x y = _
      rw [ih y]
      omega

lemma natDiff_eq_abs_toNat (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
      (fun x ih c => match c with | 0 => x + 1 | c' + 1 => ih c') a.toNat b.toNat =
      |a - b|.toNat := by
  rw [natDiff_eq_sub_add]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

lemma abs_sub_eq_natDiff (x y : ℕ) :
    |(y : ℤ) - (x : ℤ)| =
      (Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
        (fun a ih c => match c with | 0 => a + 1 | c' + 1 => ih c') x y : ℤ) := by
  rw [natDiff_eq_sub_add]
  rcases le_total x y with hle | hle
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

set_option maxHeartbeats 1600000 in
lemma checkAll_sound (xs edge : List ℕ) (n : ℕ)
    (hlen : edge.length = n)
    (hedge : ∀ r, r < n → edge[r]? = some (gilbreath (b 2) (r + 1) (n - r)).toNat ∧
      0 ≤ gilbreath (b 2) (r + 1) (n - r))
    (hxs : ∀ (m v : ℕ), xs[m]? = some v → gilbreath (b 2) 1 (n + m + 1) = (v : ℤ)) :
    let natDiff : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
        (fun a ih c => match c with | 0 => a + 1 | c' + 1 => ih c')
    let stepEdge : List ℕ → ℕ → List ℕ :=
      List.rec (fun x => [x]) (fun y _ rec x =>
        match natDiff x y with
        | 0 => x :: rec 0
        | d + 1 => x :: rec (d + 1))
    let checkEdge : List ℕ → Option ℕ :=
      List.rec (some 0) (fun x rest rec =>
        match rec with
        | none => none
        | some s0 =>
          match rest.isEmpty with
          | true => some x
          | false =>
            match Nat.ble x (2 + s0) with
            | true => some (x + s0)
            | false => none)
    let checkAll : List ℕ → List ℕ → Bool :=
      List.rec (fun _ => true) (fun x _ rec edge =>
        let edge' := stepEdge edge x
        match checkEdge edge' with
        | some _ => rec edge'
        | none => false)
    checkAll xs edge = true →
    ∀ k r, k < xs.length → r < n + k →
      gilbreath (b 2) (r + 1) (n + k + 1 - r) ≤
        2 + ∑ j ∈ Finset.range (n + k - r), gilbreath (b 2) (r + 2 + j) (n + k - r - j) := by
  intro natDiff stepEdge checkEdge checkAll hloop
  have hstep_eq : ∀ (y : ℕ) (e : List ℕ) (x : ℕ),
      stepEdge (y :: e) x = x :: stepEdge e (natDiff x y) := by
    intro y e x
    change (match natDiff x y with | 0 => x :: stepEdge e 0 | d + 1 => x :: stepEdge e (d + 1)) = _
    cases natDiff x y <;> rfl
  have hstepEdge_len : ∀ (e : List ℕ) (x : ℕ), (stepEdge e x).length = e.length + 1 := by
    intro e
    induction e with
    | nil => intro x; rfl
    | cons y e ih =>
      intro x
      rw [hstep_eq, List.length_cons, ih, List.length_cons]
  have hstepEdge_head : ∀ (e : List ℕ) (x : ℕ), (stepEdge e x)[0]? = some x := by
    intro e x
    cases e with
    | nil => rfl
    | cons y e => rw [hstep_eq]; rfl
  have hstepEdge_succ : ∀ (e : List ℕ) (x r a b : ℕ),
      (stepEdge e x)[r]? = some a → e[r]? = some b →
        (stepEdge e x)[r + 1]? = some (natDiff a b) := by
    intro e
    induction e with
    | nil => intro x r a b _ hb; simp at hb
    | cons y e ih =>
      intro x r a b ha hb
      rw [hstep_eq] at ha ⊢
      cases r with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
        subst ha; subst hb
        exact hstepEdge_head e _
      | succ r =>
        simp only [List.getElem?_cons_succ] at ha hb ⊢
        exact ih _ r a b ha hb
  have hcheckEdge_ok : ∀ (e : List ℕ) (s : ℕ), checkEdge e = some s →
      s = e.sum ∧ ∀ r, r + 1 < e.length → e.getD r 0 ≤ 2 + (e.drop (r + 1)).sum := by
    intro e
    induction e with
    | nil =>
      intro s hs
      simp only [checkEdge, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, fun r hr => by simp at hr⟩
    | cons x rest ih =>
      intro s hs
      change (match checkEdge rest with
        | none => none
        | some s0 =>
          match rest.isEmpty with
          | true => some x
          | false =>
            match Nat.ble x (2 + s0) with
            | true => some (x + s0)
            | false => none) = some s at hs
      cases hc : checkEdge rest with
      | none => rw [hc] at hs; simp at hs
      | some s' =>
        rw [hc] at hs
        obtain ⟨hsum, hrest⟩ := ih s' hc
        cases rest with
        | nil =>
          simp only [List.isEmpty_nil, Option.some.injEq] at hs
          subst hs
          exact ⟨by simp, fun r hr => by simp at hr⟩
        | cons y rest' =>
          simp only [List.isEmpty_cons] at hs
          cases hb : Nat.ble x (2 + s')
          · simp [hb] at hs
          · simp only [hb, Option.some.injEq] at hs
            subst hs
            have hle : x ≤ 2 + s' := Nat.ble_eq.mp hb
            refine ⟨by simp [hsum], fun r hr => ?_⟩
            cases r with
            | zero => simpa [hsum] using hle
            | succ r =>
              have hr' : r + 1 < (y :: rest').length := by
                simp only [List.length_cons] at hr ⊢
                omega
              simpa using hrest r hr'
  induction xs generalizing edge n with
  | nil => intro k _ hk; simp at hk
  | cons x rest ih =>
    change (match checkEdge (stepEdge edge x) with
      | some _ => checkAll rest (stepEdge edge x)
      | none => false) = true at hloop
    cases hce : checkEdge (stepEdge edge x) with
    | none => rw [hce] at hloop; simp at hloop
    | some sum' =>
      rw [hce] at hloop
      set edge' := stepEdge edge x
      have hlen' : edge'.length = n + 1 := by rw [hstepEdge_len, hlen]
      have hx_eq : gilbreath (b 2) 1 (n + 1) = (x : ℤ) := hxs 0 x (by simp)
      have hedge' : ∀ u, u < n + 1 →
          edge'[u]? = some (gilbreath (b 2) (u + 1) (n + 1 - u)).toNat ∧
            0 ≤ gilbreath (b 2) (u + 1) (n + 1 - u) := by
        intro u
        induction u with
        | zero =>
          intro _
          refine ⟨?_, row_nonneg 1 (n + 1) (by decide)⟩
          rw [hstepEdge_head, Nat.add_zero, Nat.sub_zero, hx_eq]
          simp
        | succ u ihu =>
          intro hu
          obtain ⟨hprev_get, _⟩ := ihu (by omega)
          obtain ⟨hleft_get, hleft_nn⟩ := hedge u (by omega)
          have hsucc := hstepEdge_succ edge x u _ _ hprev_get hleft_get
          change edge'[u + 1]? = _ at hsucc
          have hstep_val : gilbreath (b 2) (u + 2) (n - u) =
              |gilbreath (b 2) (u + 1) (n - u + 1) - gilbreath (b 2) (u + 1) (n - u)| := rfl
          have hidx1 : n + 1 - (u + 1) = n - u := by omega
          have hidx2 : n + 1 - u = n - u + 1 := by omega
          rw [hidx1]
          refine ⟨?_, row_nonneg (u + 2) (n - u) (by omega)⟩
          rw [hsucc, Option.some.injEq, hstep_val, hidx2]
          exact natDiff_eq_abs_toNat _ _ (row_nonneg (u + 1) (n - u + 1) (by omega)) hleft_nn
      intro k r hk hr
      cases k with
      | zero =>
        simp only [Nat.add_zero] at hr ⊢
        obtain ⟨_, hchk⟩ := hcheckEdge_ok edge' sum' hce
        have hchk_r := hchk r (by rw [hlen']; omega)
        have hdrop_sum : ((edge'.drop (r + 1)).sum : ℤ) =
            ∑ j ∈ Finset.range (n - r), gilbreath (b 2) (r + 2 + j) (n - r - j) := by
          have hdrop_len : (edge'.drop (r + 1)).length = n - r := by
            rw [List.length_drop, hlen']; omega
          have hsum_eq : ∀ (m : ℕ), m ≤ n - r →
              ((edge'.drop (r + 1)).take m).sum =
                (∑ j ∈ Finset.range m, gilbreath (b 2) (r + 2 + j) (n - r - j)).toNat := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ihm =>
              have hget_m : (edge'.drop (r + 1))[m]? =
                  some (gilbreath (b 2) (r + 2 + m) (n - r - m)).toNat := by
                rw [List.getElem?_drop]
                have := (hedge' (r + 1 + m) (by omega)).1
                rwa [show r + 1 + m + 1 = r + 2 + m by omega,
                     show n + 1 - (r + 1 + m) = n - r - m by omega] at this
              have htake_succ : (edge'.drop (r + 1)).take (m + 1) =
                  (edge'.drop (r + 1)).take m ++ [(gilbreath (b 2) (r + 2 + m) (n - r - m)).toNat] := by
                rw [List.take_succ_eq_append_getElem (by rw [hdrop_len]; omega)]
                congr 1
                have := List.getElem?_eq_getElem (by rw [hdrop_len]; omega : m < (edge'.drop (r + 1)).length)
                rw [hget_m] at this
                injection this with h
                exact congrArg (fun x => [x]) h.symm
              rw [htake_succ, List.sum_append, List.sum_singleton, ihm (by omega), Finset.sum_range_succ]
              have hnn1 : 0 ≤ ∑ j ∈ Finset.range m, gilbreath (b 2) (r + 2 + j) (n - r - j) :=
                Finset.sum_nonneg (fun j _ => row_nonneg _ _ (by omega))
              have hnn2 : 0 ≤ gilbreath (b 2) (r + 2 + m) (n - r - m) := row_nonneg _ _ (by omega)
              omega
          have hfull := hsum_eq (n - r) le_rfl
          rw [List.take_of_length_le (by rw [hdrop_len])] at hfull
          have hnn_all : 0 ≤ ∑ j ∈ Finset.range (n - r), gilbreath (b 2) (r + 2 + j) (n - r - j) :=
            Finset.sum_nonneg (fun j _ => row_nonneg _ _ (by omega))
          omega
        have hget_r := (hedge' r (by omega)).1
        have hgetD_r : edge'.getD r 0 = (gilbreath (b 2) (r + 1) (n + 1 - r)).toNat := by
          rw [List.getD_eq_getElem?_getD, hget_r]; rfl
        have hnn_r := (hedge' r (by omega)).2
        rw [hgetD_r] at hchk_r
        omega
      | succ k =>
        have hxs' : ∀ (m v : ℕ), rest[m]? = some v → gilbreath (b 2) 1 (n + 1 + m + 1) = (v : ℤ) := by
          intro m v hv
          have := hxs (m + 1) v (by simpa using hv)
          rwa [show n + (m + 1) + 1 = n + 1 + m + 1 by omega] at this
        have hrec := ih edge' (n + 1) hlen' hedge' hxs' hloop k r (by simp at hk; omega) (by omega)
        rwa [show n + 1 + k + 1 - r = n + (k + 1) + 1 - r by omega,
             show n + 1 + k - r = n + (k + 1) - r by omega] at hrec

lemma prefix_lt_240 (t i : ℕ) (ht : 1 ≤ t) (hi : 1 ≤ i) (hlt : t + i < 240) :
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
  let evalFrom : List ℕ → ℕ → ℕ :=
    List.rec (fun idx => 2 * idx + 1) (fun d _ ih idx =>
      match idx + idx / d with
      | 0 => ih 0
      | m + 1 => ih (m + 1))
  let buildDs : ℕ → List ℕ :=
    Nat.rec [] (fun k ds =>
      match evalFrom ds (k + 1) - 1 with
      | 0 => 0 :: ds
      | d + 1 => (d + 1) :: ds)
  have heval_cons : ∀ (d : ℕ) (ds : List ℕ) (idx : ℕ),
      evalFrom (d :: ds) idx = evalFrom ds (idx + idx / d) := by
    intro d ds idx
    change (match idx + idx / d with | 0 => evalFrom ds 0 | m + 1 => evalFrom ds (m + 1)) = _
    cases idx + idx / d <;> rfl
  have hbuild_succ : ∀ (k : ℕ),
      buildDs (k + 1) = (evalFrom (buildDs k) (k + 1) - 1) :: buildDs k := by
    intro k
    change (match evalFrom (buildDs k) (k + 1) - 1 with
      | 0 => 0 :: buildDs k
      | d + 1 => (d + 1) :: buildDs k) = _
    cases evalFrom (buildDs k) (k + 1) - 1 <;> rfl
  have heval_s : ∀ k idx, evalFrom (buildDs k) idx = s k idx := by
    intro k
    induction k with
    | zero => intro idx; rfl
    | succ k ih =>
      intro idx
      rw [hbuild_succ, heval_cons, ih (k + 1), ih]
      rfl
  let natDiff : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
      (fun a ih c => match c with | 0 => a + 1 | c' + 1 => ih c')
  let stepEdge : List ℕ → ℕ → List ℕ :=
    List.rec (fun x => [x]) (fun y _ rec x =>
      match natDiff x y with
      | 0 => x :: rec 0
      | d + 1 => x :: rec (d + 1))
  let checkEdge : List ℕ → Option ℕ :=
    List.rec (some 0) (fun x rest rec =>
      match rec with
      | none => none
      | some s0 =>
        match rest.isEmpty with
        | true => some x
        | false =>
          match Nat.ble x (2 + s0) with
          | true => some (x + s0)
          | false => none)
  let checkAll : List ℕ → List ℕ → Bool :=
    List.rec (fun _ => true) (fun x _ rec edge =>
      let edge' := stepEdge edge x
      match checkEdge edge' with
      | some _ => rec edge'
      | none => false)
  have hgen : ∀ (m nlen : ℕ) (ds xs : List ℕ),
      nlen = 239 →
      ds = buildDs m →
      evalFrom ds (m + 1) = 259 →
      xs = (List.range nlen).map (fun k =>
        natDiff
          (match k + 1 with | 0 => 2 | 2 => 5 | n => evalFrom ds n)
          (match k + 2 with | 0 => 2 | 2 => 5 | n => evalFrom ds n)) →
      checkAll xs [] = true →
      gilbreath (b 2) t (i + 1) ≤
        2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
    intro m nlen ds xs hnlen hds hev48 hxs_eq hchk
    let bAt : ℕ → ℕ := fun n =>
      match n with
      | 0 => 2
      | 2 => 5
      | u => evalFrom ds u
    have hsm : s m (m + 1) = 259 := by
      rw [← heval_s m (m + 1), ← hds]
      exact hev48
    have hlucky_ds : ∀ n, n < 241 → lucky n = evalFrom ds n := by
      intro n hn
      rw [hds, heval_s m n, lucky_eq_s_of_lt m n (by rw [hsm]; omega)]
    have hbAt_ok : ∀ n, n < 241 → b 2 n = ((bAt n : ℕ) : ℤ) := by
      intro n hn
      rcases n with _ | _ | _ | n'
      · simp [b, bAt]
      · simp [b, bAt, hlucky_ds 1 hn]
      · simp [b, bAt]
      · have hne2 : n' + 3 ≠ 2 := by omega
        simp [b, bAt, hne2, hlucky_ds (n' + 3) hn]
    have hxs_len : xs.length = nlen := by
      rw [hxs_eq, List.length_map, List.length_range]
    have hxs_ok : ∀ (k v : ℕ), xs[k]? = some v → gilbreath (b 2) 1 (k + 1) = (v : ℤ) := by
      intro k v hv
      have hk : k < nlen := by
        by_contra! hge
        rw [List.getElem?_eq_none (by rw [hxs_len]; omega)] at hv
        simp at hv
      have hget : xs[k]? = some (natDiff (bAt (k + 1)) (bAt (k + 2))) := by
        rw [hxs_eq]
        simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, bAt]
      rw [hget, Option.some.injEq] at hv
      subst hv
      change |b 2 (k + 2) - b 2 (k + 1)| =
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
          (fun a ih c => match c with | 0 => a + 1 | c' + 1 => ih c') (bAt (k + 1)) (bAt (k + 2)) : ℤ)
      rw [hbAt_ok (k + 1) (by omega), hbAt_ok (k + 2) (by omega)]
      exact abs_sub_eq_natDiff (bAt (k + 1)) (bAt (k + 2))
    have hres := checkAll_sound xs [] 0 rfl (fun _ hr => by omega)
      (fun u v hv => by rw [Nat.zero_add]; exact hxs_ok u v hv) hchk (t + i - 1) (t - 1)
      (by rw [hxs_len, hnlen]; omega) (by omega)
    have h1 : t - 1 + 1 = t := by omega
    have h2 : 0 + (t + i - 1) + 1 - (t - 1) = i + 1 := by omega
    have h3 : 0 + (t + i - 1) - (t - 1) = i := by omega
    rw [h1, h2, h3] at hres
    refine hres.trans ?_
    have hcong : ∑ j ∈ Finset.range i, gilbreath (b 2) (t - 1 + 2 + j) (i - j) =
        ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show t - 1 + 2 + j = t + 1 + j by omega]
    omega
  let ds47 : List ℕ := [240, 236, 234, 230, 222, 218, 210, 204, 200, 194, 192, 188,
    170, 168, 162, 158, 150, 140, 134, 132, 128, 126, 114, 110, 104, 98, 92, 86,
    78, 74, 72, 68, 66, 62, 50, 48, 42, 36, 32, 30, 24, 20, 14, 12, 8, 6, 2]
  let gNat47 : List ℕ := (List.range 239).map (fun k =>
    natDiff
      (match k + 1 with | 0 => 2 | 2 => 5 | n => evalFrom ds47 n)
      (match k + 2 with | 0 => 2 | 2 => 5 | n => evalFrom ds47 n))
  have hcert : ds47 = buildDs 47 ∧ evalFrom ds47 48 = 259 ∧ checkAll gNat47 [] = true := by
    decide
  exact hgen 47 239 ds47 gNat47 rfl hcert.1 hcert.2.1 rfl hcert.2.2

theorem main : H1 → H2 → OMA.R_oeis_a000959_R2.H1 := by
  intro hparab hwide t i ht hi
  by_cases hlt : t + i < 240
  · exact prefix_lt_240 t i ht hi hlt
  · have hge : 240 ≤ t + i := by omega
    by_cases hband : i ≤ 5 * (lucky (t + i)).sqrt + 20
    · have h2 := hparab t i ht hi hge hband
      have hnn : 0 ≤ ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) :=
        Finset.sum_nonneg (fun j _ => row_nonneg _ _ (by omega))
      omega
    · have hgt : 5 * (lucky (t + i)).sqrt + 20 < i := by omega
      have hi2 : 2 ≤ i := by omega
      have hsp := hwide t i ht hi hge hgt
      have hcard :
          ((Finset.range i).filter (fun j =>
            (∑ s ∈ Finset.range (t + 2 + j),
              ((t + 1 + j).choose s : ZMod 2) *
                (((b 2 (i - j + s) - 1) / 2 : ℤ) : ZMod 2)) ≠ 0)).card =
          ((Finset.range i).filter (fun j =>
            ((gilbreath (b 2) (t + 1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)).card := by
        congr 1
        apply Finset.filter_congr
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hpb := parity_binom (t + j) (i - j) (by omega)
        rw [show 1 + (t + j) = t + 1 + j by omega, show t + j + 2 = t + 2 + j by omega,
            show t + j + 1 = t + 1 + j by omega] at hpb
        rw [hpb]
      have hcone := cone_max_bound t i
        (2 + 2 * (((Finset.range i).filter (fun j =>
          ((gilbreath (b 2) (t + 1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)).card : ℤ))
        ht hi2 (fun r hr => by
          have h1 := hsp r hr
          rw [hcard] at h1
          exact_mod_cast h1)
      have hsum := odd_edge_le_sum t i
      omega

end OMA.R_oeis_a000959_R2_H1_R1
