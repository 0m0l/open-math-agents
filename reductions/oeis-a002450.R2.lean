import OMAStatements.S_oeis_a002450

/-!
# Reduction of OEIS A002450 to finite parity words and bounded orbit segments

For the shortcut map, a word of length ℓ acts on its parity class by
`x ↦ (a*x + b)/2^ℓ`. An integral fixed point above two requires at least
two odd steps and a positive divisor `d = 2^ℓ - a` of `b` with `b > 2*d`.

For the ordinary map, suppose the terms at times 0 through 12k+2 stay
at or below 36k and the start is coprime to three. The 12k+1 interior terms
have at most 12k possible values, so the orbit contains a cycle.

Credit: @teamwong111
-/

namespace OMA.R_oeis_a002450_R2

open OMA.S_oeis_a002450 Function

/-- A shortcut word with at least two odd letters has no positive integral fixed point above two. -/
def H1 : Prop :=
  ∀ w : List Bool, 2 ≤ w.count true →
    let c := w.foldr (fun odd (a : ℕ × ℕ) =>
      if odd then (3 * a.1, a.1 + 2 * a.2) else (a.1, 2 * a.2)) (1, 0)
    let d := 2 ^ w.length - c.1
    0 < d → d ∣ c.2 → c.2 ≤ 2*d

/-- Each eligible orbit has a finite window with a height bound that forces a repetition. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n % 3 ≠ 0 →
  ∃ k : ℕ, ∀ t ≤ 12 * k + 2, collatz^[t] n ≤ 36 * k

/-- An integral fixed point above two needs at least two odd letters. -/
lemma twoOddLetters (step : Bool → ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ b (a : ℕ × ℕ), step b a =
      if b then (3 * a.1, a.1 + 2 * a.2) else (a.1, 2 * a.2))
    (w : List Bool) (hw : w ≠ []) (x : ℕ) (hx : 2 < x)
    (eqn : 2 ^ w.length * x = (w.foldr step (1, 0)).1 * x + (w.foldr step (1, 0)).2) :
    2 ≤ w.count true := by
  have bounds (u : List Bool) :
      (u.count true = 0 → u.foldr step (1,0) = (1,0)) ∧
      (u.count true = 1 → (u.foldr step (1,0)).1 = 3 ∧
        2 * (u.foldr step (1,0)).2 ≤ 2 ^ u.length) := by
    induction u with
    | nil => simp
    | cons b u ih =>
      obtain ⟨h0,h1⟩ := ih
      cases b with
      | false =>
        simp only [List.count_cons, List.foldr_cons, hs, List.length_cons, Bool.false_eq_true,
          ↓reduceIte, show (false == true) = false by decide, Nat.add_zero, pow_succ]
        exact ⟨fun h => by rw [h0 h]; rfl, fun h => ⟨(h1 h).1, by linarith [(h1 h).2]⟩⟩
      | true =>
        simp only [List.count_cons, List.foldr_cons, hs, List.length_cons,
          ↓reduceIte, beq_self_eq_true, pow_succ]
        constructor
        · omega
        · intro h
          rw [h0 (by omega)]
          have hpos : 0 < 2 ^ u.length := by positivity
          simp
          omega
  obtain ⟨h0,h1⟩ := bounds w
  by_contra! hf
  by_cases hz : w.count true = 0
  · rw [h0 hz] at eqn
    have hlen : 0 < w.length := List.length_pos_iff.mpr hw
    have hpow : 2 ≤ 2 ^ w.length := (Nat.pow_le_pow_right (n := 2) (by decide) hlen)
    nlinarith [Nat.mul_le_mul_right x hpow]
  · obtain ⟨ha,hb⟩ := h1 (by omega)
    rw [ha] at eqn
    by_cases hlen : w.length < 2
    · have hpos := List.length_pos_iff.mpr hw
      have hw1 : w.length = 1 := by omega
      rw [hw1] at eqn
      norm_num at eqn
      omega
    · have hpow : 4 ≤ 2 ^ w.length := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ w.length)
      nlinarith [Nat.mul_le_mul_right x hpow,
        Nat.mul_le_mul_left (2 ^ w.length) (show 3 ≤ x by omega)]

lemma cycleWord (T : ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (step : Bool → ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ b (a : ℕ × ℕ), step b a =
      if b then (3 * a.1, a.1 + 2 * a.2) else (a.1, 2 * a.2))
    (p n : ℕ) :
    ∃ w : List Bool, w.length = p ∧
      2 ^ p * T^[p] n = (w.foldr step (1, 0)).1 * n + (w.foldr step (1, 0)).2 := by
  induction p generalizing n with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ p ih =>
    obtain ⟨w, hw, eqn⟩ := ih (T n)
    have scale := congrArg (fun d : ℕ => 2*d) eqn
    by_cases h : n % 2 = 0
    · refine ⟨false :: w, by simp [hw], ?_⟩
      have h2 : 2 * T n = n := by rw [hT, if_pos h]; omega
      simp only [iterate_succ_apply, List.foldr_cons, hs, Bool.false_eq_true, ↓reduceIte]
      rw [pow_succ]
      nlinarith [congrArg (fun d : ℕ => (w.foldr step (1, 0)).1*d) h2]
    · refine ⟨true :: w, by simp [hw], ?_⟩
      have h2 : 2 * T n = 3*n+1 := by rw [hT, if_neg h]; omega
      simp only [iterate_succ_apply, List.foldr_cons, hs, ↓reduceIte]
      rw [pow_succ]
      nlinarith [congrArg (fun d : ℕ => (w.foldr step (1, 0)).1*d) h2]

lemma shortcutClock (T : ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (p n : ℕ) : ∃ q, T^[q] (T n) = T (collatz^[p] n) ∧
      (0 < p → n % 2 = 0 → 0 < q) := by
  induction p generalizing n with
  | zero => exact ⟨0, rfl, by omega⟩
  | succ p ih =>
    obtain ⟨q, hq, _⟩ := ih (collatz n)
    rw [iterate_succ_apply collatz]
    by_cases h : n % 2 = 0
    · have hn : T n = collatz n := by simp [hT, collatz, h]
      exact ⟨q+1, by rwa [iterate_succ_apply, hn], by omega⟩
    · have h3 : (3*n+1)%2 = 0 := by omega
      have hn : T n = T (collatz n) := by simp [hT, collatz, h, h3]
      exact ⟨q, by rwa [hn], by simp [h]⟩

lemma cycleReachesOne (h : H1) (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcycle : collatz^[p] n = n) : ∃ t, collatz^[t] n = 1 := by
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  have even_bound (x : ℕ) (he : x % 2 = 0) (hx : collatz^[p] x = x) : x ≤ 4 := by
    obtain ⟨q, hq, hpos⟩ := shortcutClock T (fun _ => rfl) p x
    rw [hx] at hq
    have hqpos := hpos hp he
    obtain ⟨w, hw, ha⟩ := cycleWord T (fun _ => rfl)
      (fun odd a => if odd then (3 * a.1, a.1 + 2 * a.2) else (a.1, 2 * a.2))
      (fun _ _ => rfl) q (T x)
    rw [hq, ← hw] at ha
    have hne : w ≠ [] := by
      intro hh
      subst w
      simp at hw
      omega
    have hsmall : T x ≤ 2 := by
      by_contra! hbig
      let step : Bool → ℕ × ℕ → ℕ × ℕ := fun b a =>
        if b then (3 * a.1, a.1 + 2 * a.2) else (a.1, 2 * a.2)
      have htwo := twoOddLetters step (fun _ _ => rfl) w hne (T x) hbig ha
      have tally (u : List Bool) :
          0 < (u.foldr step (1,0)).1 ∧ u.count true ≤ (u.foldr step (1,0)).2 := by
        induction u with
        | nil => decide
        | cons b u ih =>
          dsimp only [step] at ih
          cases b <;> simp only [List.foldr_cons, List.count_cons, step, Bool.false_eq_true,
            ↓reduceIte, show (false == true) = false by decide, beq_self_eq_true,
            Nat.add_zero] <;> constructor <;> omega
      let c := w.foldr step (1,0)
      let D := 2 ^ w.length
      change D * T x = c.1 * T x + c.2 at ha
      have hb : 0 < c.2 := by have ht := (tally w).2; dsimp [c]; omega
      have hlt : c.1 < D := by
        by_contra! hle
        have hm := Nat.mul_le_mul_right (T x) hle
        omega
      have hd : 0 < D - c.1 := by omega
      have heq : c.2 = (D-c.1) * T x := by rw [Nat.sub_mul]; omega
      have hbound := h w htwo hd ⟨T x, heq⟩
      change c.2 ≤ 2*(D-c.1) at hbound
      nlinarith [Nat.mul_le_mul_left (D-c.1) (show 3 ≤ T x by omega)]
    simp [T, he] at hsmall
    omega
  by_cases he : n % 2 = 0
  · have hB := even_bound n he hcycle
    have hc : n = 2 ∨ n = 4 := by omega
    rcases hc with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · have hn' : collatz n = 3*n+1 := by simp [collatz, he]
    have hp' : collatz^[p] (collatz n) = collatz n := by
      rw [← iterate_succ_apply, iterate_succ_apply', hcycle]
    have hB := even_bound (collatz n) (by rw [hn']; omega) hp'
    exact ⟨0, by change n = 1; omega⟩

theorem modThree_preserved {n : ℕ} (h : n % 3 ≠ 0) :
    (collatz n) % 3 ≠ 0 := by
  unfold collatz
  split <;> omega

theorem modThree_iterate {n : ℕ} (h : n % 3 ≠ 0) (t : ℕ) :
    collatz^[t] n % 3 ≠ 0 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact modThree_preserved ih

theorem reaches_nonmultiple (n : ℕ) (hn : 0 < n) :
    ∃ i, collatz^[i] n % 3 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · obtain ⟨i, hi⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨i + 1, by simpa [Function.iterate_succ_apply, collatz, he] using hi⟩
    · exact ⟨1, by simp [collatz, he]⟩

theorem window_repeat (n k : ℕ) (hm : n % 3 ≠ 0)
    (bound : ∀ t ≤ 12 * k + 2, collatz^[t] n ≤ 36 * k) :
    ∃ i j, i < j ∧ collatz^[i] n = collatz^[j] n := by
  let pairs (d a b q : ℕ) : Finset ℕ :=
    ((Finset.range q).image (fun r => d * r + a)) ∪
    ((Finset.range q).image (fun r => d * r + b))
  have cardPairs (d a b q : ℕ) : (pairs d a b q).card ≤ 2 * q := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (f := fun r => d * r + a) (s := Finset.range q)
    have h2 := Finset.card_image_le (f := fun r => d * r + b) (s := Finset.range q)
    simp only [Finset.card_range] at h1 h2
    omega
  have memPairs {d a b q x r : ℕ} (hr : r < q) (hx : x = d * r + a ∨ x = d * r + b) :
      x ∈ pairs d a b q := by
    rcases hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, h.symm⟩)
  -- Odd values are below 12k since their successor is 3x + 1. An even value
  -- above 18k must have an odd predecessor, so it is 4 or 16 modulo 18.
  let odds := pairs 6 1 5 (2 * k)
  let low := pairs 6 2 4 (3 * k)
  let high := pairs 18 (18 * k + 4) (18 * k + 16) k
  let pool := (odds ∪ low) ∪ high
  have hpool : pool.card ≤ 12 * k := by
    have h1 := cardPairs 6 1 5 (2 * k)
    have h2 := cardPairs 6 2 4 (3 * k)
    have h3 := cardPairs 18 (18 * k + 4) (18 * k + 16) k
    calc
      pool.card ≤ (odds ∪ low).card + high.card := Finset.card_union_le _ _
      _ ≤ odds.card + low.card + high.card := by
        gcongr
        exact Finset.card_union_le _ _
      _ ≤ 12 * k := by
        dsimp only [odds, low, high]
        omega
  let y (i : Fin (12 * k + 1)) := collatz^[(i : ℕ) + 1] n
  have residues {x : ℕ} (hx : x % 3 ≠ 0) :
      x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6)] at hx
    have hb := Nat.mod_lt x (by decide : 0 < 6)
    omega
  have member (i : Fin (12 * k + 1)) : y i ∈ pool := by
    let z := collatz^[(i : ℕ)] n
    have hprev : y i = collatz z := Function.iterate_succ_apply' _ _ _
    have hz : z ≤ 36 * k := bound i (by omega)
    have hy : y i ≤ 36 * k := bound (i + 1) (by omega)
    have hnext : collatz (y i) ≤ 36 * k := by
      simpa only [y, Function.iterate_succ_apply'] using bound ((i : ℕ) + 1 + 1) (by omega)
    have ry := residues (modThree_iterate hm ((i : ℕ) + 1))
    change y i % 6 = 1 ∨ y i % 6 = 2 ∨ y i % 6 = 4 ∨ y i % 6 = 5 at ry
    have py := (Nat.mod_mod_of_dvd (y i) (by decide : 2 ∣ 6)).symm
    by_cases even : y i % 2 = 0
    · by_cases small : y i ≤ 18 * k
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        apply memPairs (r := y i / 6)
        all_goals omega
      · apply Finset.mem_union_right
        have oddPrev : z % 2 ≠ 0 := by
          intro h
          simp [collatz, h] at hprev
          omega
        have pz := (Nat.mod_mod_of_dvd z (by decide : 2 ∣ 6)).symm
        have rz := residues (modThree_iterate hm (i : ℕ))
        change z % 6 = 1 ∨ z % 6 = 2 ∨ z % 6 = 4 ∨ z % 6 = 5 at rz
        simp [collatz, oddPrev] at hprev
        have rz' : z % 6 = 1 ∨ z % 6 = 5 := by omega
        have rh : y i % 18 = 4 ∨ y i % 18 = 16 := by omega
        apply memPairs (r := y i / 18 - k)
        all_goals omega
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      simp [collatz, even] at hnext
      apply memPairs (r := y i / 6)
      all_goals omega
  let f (i : Fin (12 * k + 1)) : {x // x ∈ pool} := ⟨y i, member i⟩
  have hf : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin, Fintype.card_coe] at hc
    omega
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, j, heq, hd⟩ := hf
  have hy : y i = y j := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact ⟨(i : ℕ) + 1, (j : ℕ) + 1, Nat.add_lt_add_right hlt 1, hy⟩
  · exact ⟨(j : ℕ) + 1, (i : ℕ) + 1, Nat.add_lt_add_right hgt 1, hy.symm⟩

theorem repeat_of_window (h : H2) (n : ℕ) (hn : 0 < n) :
    ∃ i j, i < j ∧ collatz^[i] n = collatz^[j] n := by
  obtain ⟨s, hs⟩ := reaches_nonmultiple n hn
  obtain ⟨k, hk⟩ := h (collatz^[s] n) (by omega) hs
  obtain ⟨i, j, hij, hval⟩ := window_repeat (collatz^[s] n) k hs hk
  exact ⟨i + s, j + s, by omega, by simpa [Function.iterate_add_apply] using hval⟩

theorem bounded_of_repeat {n i j : ℕ} (hij : i < j)
    (heq : collatz^[i] n = collatz^[j] n) :
    ∃ B : ℕ, ∀ t : ℕ, collatz^[t] n ≤ B := by
  refine ⟨(Finset.range j).sup (fun t => collatz^[t] n), ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < j
    · exact Finset.le_sup (f := fun s => collatz^[s] n) (Finset.mem_range.mpr ht)
    · have reduced := ih (t - j + i) (by omega)
      rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply] at reduced
      simpa [Nat.sub_add_cancel (by omega : j ≤ t)] using reduced

theorem window_of_bounded {n B : ℕ} (hb : ∀ t, collatz^[t] n ≤ B) :
    ∃ k : ℕ, ∀ t ≤ 12 * k + 2, collatz^[t] n ≤ 36 * k := by
  exact ⟨B, fun t _ => (hb t).trans (by omega)⟩

lemma step_positive {n : ℕ} (hn : 0 < n) : 0 < collatz n := by
  unfold collatz
  split <;> omega

lemma iterate_positive {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < collatz^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact step_positive ih

lemma terminal_of_power_step {x e : ℕ} (hx : ¬ ∃ a : ℕ, x = 2 ^ a)
    (h : collatz x = 2 ^ e) : ∃ k : ℕ, 2 ≤ k ∧ x = (4 ^ k - 1) / 3 := by
  unfold collatz at h
  split at h
  · exact False.elim (hx ⟨e + 1, by rw [pow_succ]; omega⟩)
  · have hx1 : x ≠ 1 := fun eq => hx ⟨0, by simpa using eq⟩
    have he : 4 ≤ e := by
      by_contra! hlt
      interval_cases e <;> omega
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
    · have eq : (4 : ℕ) ^ k = 2 ^ e := by rw [hk, ← two_mul, pow_mul]; norm_num
      exact ⟨k, by omega, by omega⟩
    · have hmod : (2 : ℕ) ^ e % 3 = 2 := by
        rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      omega

lemma terminal_of_hits_power (s n : ℕ) (hx : ¬ ∃ e : ℕ, n = 2 ^ e)
    (hit : ∃ e : ℕ, collatz^[s] n = 2 ^ e) :
    ∃ m k : ℕ, 2 ≤ k ∧ collatz^[m] n = (4 ^ k - 1) / 3 := by
  induction s generalizing n with
  | zero => exact False.elim (hx hit)
  | succ s ih =>
    by_cases h : ∃ e : ℕ, collatz n = 2 ^ e
    · obtain ⟨e, he⟩ := h
      obtain ⟨k, hk, eq⟩ := terminal_of_power_step hx he
      exact ⟨0, k, hk, eq⟩
    · obtain ⟨m, k, hk, eq⟩ := ih (collatz n) h (by simpa [Function.iterate_succ_apply] using hit)
      exact ⟨m + 1, k, hk, by simpa [Function.iterate_succ_apply] using eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002450.main := by
  intro hCycles hWindow n hn hx
  obtain ⟨i, j, hij, eq⟩ := repeat_of_window hWindow n hn
  have loop : collatz^[j - i] (collatz^[i] n) = collatz^[i] n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← eq]
  obtain ⟨t, ht⟩ := cycleReachesOne hCycles _ _ (iterate_positive hn i) (by omega) loop
  apply terminal_of_hits_power (t + i) n hx
  exact ⟨0, by simpa [Function.iterate_add_apply] using ht⟩

/-- An integral endpoint of the affine word follows the prescribed parities at every step. -/
theorem word_sound
    (T : ℕ → ℕ) (hT : ∀ x, T x = if x%2=0 then x/2 else (3*x+1)/2)
    (s : Bool → ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ b (a : ℕ × ℕ), s b a =
      if b then (3 * a.1, a.1 + 2 * a.2) else (a.1, 2 * a.2))
    (w : List Bool) (x y : ℕ)
    (heq : 2^w.length*y = (w.foldr s (1,0)).1*x + (w.foldr s (1,0)).2) :
    T^[w.length] x = y := by
  have odd (u : List Bool) : (u.foldr s (1,0)).1 % 2 = 1 := by
    induction u with
    | nil => rfl
    | cons h u ih =>
      cases h <;> simp [hs, Nat.mul_mod, ih]
  induction w generalizing x with
  | nil => simpa using heq.symm
  | cons b u ih =>
    let a := (u.foldr s (1,0)).1
    let c := (u.foldr s (1,0)).2
    have hoa : a % 2 = 1 := odd u
    rw [List.length_cons, iterate_succ_apply]
    apply ih
    change 2^u.length*y = a*T x+c
    cases b with
    | false =>
      simp only [List.length_cons, pow_succ, List.foldr_cons, hs, Bool.false_eq_true, ↓reduceIte] at heq
      change 2^u.length*2*y = a*x+2*c at heq
      have hm := congrArg (fun z : ℕ => z%2) heq
      have hx : x%2 = 0 := by
        simpa [Nat.add_mod, Nat.mul_mod, hoa] using hm.symm
      have h2 : 2*T x = x := by rw [hT, if_pos hx]; omega
      nlinarith [congrArg (fun z : ℕ => a*z) h2]
    | true =>
      simp only [List.length_cons, pow_succ, List.foldr_cons, hs, ↓reduceIte] at heq
      change 2^u.length*2*y = 3*a*x+(a+2*c) at heq
      have hm := congrArg (fun z : ℕ => z%2) heq
      have hx : x%2 ≠ 0 := by
        intro h
        simp [Nat.add_mod, Nat.mul_mod, h, hoa] at hm
      have h2 : 2*T x = 3*x+1 := by rw [hT, if_neg hx]; omega
      nlinarith [congrArg (fun z : ℕ => a*z) h2]

lemma h1OfConvergence (hconv : ∀ n : ℕ, 0 < n → ∃ s, collatz^[s] n = 1) : H1 := by
  intro w htwo
  let step : Bool → ℕ × ℕ → ℕ × ℕ := fun b a =>
    if b then (3 * a.1, a.1 + 2 * a.2) else (a.1, 2 * a.2)
  let c := w.foldr step (1,0)
  let d := 2 ^ w.length - c.1
  change 0 < d → d ∣ c.2 → c.2 ≤ 2*d
  intro hd ⟨x,hx⟩
  by_cases small : x ≤ 2
  · rw [hx, mul_comm 2]
    exact Nat.mul_le_mul_left _ small
  exfalso
  let T := fun v : ℕ => if v%2 = 0 then v/2 else (3*v+1)/2
  have hle : c.1 ≤ 2^w.length := by dsimp [d] at hd; omega
  have hcoeff : d + c.1 = 2^w.length := Nat.sub_add_cancel hle
  have root : 2^w.length*x = c.1*x+c.2 := by rw [← hcoeff, add_mul, hx, add_comm]
  have hper : IsPeriodicPt T w.length x :=
    word_sound T (fun _ => rfl) step (fun _ _ => rfl) w x x root
  obtain ⟨s,hs⟩ := hconv x (by omega)
  obtain ⟨r,hr,_⟩ := shortcutClock T (fun _ => rfl) s x
  have ht : T^[r+1] x = 2 := by rw [iterate_succ_apply, hr, hs]; rfl
  have hlen : 0 < w.length := by have := @List.count_le_length Bool _ true w; omega
  have hle' : r+1 ≤ w.length*(r+1) := Nat.le_mul_of_pos_left _ hlen
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle'
  have ret : T^[w.length*(r+1)] x = x := hper.mul_const (r+1)
  rw [hk, add_comm (r+1) k, iterate_add_apply, ht] at ret
  have closed (v : ℕ) (hv : v ≤ 2) : T v ≤ 2 := by interval_cases v <;> decide
  have orbit (j : ℕ) : T^[j] 2 ≤ 2 := by
    induction j with
    | zero => decide
    | succ j ih => rw [iterate_succ_apply']; exact closed _ ih
  exact small (ret ▸ orbit k)

theorem dyadic_reaches_one (e : ℕ) : collatz^[e] (2^e) = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    simpa [collatz] using ih

theorem terminal_next (k : ℕ) (hk : 0 < k) :
    collatz ((4^k - 1)/3) = 2^(2*k) := by
  have modSix (j : ℕ) : ∃ q : ℕ, 4^(j+1) = 6*q+4 := by
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨4*q+2, by rw [pow_succ _ (j+1), hq]; omega⟩
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨q, hq⟩ := modSix j
    rw [pow_mul]
    norm_num
    rw [hq]
    unfold collatz
    split <;> omega

theorem all_reach_one (h : type_of% @OMA.S_oeis_a002450.main)
    (n : ℕ) (hn : 0 < n) : ∃ t, collatz^[t] n = 1 := by
  by_cases hpow : ∃ e : ℕ, n = 2^e
  · obtain ⟨e, rfl⟩ := hpow
    exact ⟨e, dyadic_reaches_one e⟩
  · obtain ⟨m, k, hk, ht⟩ := h n hn hpow
    refine ⟨2*k + (m+1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', ht, terminal_next k (by omega)]
    exact dyadic_reaches_one _

theorem bounded_of_reaches_one {n t : ℕ} (ht : collatz^[t] n = 1) :
    ∃ B : ℕ, ∀ s, collatz^[s] n ≤ B := by
  apply bounded_of_repeat (n := n) (i := t) (j := 3+t) (by omega)
  rw [Function.iterate_add_apply, ht]
  decide

theorem window_from_original (h : type_of% @OMA.S_oeis_a002450.main) : H2 := by
  intro n hn _
  obtain ⟨t, ht⟩ := all_reach_one h n hn
  obtain ⟨B, hb⟩ := bounded_of_reaches_one ht
  exact window_of_bounded hb

/-- The original OEIS assertion is equivalent to the two arithmetic and orbit conditions. -/
theorem target_iff : (type_of% @OMA.S_oeis_a002450.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨h1OfConvergence (all_reach_one h), window_from_original h⟩
  · rintro ⟨hCycles, hWindow⟩
    exact OMA.R_oeis_a002450_R2.main hCycles hWindow

end OMA.R_oeis_a002450_R2
