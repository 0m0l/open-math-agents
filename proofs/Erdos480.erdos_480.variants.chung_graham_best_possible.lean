import FormalConjectures.ErdosProblems.«480»

/-! Shorter proof of `Erdos480.erdos_480.variants.chung_graham_best_possible`
via Chung–Graham's even-Fibonacci numeration system `G_i = F_{2i}`. -/

namespace Erdos480Short

open Filter Finset

private def G (i : ℕ) : ℕ := Nat.fib (2 * i)

private lemma G_rec (i : ℕ) : G (i + 2) + G i = 3 * G (i + 1) := by
  unfold G
  have h1 := Nat.fib_add_two (n := 2 * i)
  have h2 := Nat.fib_add_two (n := 2 * i + 1)
  have h3 := Nat.fib_add_two (n := 2 * i + 2)
  rw [show 2 * (i + 2) = 2 * i + 2 + 2 by omega, show 2 * (i + 1) = 2 * i + 2 by omega]
  rw [show 2 * i + 1 + 2 = 2 * i + 2 + 1 by omega, show 2 * i + 1 + 1 = 2 * i + 2 by omega] at h2
  omega

private lemma G_le_succ (i : ℕ) : G i ≤ G (i + 1) := Nat.fib_mono (by omega)
private lemma G_pos (i : ℕ) : 0 < G (i + 1) := Nat.fib_pos.2 (by omega)
private lemma G_double (i : ℕ) : 2 * G (i + 1) ≤ G (i + 2) := by
  have := G_rec i; have := G_le_succ i; omega

private lemma G_ge_pow (k : ℕ) : 2 ^ k ≤ G (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ']; exact (Nat.mul_le_mul_left 2 ih).trans (G_double k)

private noncomputable def τ : ℝ := (3 - Real.sqrt 5) / 2

private lemma τ_sq : τ ^ 2 = 3 * τ - 1 := by
  unfold τ; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma τ_bounds : (3 : ℝ) / 8 < τ ∧ τ < 2 / 5 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold τ; constructor <;> nlinarith

private lemma τ_pos : 0 < τ := by linarith [τ_bounds.1]
private lemma sqrt5_eq : Real.sqrt 5 = 3 - 2 * τ := by unfold τ; ring

private lemma pow_root (y : ℝ) (hy : y ^ 2 = 3 * y - 1) (i : ℕ) :
    y ^ (i + 1) = (G (i + 1) : ℝ) * y - (G i : ℝ) ∧
    y ^ (i + 2) = (G (i + 2) : ℝ) * y - (G (i + 1) : ℝ) := by
  induction i with
  | zero =>
    have h0 : G 0 = 0 := rfl; have h1 : G 1 = 1 := rfl; have h2 : G 2 = 3 := by decide
    refine ⟨by simp [h0, h1], ?_⟩
    rw [h2, h1]; push_cast; linarith
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : (G (i + 3) : ℝ) + (G (i + 1) : ℝ) = 3 * (G (i + 2) : ℝ) := by exact_mod_cast G_rec (i + 1)
    have : y ^ (i + 3) = y * y ^ (i + 2) := by ring
    rw [show i + 1 + 2 = i + 3 by omega, this, ih.2]
    linear_combination (G (i + 2) : ℝ) * hy - y * hrec

private lemma τ_pow (i : ℕ) : τ ^ (i + 1) = (G (i + 1) : ℝ) * τ - (G i : ℝ) :=
  (pow_root τ τ_sq i).1

private lemma binet (i : ℕ) :
    Real.sqrt 5 * (G (i + 1) : ℝ) * τ ^ (i + 1) = 1 - τ ^ (2 * (i + 1)) := by
  have h1 := (pow_root (3 - τ) (by linear_combination τ_sq) i).1
  have h2 := τ_pow i
  have h3 : (3 - τ) * τ = 1 := by linear_combination -τ_sq
  have h4 : (3 - τ) ^ (i + 1) * τ ^ (i + 1) = 1 := by rw [← mul_pow, h3, one_pow]
  have h6 : Real.sqrt 5 * (G (i + 1) : ℝ) = (3 - τ) ^ (i + 1) - τ ^ (i + 1) := by
    rw [h1, h2, sqrt5_eq]; ring
  rw [h6, show τ ^ (2 * (i + 1)) = τ ^ (i + 1) * τ ^ (i + 1) by ring]
  linear_combination h4

private noncomputable def wt (p : ℕ) : ℝ := τ ^ (p + 1)
private noncomputable def wv (p : ℕ) : ℝ := 1 / (G (p + 1) : ℝ)
private noncomputable def ww (p : ℕ) : ℝ := τ ^ (2 * (p + 1)) / (G (p + 1) : ℝ)

private lemma wt_pos (p : ℕ) : 0 < wt p := pow_pos τ_pos _
private lemma wv_pos (p : ℕ) : 0 < wv p := div_pos one_pos (Nat.cast_pos.2 (G_pos p))
private lemma ww_pos (p : ℕ) : 0 < ww p := div_pos (pow_pos τ_pos _) (Nat.cast_pos.2 (G_pos p))

private lemma wv_eq (p : ℕ) : wv p = Real.sqrt 5 * wt p + ww p := by
  unfold wv wt ww
  have hG : (0 : ℝ) < G (p + 1) := Nat.cast_pos.2 (G_pos p)
  field_simp; linarith [binet p]

private lemma ww_succ_le (p : ℕ) : ww (p + 1) ≤ ww p / 8 := by
  unfold ww
  have hG1 : (0 : ℝ) < G (p + 1) := Nat.cast_pos.2 (G_pos p)
  have hG2 : (0 : ℝ) < G (p + 2) := Nat.cast_pos.2 (G_pos (p + 1))
  have hd : 2 * (G (p + 1) : ℝ) ≤ G (p + 2) := by exact_mod_cast G_double p
  have ht : τ ^ 2 ≤ 1 / 4 := by nlinarith [τ_bounds.2, τ_pos]
  rw [show τ ^ (2 * (p + 1 + 1)) = τ ^ (2 * (p + 1)) * τ ^ 2 by ring, div_le_iff₀ hG2]
  have e2 : τ ^ (2 * (p + 1)) / (G (p + 1) : ℝ) / 8 * G (p + 2) =
      τ ^ (2 * (p + 1)) * ((G (p + 2) : ℝ) / (8 * G (p + 1))) := by field_simp
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos τ_pos _).le
  rw [le_div_iff₀ (by positivity)]; nlinarith

private lemma ww_anti {i j : ℕ} (h : i ≤ j) : ww j ≤ ww i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => linarith [ww_succ_le j, ww_pos j]

private noncomputable def val (w : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | i, x :: xs => (x : ℝ) * w i + val w (i + 1) xs

private def nval (g : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, x :: xs => x * g i + nval g (i + 1) xs

private lemma nval_cast (g : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    (nval g i l : ℝ) = val (fun t => (g t : ℝ)) i l := by
  induction l generalizing i with
  | nil => simp [nval, val]
  | cons x xs ih => simp only [nval, val]; push_cast; rw [ih]

private lemma val_nonneg {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t) (l : List ℕ) (i : ℕ) : 0 ≤ val w i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i)) (ih _)

private lemma val_lin (a b : ℝ) (f g : ℕ → ℝ) (l : List ℕ) (i : ℕ) :
    val (fun t => a * f t + b * g t) i l = a * val f i l + b * val g i l := by
  induction l generalizing i with
  | nil => simp [val]
  | cons x xs ih => simp only [val, ih]; ring

private lemma val_wt (l : List ℕ) (i : ℕ) :
    val wt i l = τ * val (fun t => (G (t + 1) : ℝ)) i l - val (fun t => (G t : ℝ)) i l := by
  have heq : wt = fun t => τ * (G (t + 1) : ℝ) + (-1) * (G t : ℝ) := funext fun t => by
    unfold wt; linarith [τ_pow t]
  rw [heq, val_lin]; ring

private lemma val_wv (l : List ℕ) (i : ℕ) :
    val wv i l = Real.sqrt 5 * val wt i l + val ww i l := by
  have heq : wv = fun t => Real.sqrt 5 * wt t + 1 * ww t := funext fun t => by
    rw [one_mul]; exact wv_eq t
  rw [heq, val_lin, one_mul]

private def nxt (s : Bool) (x : ℕ) : Bool := if x = 0 then false else if x = 1 then s else true

private def adm : Bool → List ℕ → Prop
  | _, [] => True
  | s, x :: xs => x ≤ 2 ∧ (x = 2 → s = false) ∧ adm (nxt s x) xs

private def finS : Bool → List ℕ → Bool
  | s, [] => s
  | s, x :: xs => finS (nxt s x) xs

private lemma adm_mono (l : List ℕ) : adm true l → adm false l := by
  induction l with
  | nil => intro _; trivial
  | cons x xs ih =>
    rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun _ => rfl, ?_⟩
    have hx : x = 0 ∨ x = 1 := by
      rcases Nat.lt_or_ge x 2 with h | h
      · omega
      · exact absurd (h2 (by omega)) (by decide)
    rcases hx with rfl | rfl
    · exact h3
    · exact ih h3

private lemma adm_tail (s : Bool) (x : ℕ) (xs : List ℕ) (h : adm s (x :: xs)) :
    x ≤ 2 ∧ adm false xs := by
  rcases h with ⟨h1, _, h3⟩
  refine ⟨h1, ?_⟩
  cases hn : nxt s x with
  | false => rwa [hn] at h3
  | true => exact adm_mono xs (hn ▸ h3)

private lemma tb (l : List ℕ) (i : ℕ) :
    (adm false l → val wt i l < τ ^ i) ∧ (adm true l → val wt i l < τ ^ i * (1 - τ)) := by
  induction l generalizing i with
  | nil =>
    have hp : 0 < τ ^ i := pow_pos τ_pos i
    exact ⟨fun _ => hp, fun _ => mul_pos hp (by linarith [τ_bounds.2])⟩
  | cons x xs ih =>
    obtain ⟨ihF, ihR⟩ := ih (i + 1)
    have hp : 0 < τ ^ i := pow_pos τ_pos i
    have hlt := τ_bounds.2; have hsq := τ_sq
    have hpow : τ ^ (i + 1) = τ ^ i * τ := by ring
    have hw : wt i = τ ^ i * τ := hpow
    have e : τ ^ i * τ * (1 - τ) = τ ^ i * (1 - τ) - τ ^ i * τ := by
      linear_combination -(τ ^ i) * hsq
    rw [hpow] at ihF ihR
    have hhalf : τ ^ i * τ ≤ τ ^ i * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hp.le
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> rw [val, hw] <;> interval_cases x
    · have := ihF h3; push_cast; linarith
    · have := ihF h3; push_cast; linarith
    · have := ihR h3; push_cast; linarith
    · have := ihF h3; push_cast; linarith
    · have := ihR h3; push_cast; linarith
    · exact absurd (h2 rfl) (by decide)

private lemma wb (l : List ℕ) (s : Bool) (i : ℕ) (h : adm s l) :
    val ww (i + 1) l ≤ 2 / 7 * ww i := by
  induction l generalizing s i with
  | nil => rw [val]; linarith [ww_pos i]
  | cons x xs ih =>
    rcases h with ⟨h1, _, h3⟩
    have hi := ih (nxt s x) (i + 1) h3
    have hx : (x : ℝ) * ww (i + 1) ≤ 2 * ww (i + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (ww_pos _).le
    rw [val]; linarith [ww_succ_le i, ww_pos (i + 1)]

private lemma vb (l : List ℕ) (i : ℕ) :
    (adm false l → val wv i l ≤ wv i + ∑ t ∈ range l.length, wv (i + t)) ∧
    (adm true l → val wv i l ≤ ∑ t ∈ range l.length, wv (i + t)) := by
  induction l generalizing i with
  | nil => exact ⟨fun _ => by simp [val]; linarith [wv_pos i], fun _ => by simp [val]⟩
  | cons x xs ih =>
    obtain ⟨ihF, ihR⟩ := ih (i + 1)
    have hsum : ∑ t ∈ range (x :: xs).length, wv (i + t) =
        ∑ t ∈ range xs.length, wv (i + 1 + t) + wv i := by
      rw [List.length_cons, sum_range_succ']
      exact congrArg (· + wv i) (sum_congr rfl fun t _ => by congr 1; omega)
    have hmono : wv (i + 1) ≤ wv i := one_div_le_one_div_of_le (Nat.cast_pos.2 (G_pos i)) (by exact_mod_cast G_le_succ (i + 1))
    rw [hsum]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> rw [val] <;> interval_cases x
    · have := ihF h3; push_cast; linarith [wv_pos i]
    · have := ihF h3; push_cast; linarith [wv_pos i]
    · have := ihR h3; push_cast; linarith
    · have := ihF h3; push_cast; linarith [wv_pos i]
    · have := ihR h3; push_cast; linarith
    · exact absurd (h2 rfl) (by decide)

private lemma nval_append (g : ℕ → ℕ) (d : ℕ) (l : List ℕ) (i : ℕ) :
    nval g i (l ++ [d]) = nval g i l + d * g (i + l.length) := by
  induction l generalizing i with
  | nil => simp [nval]
  | cons x xs ih =>
    simp only [List.cons_append, nval, ih, List.length_cons]
    rw [show i + (xs.length + 1) = i + 1 + xs.length by omega]; ring

private lemma finS_append (d : ℕ) (l : List ℕ) (s : Bool) :
    finS s (l ++ [d]) = nxt (finS s l) d := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (nxt s x)

private lemma adm_append (d : ℕ) (hd : d ≤ 2) (l : List ℕ) (s : Bool)
    (h : adm s l) (h2 : d = 2 → finS s l = false) : adm s (l ++ [d]) := by
  induction l generalizing s with
  | nil => exact ⟨hd, h2, trivial⟩
  | cons x xs ih => exact ⟨h.1, h.2.1, ih (nxt s x) h.2.2 h2⟩

private lemma exists_rep (n : ℕ) : ∃ l : List ℕ, adm false l ∧ nval (fun t => G (t + 1)) 0 l = n := by
  have ex_aux : ∀ K : ℕ,
      (∀ m < G (K + 1), ∃ l : List ℕ, l.length = K ∧ adm false l ∧ nval (fun t => G (t + 1)) 0 l = m) ∧
      (∀ m, m + G K < G (K + 1) → ∃ l : List ℕ, l.length = K ∧ adm false l ∧ finS false l = false ∧
        nval (fun t => G (t + 1)) 0 l = m) := fun K => by
    induction K with
    | zero =>
      exact ⟨fun m hm => ⟨[], rfl, trivial, by dsimp [nval]; rw [show G (0 + 1) = 1 from rfl] at hm; omega⟩,
        fun m hm => ⟨[], rfl, trivial, rfl, by dsimp [nval]; rw [show G (0 + 1) = 1 from rfl, show G 0 = 0 from rfl] at hm; omega⟩⟩
    | succ K ih =>
      obtain ⟨iha, ihb⟩ := ih
      have hrec : G (K + 1 + 1) + G K = 3 * G (K + 1) := G_rec K; have hle := G_le_succ K
      constructor
      · intro m hm
        by_cases c1 : m < G (K + 1)
        · obtain ⟨l, hl, ha, hv⟩ := iha m c1
          exact ⟨l ++ [0], by simp [hl], adm_append 0 (by decide) l false ha (by simp), by rw [nval_append, hv]; simp⟩
        · by_cases c2 : m < 2 * G (K + 1)
          · obtain ⟨l, hl, ha, hv⟩ := iha (m - G (K + 1)) (by omega)
            exact ⟨l ++ [1], by simp [hl], adm_append 1 (by decide) l false ha (by simp), by rw [nval_append, hv, hl]; simp; omega⟩
          · obtain ⟨l, hl, ha, hf, hv⟩ := ihb (m - 2 * G (K + 1)) (by omega)
            exact ⟨l ++ [2], by simp [hl], adm_append 2 le_rfl l false ha (fun _ => hf), by rw [nval_append, hv, hl]; simp; omega⟩
      · intro m hm
        by_cases c1 : m < G (K + 1)
        · obtain ⟨l, hl, ha, hv⟩ := iha m c1
          exact ⟨l ++ [0], by simp [hl], adm_append 0 (by decide) l false ha (by simp), by rw [finS_append]; rfl, by rw [nval_append, hv]; simp⟩
        · obtain ⟨l, hl, ha, hf, hv⟩ := ihb (m - G (K + 1)) (by omega)
          exact ⟨l ++ [1], by simp [hl], adm_append 1 (by decide) l false ha (by simp), by rw [finS_append, hf]; rfl, by rw [nval_append, hv, hl]; simp; omega⟩
  obtain ⟨l, _, ha, hv⟩ := (ex_aux n).1 n (Nat.lt_two_pow_self.trans_le (G_ge_pow n))
  exact ⟨l, ha, hv⟩

private lemma val_zero (l : List ℕ) (i : ℕ) (h : val wt i l = 0) : val ww i l = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [val] at h ⊢
    have h1 : 0 ≤ (x : ℝ) * wt i := mul_nonneg (Nat.cast_nonneg _) (wt_pos i).le
    have h2 : 0 ≤ val wt (i + 1) xs := val_nonneg (fun t => (wt_pos t).le) xs (i + 1)
    have hx : (x : ℝ) = 0 := (mul_eq_zero.1 (by linarith)).resolve_right (wt_pos i).ne'
    rw [hx, ih (i + 1) (by linarith)]; ring

private def LexR (B R : ℝ) : Prop :=
  (B = 0 → R = 0) ∧ (0 < B → 0 ≤ R ∧ ∀ j : ℕ, B = wt j → ww j ≤ R)

private lemma lex (la lb : List ℕ) (i : ℕ) (ha : adm false la) (hb : adm false lb) :
    LexR (val wt i la - val wt i lb) (val ww i la - val ww i lb) := by
  induction la generalizing lb i with
  | nil =>
    have h0 := val_nonneg (fun t => (wt_pos t).le) lb i
    rw [val, val]
    exact ⟨fun hB => by linarith [val_zero lb i (by linarith)], fun hB => absurd hB (by linarith)⟩
  | cons x xs ih =>
    have core : ∀ y ys, adm false (y :: ys) →
        LexR (val wt i (x :: xs) - val wt i (y :: ys)) (val ww i (x :: xs) - val ww i (y :: ys)) := fun y ys hb' => by
      obtain ⟨_, hxs⟩ := adm_tail false x xs ha
      obtain ⟨_, hys⟩ := adm_tail false y ys hb'
      have ihh := ih ys (i + 1) hxs hys
      rw [val, val, val, val]
      by_cases hxy : x = y
      · subst hxy; convert ihh using 1 <;> ring
      · have hwt := wt_pos i; have hww := ww_pos i
        have hTa0 := val_nonneg (fun t => (wt_pos t).le) xs (i + 1)
        have hTb0 := val_nonneg (fun t => (wt_pos t).le) ys (i + 1)
        have hTa : val wt (i + 1) xs < wt i := (tb xs (i + 1)).1 hxs
        have hTb : val wt (i + 1) ys < wt i := (tb ys (i + 1)).1 hys
        have hWa0 := val_nonneg (fun t => (ww_pos t).le) xs (i + 1)
        have hWb : val ww (i + 1) ys ≤ 2 / 7 * ww i := wb ys false i hys
        have hup : (x : ℝ) * wt i + val wt (i + 1) xs < τ ^ i := (tb (x :: xs) i).1 ha
        rcases Nat.lt_or_gt_of_ne hxy with h | h
        · have h1 : ((x : ℝ) + 1) * wt i ≤ y * wt i := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hwt.le
          have hB : (x : ℝ) * wt i + val wt (i + 1) xs - ((y : ℝ) * wt i + val wt (i + 1) ys) < 0 := by linarith
          exact ⟨fun h0 => absurd h0 hB.ne, fun h0 => absurd h0 (not_lt.2 hB.le)⟩
        · have h1 : ((y : ℝ) + 1) * wt i ≤ x * wt i := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hwt.le
          have h2 : ((y : ℝ) + 1) * ww i ≤ x * ww i := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hww.le
          have hB : 0 < (x : ℝ) * wt i + val wt (i + 1) xs - ((y : ℝ) * wt i + val wt (i + 1) ys) := by linarith
          refine ⟨fun h0 => absurd h0 hB.ne', fun _ => ⟨by linarith, fun j hj => ?_⟩⟩
          have hy0 : 0 ≤ (y : ℝ) * wt i := mul_nonneg (Nat.cast_nonneg _) hwt.le
          have hij : i ≤ j := by
            by_contra hc
            have := pow_le_pow_of_le_one τ_pos.le (by linarith [τ_bounds.2]) (show j + 1 ≤ i by omega)
            have : wt j = τ ^ (j + 1) := rfl
            linarith
          rcases eq_or_lt_of_le hij with rfl | hlt
          · have hlt2 : (x : ℝ) - y - 1 < 1 := lt_of_mul_lt_mul_right (by linarith : ((x : ℝ) - y - 1) * wt i < 1 * wt i) hwt.le
            have hx1 : x = y + 1 := by
              have : x < y + 2 := by exact_mod_cast (show (x : ℝ) < ((y + 2 : ℕ) : ℝ) by push_cast; linarith)
              omega
            have hx1R : (x : ℝ) = y + 1 := by exact_mod_cast hx1
            have hW := ihh.1 (by rw [hx1R] at hj; linarith)
            rw [hx1R]; linarith
          · linarith [ww_succ_le i, ww_anti (show i + 1 ≤ j by omega), ww_pos (i + 1)]
    cases lb with
    | nil =>
      have h := core 0 [] ⟨by decide, by simp, trivial⟩
      simpa [val] using h
    | cons y ys => exact core y ys hb

private lemma unit (n : ℕ) (hn : 1 ≤ n) (k : ℤ) (hN : (n : ℤ) ^ 2 - 3 * n * k + k ^ 2 = 1)
    (hB0 : 0 < (n : ℝ) * τ - k) (hB1 : (n : ℝ) * τ - k < 1) :
    ∃ j : ℕ, n = G (j + 1) ∧ (n : ℝ) * τ - k = wt j := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    have htp := τ_pos; have htl := τ_bounds.2; have hsq := τ_sq
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk0 : 0 ≤ k := by
      have : (-1 : ℤ) < k := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < k by push_cast; nlinarith)
      omega
    have hkn : k < n := by exact_mod_cast (show (k : ℝ) < n by nlinarith)
    rcases eq_or_lt_of_le hk0 with rfl | hk
    · have hn1 : n = 1 := by
        by_contra hne; have : (2 : ℤ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        nlinarith
      subst hn1; exact ⟨0, rfl, by simp [wt]⟩
    · set n' : ℕ := k.toNat
      have hn' : (n' : ℤ) = k := Int.toNat_of_nonneg hk0
      have hn'1 : 1 ≤ n' := by omega
      have hn'n : n' < n := by omega
      have hN' : (n' : ℤ) ^ 2 - 3 * n' * (3 * k - n) + (3 * k - n) ^ 2 = 1 := by
        rw [hn']; linear_combination hN
      have hkR : (n' : ℝ) = k := by exact_mod_cast hn'
      have h2n : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      set B := (n : ℝ) * τ - k; set A := (3 - τ) * n - k
      have hAB : A * B = 1 := by
        have h1 : (((n : ℤ) ^ 2 - 3 * n * k + k ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hN
        push_cast at h1; dsimp [A, B]; linear_combination h1 - (n : ℝ) ^ 2 * hsq
      have hAgt : 3 - τ < A := by
        have : 0 ≤ ((n : ℝ) - 2) * (3 - 2 * τ) := mul_nonneg (by linarith) (by linarith)
        dsimp [A, B] at hB0 ⊢; nlinarith
      have hB' : (n' : ℝ) * τ - ((3 * k - (n : ℤ) : ℤ) : ℝ) = B * (3 - τ) := by
        rw [hkR]; push_cast; dsimp [B]; linear_combination (n : ℝ) * hsq
      have hB'0 : 0 < (n' : ℝ) * τ - ((3 * k - (n : ℤ) : ℤ) : ℝ) := by rw [hB']; exact mul_pos hB0 (by linarith)
      have hB'1 : (n' : ℝ) * τ - ((3 * k - (n : ℤ) : ℤ) : ℝ) < 1 := by
        rw [hB']; nlinarith [mul_pos hB0 (show 0 < A - (3 - τ) by linarith)]
      obtain ⟨j, hj1, hj2⟩ := ih n' hn'n hn'1 (3 * k - n) hN' hB'0 hB'1
      have h3 : (3 - τ) * τ = 1 := by linear_combination -hsq
      have hBj : B = wt (j + 1) := by
        have h4 : wt (j + 1) = wt j * τ := by unfold wt; ring
        rw [h4, ← hj2, hB']; linear_combination -B * h3
      have hkG : (k : ℝ) = G (j + 1) := by rw [← hkR, hj1]
      have h5 : ((3 * k - (n : ℤ) : ℤ) : ℝ) = (G j : ℤ) := by
        have hpow := τ_pow j; have h6 : wt j = τ ^ (j + 1) := rfl
        rw [h6, hpow, hkR, hkG] at hj2; push_cast at hj2 ⊢; linarith
      have h6 : 3 * k - n = G j := by exact_mod_cast h5
      have h7 : (G (j + 2) : ℤ) + G j = 3 * G (j + 1) := by exact_mod_cast G_rec j
      have h8 : k = G (j + 1) := by exact_mod_cast hkG
      exact ⟨j + 1, by exact_mod_cast (show (n : ℤ) = G (j + 2) by linarith), hBj⟩

private lemma key_real (n : ℕ) (hn : 1 ≤ n) (k : ℤ) (B R : ℝ)
    (hBk : B = (n : ℝ) * τ - k) (hB1 : B < 1) (hB1' : -1 < B)
    (hpos : 0 < B → 0 ≤ R ∧ ∀ j : ℕ, B = wt j → ww j ≤ R) (hneg : B < 0 → R ≤ 0) :
    1 ≤ (n : ℝ) * |Real.sqrt 5 * B + R| := by
  have hsq := τ_sq
  have hs5 : 11 / 5 < Real.sqrt 5 := by linarith [τ_bounds.2, sqrt5_eq]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℤ := (n : ℤ) ^ 2 - 3 * n * k + k ^ 2
  set A : ℝ := (3 - τ) * n - k
  have hAB : A * B = N := by
    dsimp [N, A]; rw [hBk]; push_cast; linear_combination -(n : ℝ) ^ 2 * hsq
  have hA2 : A = Real.sqrt 5 * n + B := by dsimp [A]; rw [hBk, sqrt5_eq]; ring
  have hApos : 0 < A := by nlinarith
  have hprod : (n : ℝ) * (Real.sqrt 5 * B) = N - B ^ 2 := by rw [← hAB, hA2]; ring
  have hB0 : B ≠ 0 := fun h0 => by
    have htau : τ = k / (n : ℝ) := by rw [eq_div_iff (by linarith)]; linarith
    have hirr : Irrational (Real.sqrt 5) := by simpa using Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
    exact hirr ⟨3 - 2 * ((k : ℚ) / n), by push_cast; rw [sqrt5_eq, htau]⟩
  rcases lt_or_gt_of_ne hB0 with hBneg | hBpos
  · have hR := hneg hBneg
    have hN1 : N < 0 := by exact_mod_cast (show (N : ℝ) < 0 by rw [← hAB]; exact mul_neg_of_pos_of_neg hApos hBneg)
    have hN2 : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
    rw [abs_of_neg (by nlinarith : Real.sqrt 5 * B + R < 0)]
    have : (n : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hR
    nlinarith [sq_nonneg B]
  · obtain ⟨hR, hcrit⟩ := hpos hBpos
    have hN1 : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by rw [← hAB]; exact mul_pos hApos hBpos)
    rw [abs_of_pos (by nlinarith : 0 < Real.sqrt 5 * B + R)]
    by_cases hNone : N = 1
    · obtain ⟨j, hj1, hj2⟩ := unit n hn k hNone (by rw [← hBk]; exact hBpos) (by rw [← hBk]; exact hB1)
      rw [← hBk] at hj2
      have hone : (n : ℝ) * wv j = 1 := by
        rw [hj1]; unfold wv; have := Nat.cast_pos (α := ℝ).2 (G_pos j); field_simp
      have hle : wv j ≤ Real.sqrt 5 * B + R := by rw [wv_eq, ← hj2]; linarith [hcrit j hj2]
      nlinarith
    · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      have : 0 ≤ (n : ℝ) * R := mul_nonneg (by linarith) hR
      nlinarith

private noncomputable def cc : ℝ := 1 + ∑' k : ℕ+, (1 : ℝ) / (Nat.fib (2 * (k : ℕ)) : ℝ)

private lemma summ : Summable fun k : ℕ+ => (1 : ℝ) / (Nat.fib (2 * (k : ℕ)) : ℝ) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_geometric_two.mul_left 2).comp_injective PNat.coe_injective)
  obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  dsimp only [Function.comp_apply]; rw [hj]
  have h2 : (2 : ℝ) ^ j ≤ (Nat.fib (2 * (j + 1)) : ℝ) := by exact_mod_cast G_ge_pow j
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)]
  have h4 : 2 * ((1 : ℝ) / 2) ^ (j + 1) * (2 : ℝ) ^ j = 1 := by rw [pow_succ, one_div, inv_pow]; field_simp
  nlinarith [show (0 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ (j + 1) by positivity]

private lemma cc_ge : 1 ≤ cc := by
  have : 0 ≤ ∑' k : ℕ+, (1 : ℝ) / (Nat.fib (2 * (k : ℕ)) : ℝ) := tsum_nonneg fun _ => by positivity
  unfold cc; linarith

private noncomputable def rep (n : ℕ) : List ℕ := Classical.choose (exists_rep n)
private lemma rep_spec (n : ℕ) : adm false (rep n) ∧ nval (fun t => G (t + 1)) 0 (rep n) = n :=
  Classical.choose_spec (exists_rep n)

private noncomputable def xseq (n : ℕ) : ℝ := val wv 0 (rep n) / cc

private lemma xseq_mem (n : ℕ) : xseq n ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := cc_ge
  have h0 : 0 ≤ val wv 0 (rep n) := val_nonneg (fun t => (wv_pos t).le) _ 0
  have hpart : ∑ t ∈ range (rep n).length, wv t ≤ cc - 1 := by
    have h := Summable.sum_le_tsum ((range (rep n).length).map ⟨Nat.succPNat, Nat.succPNat_injective⟩)
      (fun _ _ => by positivity) summ
    rw [sum_map] at h; simp only [Function.Embedding.coeFn_mk] at h
    have heq : ∑ t ∈ range (rep n).length, wv t =
        ∑ t ∈ range (rep n).length, (1 : ℝ) / (Nat.fib (2 * ((Nat.succPNat t : ℕ+) : ℕ)) : ℝ) := rfl
    unfold cc; linarith
  have h2 := (vb (rep n) 0).1 (rep_spec n).1
  simp only [Nat.zero_add] at h2
  have h4 : wv 0 = 1 := by simp [wv, G]
  have h1 : val wv 0 (rep n) ≤ cc := by linarith
  exact ⟨div_nonneg h0 (by linarith), (div_le_one (by linarith)).2 h1⟩

private lemma main_bound (m n : ℕ) (hn : 1 ≤ n) :
    1 / cc ≤ (n : ℝ) * |xseq (m + n) - xseq m| := by
  have hc : 0 < cc := by linarith [cc_ge]
  obtain ⟨ha, hva⟩ := rep_spec (m + n)
  obtain ⟨hb, hvb⟩ := rep_spec m
  have hua : val wt 0 (rep (m + n)) = τ * (m + n : ℕ) - (nval G 0 (rep (m + n)) : ℕ) := by
    rw [val_wt, ← nval_cast, ← nval_cast, hva]
  have hub : val wt 0 (rep m) = τ * (m : ℕ) - (nval G 0 (rep m) : ℕ) := by
    rw [val_wt, ← nval_cast, ← nval_cast, hvb]
  have hD : val wv 0 (rep (m + n)) - val wv 0 (rep m) =
      Real.sqrt 5 * (val wt 0 (rep (m + n)) - val wt 0 (rep m)) +
      (val ww 0 (rep (m + n)) - val ww 0 (rep m)) := by rw [val_wv, val_wv]; ring
  have ha0 := val_nonneg (fun t => (wt_pos t).le) (rep (m + n)) 0
  have hb0 := val_nonneg (fun t => (wt_pos t).le) (rep m) 0
  have ha1 : val wt 0 (rep (m + n)) < 1 := by simpa using (tb (rep (m + n)) 0).1 ha
  have hb1 : val wt 0 (rep m) < 1 := by simpa using (tb (rep m) 0).1 hb
  have hl1 := lex (rep (m + n)) (rep m) 0 ha hb
  have hl2 := lex (rep m) (rep (m + n)) 0 hb ha
  have hk : 1 ≤ (n : ℝ) * |val wv 0 (rep (m + n)) - val wv 0 (rep m)| := by
    rw [hD]
    refine key_real n hn (((nval G 0 (rep (m + n)) : ℕ) : ℤ) - (nval G 0 (rep m) : ℕ)) _ _ ?_
      (by linarith) (by linarith) hl1.2 fun hneg => by linarith [(hl2.2 (by linarith)).1]
    rw [hua, hub]; push_cast; ring
  unfold xseq
  rw [← sub_div, abs_div, abs_of_pos hc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hk hc.le

end Erdos480Short

theorem OMA.solution : type_of% @Erdos480.erdos_480.variants.chung_graham_best_possible := by
  open Erdos480Short Filter in
  intro c ε hε h
  have hcc : c = cc := rfl
  have hle : 1 / c ≤ 1 / c - ε := le_trans (le_ciInf fun n => by
    refine le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of ⟨(n : ℕ), fun m => ?_⟩))
      (Eventually.of_forall fun m => hcc ▸ main_bound m n n.pos)
    have h1 := xseq_mem (m + (n : ℕ)); have h2 := xseq_mem m
    have h3 : |xseq (m + (n : ℕ)) - xseq m| ≤ 1 := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]) (h xseq xseq_mem)
  linarith
