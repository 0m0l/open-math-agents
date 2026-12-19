import OMAReductions.R_mo_467751_R1

/-!
# Prescribing the multiplicity in A051521
Credit: @damred.

Write τ for the number of positive divisors and ω for the number of
distinct prime factors. An occurrence at c is a fixed point t = τ(c t).
We make exactly k of them by encoding k choices in the exponents of c.

* Use a prime p and k other, distinct switch primes i. For a large B, all
  lie in (2^B, 2^(2B)]. Put P = primorial B, Q = P/2 and H = 10 B + 1.
  For each prime s choose M_s = P x_s + 1; put A_s = s 2^H Q M_s.
  Let N_p = A_p + 1 and N_i = A_i - 1. We need the M's and N's
  squarefree, pairwise coprime and rough, with ω(M_i)-ω(N_i) constant.
  We also exclude cross-divisibilities at the other large primes for a
  short interval of offsets from A_s.
* The elementary sieve below constructs the rows greedily. A divisor d
  of either affine form occurs in at most X/d+1 of X trials. Exclude
  large squares by summing this bound, and large ω by counting small
  divisors: summing τ over all trials costs only O(X log X), whereas
  τ ≥ 2^ω. This leaves enough room to exclude factors of the earlier
  rows and the unwanted offsets. Finally use pigeonholing for constant
  ω(M_i)-ω(N_i).
* Write W_i = Q M_i N_p ∏_{l ≠ i} N_l, with l running over the switches.
  Then R = H + ω(W_i) is independent of i and R < 2H. Use exponents
  p-1-R at 2, A_p-1 at p and A_i-2 at switch i to define c.
* At a fixed point all valuations r_q of t are at most B³ by a divisor
  bound. In the product τ(c t), r_p cannot vanish, since then the
  factor A_p + r_p would supply p. Therefore this factor is prime to p;
  only p-R+r₂ can now supply p. Hence r₂ = R and r_p = 1.
  Similarly a switch i has r_i = 0 or 1. Each active switch supplies
  2^H, so at most one is active.
* With i active the odd residual u satisfies 2^R u = 2^H W_i τ(u).
  Thus W_i divides u; writing u = W_i w, submultiplicativity forces
  τ(w) ≥ w, so w = 1 by oddness. With none active the same bound is
  strict in the wrong direction. Conversely each i gives the fixed
  point p i 2^R W_i, and its active switch identifies it uniquely.
-/

open Finset
open scoped Classical
namespace Frequency

-- Count bad seeds in [0,X). Only upper bounds are needed; in
-- particular all subsequent union bounds are elementary.
noncomputable def cnt (X : ℕ) (f : ℕ → Prop) : ℕ :=
  ((range X).filter f).card

lemma cnt_def (X : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    cnt X f = ((range X).filter f).card := by
  unfold cnt
  congr 2

lemma cnt_le {X : ℕ} {f g : ℕ → Prop} (h : ∀ t < X, f t → g t) :
    cnt X f ≤ cnt X g := by
  apply card_le_card
  intro t ht
  obtain ⟨ht, hf⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht, h t (mem_range.mp ht) hf⟩

lemma cnt_or {X : ℕ} {f g : ℕ → Prop} :
    cnt X (fun t => f t ∨ g t) ≤ cnt X f + cnt X g := by
  rw [cnt_def, filter_or]
  unfold cnt
  exact card_union_le _ _

lemma cnt_ex {X : ℕ} {W : Finset ℕ} {g : ℕ → ℕ → Prop} :
    cnt X (fun t => ∃ j ∈ W, g j t) ≤ ∑ j ∈ W, cnt X (g j) := by
  rw [cnt_def]
  unfold cnt
  apply le_trans _ (card_biUnion_le (s := W) (t := fun j => (range X).filter (g j)))
  apply card_le_card
  intro t ht
  obtain ⟨ht, j, hj, hjt⟩ := mem_filter.mp ht
  exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨ht, hjt⟩⟩

lemma outside {X : ℕ} {f : ℕ → Prop} (h : cnt X f < X) : ∃ t < X, ¬ f t := by
  by_contra! h'
  have he : (range X).filter f = range X := filter_true_of_mem fun t ht => h' t (mem_range.mp ht)
  simp [cnt, he] at h

lemma linear_bound (X d a b : ℕ) (_hd : 0 < d)
    (hc : ∀ t, d ∣ a * t + b → d.Coprime a) :
    cnt X (fun t => d ∣ a * t + b) ≤ X / d + 1 := by
  let S := (range X).filter (fun t => d ∣ a * t + b)
  rw [cnt_def]
  change S.card ≤ _
  rw [← card_range (X / d + 1)]
  apply card_le_card_of_injOn (fun t => t / d)
  · intro t ht
    have h := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
  · intro t ht u hu he
    have ht' := (mem_filter.mp ht).2
    have hu' := (mem_filter.mp hu).2
    have h : a * t + b ≡ a * u + b [MOD d] :=
      (Nat.modEq_zero_iff_dvd.mpr ht').trans (Nat.modEq_zero_iff_dvd.mpr hu').symm
    have hm : t % d = u % d :=
      (h.add_right_cancel' b).cancel_left_of_coprime (hc t ht')
    change t / d = u / d at he
    exact (Nat.mod_add_div t d).symm.trans (by rw [hm, he, Nat.mod_add_div])

lemma sum_div_dyadic (M X : ℕ) :
    ∑ i ∈ range (2 ^ M), X / (i + 1) ≤ (M + 1) * X := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have h : ∑ i ∈ range (2 ^ M), X / (2 ^ M + i + 1) ≤ X := calc
      _ ≤ ∑ _i ∈ range (2 ^ M), X / (2 ^ M) := by
          exact sum_le_sum fun i _ => Nat.div_le_div_left (by omega) (by positivity)
      _ = 2 ^ M * (X / (2 ^ M)) := by simp
      _ ≤ X := Nat.mul_div_le _ _
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih h

-- A telescoping bound, with floors, on the square-divisibility errors.
lemma sum_sq_bound (X B U : ℕ) (hb : 0 < B) :
    ∑ j ∈ range U, X / ((B+j+1) * (B+j+1)) ≤ X / B := by
  suffices (∑ j ∈ range U, X / ((B+j+1) * (B+j+1))) + X / (B + U) ≤ X / B by exact (Nat.le_add_right _ _).trans this
  induction U with
  | zero => simp
  | succ U ih =>
    rw [sum_range_succ, ← Nat.add_assoc, add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    let r := B + U
    change X / ((r + 1) * (r + 1)) + X / (r + 1) ≤ X / r
    rw [Nat.le_div_iff_mul_le (by unfold r; omega)]
    have h : X / ((r + 1) * (r + 1)) * r ≤ X / (r+1) := by
      rw [← Nat.div_div_eq_div_mul]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ r)) (Nat.div_mul_le_self _ _)
    rw [add_mul]
    exact (Nat.add_le_add_right h _).trans (by
      simpa only [mul_add, mul_one, add_comm] using Nat.div_mul_le_self X (r+1))

def EvenSpread (X : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → cnt X (fun t => d ∣ f t) ≤ X / d + 1

def Rough (B n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → B < q

lemma cnt_square {X B U : ℕ} {f : ℕ → ℕ}
    (hb : 0 < B) (hf : EvenSpread X f)
    (hr : ∀ t < X, Rough B (f t)) (hsize : ∀ t < X, 0 < f t ∧ f t ≤ U*U) :
    cnt X (fun t => ¬ Squarefree (f t)) ≤ X / B + U := by
  have hc : cnt X (fun t => ¬ Squarefree (f t)) ≤
      cnt X (fun t => ∃ j ∈ range U, (B+j+1) * (B+j+1) ∣ f t) := by
    apply cnt_le
    intro t ht hu
    rw [Nat.squarefree_iff_prime_squarefree] at hu
    push Not at hu
    obtain ⟨q,hq,hd⟩ := hu
    have hbq := hr t ht q hq ((dvd_mul_right q q).trans hd)
    have hsq := (Nat.le_of_dvd (hsize t ht).1 hd).trans (hsize t ht).2
    have hqU : q ≤ U := by nlinarith
    refine ⟨q-B-1, mem_range.mpr (by omega), ?_⟩
    rwa [show B+(q-B-1)+1 = q by omega]
  apply le_trans (hc.trans cnt_ex)
  have he := sum_le_sum (s := range U)
    (f := fun j => cnt X (fun t => (B+j+1) * (B+j+1) ∣ f t))
    (g := fun j => X / ((B+j+1) * (B+j+1)) + 1)
    (fun j _ => hf _ (by positivity))
  apply le_trans he
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  exact Nat.add_le_add_right (sum_sq_bound _ _ _ hb) _

noncomputable def sd (X n : ℕ) := ((range X).filter (fun i => i+1 ∣ n)).card

lemma sd_lb {X n : ℕ} (hn : 0 < n) (hu : n ≤ X*X) :
    2 ^ n.primeFactors.card ≤ 2 * sd X n := by
  let S := (range X).filter (fun i => i+1 ∣ n)
  have hdiv : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← prod_const]
    apply prod_le_prod' (fun q hq => ?_)
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have := hp.factorization_pos_of_dvd hn.ne' hd
    omega
  suffices n.divisors ⊆ S.image (· + 1) ∪ S.image (fun i => n / (i + 1)) from
    hdiv.trans ((card_le_card this).trans ((card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add card_image_le card_image_le)))
  intro d hd
  obtain ⟨⟨b,he⟩, _⟩ := Nat.mem_divisors.mp hd
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at he; omega)
  have hbpos : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at he; omega)
  have hx : n.sqrt ≤ X := by nlinarith [Nat.sqrt_le n]
  rcases Nat.le_sqrt_of_eq_mul he with h|h
  · apply mem_union_left
    refine mem_image.mpr ⟨d-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [Nat.sub_add_cancel hdpos]
    exact ⟨b, he⟩
  · apply mem_union_right
    refine mem_image.mpr ⟨b-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [Nat.sub_add_cancel hbpos]
      exact ⟨d, by rw [he, mul_comm]⟩
    · rw [Nat.sub_add_cancel hbpos, he, Nat.mul_div_cancel _ hbpos]

lemma cnt_many {X M L : ℕ} {f : ℕ → ℕ} (hx : X = 2 ^ M)
    (hf : EvenSpread X f) (hsize : ∀ t < X, 0 < f t ∧ f t ≤ X*X) :
    cnt X (fun t => L < (f t).primeFactors.card) * 2 ^ L ≤ (M+2) * X := by
  let S := (range X).filter (fun t => L < (f t).primeFactors.card)
  have h1 : cnt X (fun t => L < (f t).primeFactors.card) * 2 ^ L ≤
      ∑ t ∈ range X, sd X (f t) := calc
    _ = ∑ _t ∈ S, 2 ^ L := by simp [S, cnt_def]
    _ ≤ ∑ t ∈ S, sd X (f t) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨htx, hl⟩ := mem_filter.mp ht
      have hs := hsize t (mem_range.mp htx)
      have := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hl) (sd_lb hs.1 hs.2)
      rw [pow_succ] at this
      omega
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h2 : (∑ t ∈ range X, sd X (f t)) =
      ∑ i ∈ range X, cnt X (fun t => i+1 ∣ f t) := by
    simp only [sd, cnt_def, card_filter]
    rw [sum_comm]
  apply le_trans (h1.trans_eq h2)
  apply le_trans (sum_le_sum (s := range X) (fun i _ => hf (i+1) (by omega)))
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  nth_rw 1 [hx]
  rw [show M + 2 = M + 1 + 1 by rfl, Nat.succ_mul]
  exact Nat.add_le_add_right (sum_div_dyadic M X) _

lemma cnt_forbidden {X B : ℕ} {W : Finset ℕ} {f : ℕ → ℕ}
    (hb : 0 < B) (hf : EvenSpread X f) (hw : ∀ q ∈ W, B < q) :
    cnt X (fun t => ∃ q ∈ W, q ∣ f t) ≤ W.card * (X / B + 1) := by
  apply le_trans cnt_ex
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro q hq
  have h := hw _ hq
  exact (hf q (hb.trans h)).trans (Nat.add_le_add_right (Nat.div_le_div_left h.le hb) _)

lemma cnt_offsets {X A Z a b : ℕ} {W : Finset ℕ}
    (ha : 0 < A) (hw : ∀ q ∈ W, A < q ∧ q.Coprime a) :
    cnt X (fun t => ∃ q ∈ W, ∃ z ∈ range Z, q ∣ a*t+b+z) ≤
      W.card * Z * (X / A + 1) := by
  apply le_trans cnt_ex
  rw [mul_assoc, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro q hq
  apply le_trans cnt_ex
  rw [← card_range Z, ← smul_eq_mul, ← sum_const, card_range]
  apply sum_le_sum
  intro z _
  have h := hw _ hq
  simp only [add_assoc]
  exact (linear_bound X q a (b+z) (ha.trans h.1) (fun _ _ => h.2)).trans
    (Nat.add_le_add_right (Nat.div_le_div_left h.1.le ha) _)

lemma many_small {X M L : ℕ} {f : ℕ → ℕ} (hx : X = 2 ^ M)
    (hl : 10*(M+2) ≤ 2^L)
    (hf : EvenSpread X f) (hsize : ∀ t < X, 0 < f t ∧ f t ≤ X*X) :
    10 * cnt X (fun t => L < (f t).primeFactors.card) ≤ X := by
  rw [← Nat.mul_le_mul_right_iff (show 0 < M+2 by omega)]
  rw [mul_comm X (M+2)]
  apply le_trans _ (cnt_many (L := L) hx hf hsize)
  rw [mul_right_comm, mul_comm (10 * (M+2))]
  exact Nat.mul_le_mul_left _ hl

lemma size_small {X A W : ℕ} (ha : 0 < A) (hx : A ≤ X) (hw : 20 * W ≤ A) :
    10 * (W * (X / A + 1)) ≤ X := by
  have h1 : 1 ≤ X / A := (Nat.le_div_iff_mul_le ha).mpr (by simpa using hx)
  calc
    _ ≤ 20 * W * (X / A) := by nlinarith [Nat.mul_le_mul_left W h1]
    _ ≤ A * (X / A) := Nat.mul_le_mul_right _ hw
    _ ≤ X := Nat.mul_div_le _ _

lemma square_small {X B U : ℕ} (hb : 20 ≤ B) (hu : 20*U ≤ X) :
    10 * (X / B + U) ≤ X := by
  have h := le_trans (Nat.mul_le_mul_right (X / B) hb) (Nat.mul_div_le X B)
  omega

lemma seed_exists {X M L B U A Z a b : ℕ} {W V : Finset ℕ}
    {f g : ℕ → ℕ} (hx : X = 2 ^ M) (hu : 20*U ≤ X) (hb : 20 ≤ B)
    (hbx : B ≤ X) (hax : A ≤ X) (ha : 0 < A) (hl : 10*(M+2) ≤ 2^L)
    (hw : ∀ q ∈ W, B < q) (hw' : 20*W.card ≤ B)
    (hv : ∀ q ∈ V, A < q ∧ q.Coprime a) (hv' : 20*(V.card * Z) ≤ A)
    (hf : EvenSpread X f) (hg : EvenSpread X g)
    (hfr : ∀ t < X, Rough B (f t)) (hgr : ∀ t < X, Rough B (g t))
    (hfs : ∀ t < X, 0 < f t ∧ f t ≤ U*U) (hgs : ∀ t < X, 0 < g t ∧ g t ≤ U*U) :
    ∃ t < X, Squarefree (f t) ∧ Squarefree (g t) ∧
      (f t).primeFactors.card ≤ L ∧ (g t).primeFactors.card ≤ L ∧
      (∀ q ∈ W, ¬ q ∣ f t ∧ ¬ q ∣ g t) ∧
      (∀ q ∈ V, ∀ z ∈ range Z, ¬ q ∣ a*t+b+z) := by
  let P := fun t => (¬Squarefree (f t)) ∨ (¬Squarefree (g t)) ∨
      L < (f t).primeFactors.card ∨ L < (g t).primeFactors.card ∨
      (∃ q ∈ W, q ∣ f t) ∨ (∃ q ∈ W, q ∣ g t) ∨ (∃ q ∈ V, ∃ z ∈ range Z, q ∣ a*t+b+z)
  have hc : cnt X P < X := by
    have hu' : U*U ≤ X*X := Nat.mul_self_le_mul_self (by omega)
    have h1 := (Nat.mul_le_mul_left 10 (cnt_square (by omega : 0 < B) hf hfr hfs)).trans
      (square_small hb hu)
    have h2 := (Nat.mul_le_mul_left 10 (cnt_square (by omega : 0 < B) hg hgr hgs)).trans
      (square_small hb hu)
    have h3 := many_small hx hl hf fun t ht => ⟨(hfs t ht).1, (hfs t ht).2.trans hu'⟩
    have h4 := many_small hx hl hg fun t ht => ⟨(hgs t ht).1, (hgs t ht).2.trans hu'⟩
    have h5 := (Nat.mul_le_mul_left 10 (cnt_forbidden (by omega : 0 < B) hf hw)).trans
      (size_small (by omega) hbx hw')
    have h6 := (Nat.mul_le_mul_left 10 (cnt_forbidden (by omega : 0 < B) hg hw)).trans
      (size_small (by omega) hbx hw')
    have h7 := (Nat.mul_le_mul_left 10 (cnt_offsets (X := X) (b := b) (Z := Z) ha hv)).trans
      (size_small ha hax hv')
    have combine : ∀ {f g : ℕ → Prop} {m n : ℕ}, 10 * cnt X f ≤ m → 10 * cnt X g ≤ n →
        10 * cnt X (fun t => f t ∨ g t) ≤ m+n := by
      intro f g m n h k
      apply le_trans (Nat.mul_le_mul_left 10 cnt_or)
      rw [mul_add]
      exact Nat.add_le_add h k
    have hc' : 10 * cnt X P ≤ X + (X + (X + (X + (X + (X + X))))) :=
      combine h1 (combine h2 (combine h3 (combine h4 (combine h5 (combine h6 h7)))))
    omega
  obtain ⟨t, ht, hok⟩ := outside hc
  unfold P at hok
  push Not at hok
  exact ⟨t, ht, hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1,
    fun q hq => ⟨hok.2.2.2.2.1 q hq, hok.2.2.2.2.2.1 q hq⟩, hok.2.2.2.2.2.2⟩

-- An affine seed and two possible outputs. The exceptional (guard)
-- prime p uses the plus sign; all other primes use the minus sign.
def m (B t : ℕ) := primorial B * t + 1
def K (B s : ℕ) := s * 2^(10*B) * primorial B
def row (B s t : ℕ) := K B s * m B t
def other (B p s t : ℕ) := row B s t - 1 + if s=p then 2 else 0
def slope (B s : ℕ) := K B s * primorial B
def mask (B s t : ℕ) := row B s t - 1

lemma kpos (B : ℕ) {s : ℕ} (hs : 0 < s) : 0 < K B s :=
  Nat.mul_pos (Nat.mul_pos hs (by positivity)) (primorial_pos _)

lemma row_pos (B t : ℕ) {s : ℕ} (hs : 0 < s) : 0 < row B s t :=
  Nat.mul_pos (kpos B hs) (Nat.succ_pos _)

lemma row_le {B s t : ℕ} (hb : 1 ≤ B) (hs : s ≤ 2^(2*B)) (ht : t < 2^(40*B)) :
    row B s t + 1 ≤ 2^(58*B) := by
  have hp : primorial B ≤ 2^(2*B) := by
    rw [pow_mul]
    exact primorial_le_four_pow B
  have hm : m B t ≤ 2^(42*B) := calc
    _ ≤ primorial B * (t + 1) := by unfold m; rw [mul_add]; have := primorial_pos B; omega
    _ ≤ 2^(2*B) * 2^(40*B) := Nat.mul_le_mul hp ht
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hr : row B s t ≤ 2^(56*B) := calc
    _ ≤ 2^(2*B) * 2^(10*B) * 2^(2*B) * 2^(42*B) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hs) hp) hm
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  exact Nat.lt_of_le_of_lt hr (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

lemma row_affine (B t : ℕ) {s : ℕ} (hs : 0 < s) :
    mask B s t = slope B s * t + (K B s - 1) := by
  unfold mask row slope m
  rw [mul_add, mul_one, ← mul_assoc, Nat.add_sub_assoc (kpos B hs)]

lemma other_coprime (B p t : ℕ) {s : ℕ} (hs : 0 < s) :
    (other B p s t).Coprime (row B s t) := by
  unfold other
  have := row_pos B t hs
  split
  · rw [show row B s t - 1 + 2 = row B s t + 1 by omega]
    simp
  · rw [add_zero]
    conv => rhs; rw [show row B s t = row B s t - 1 + 1 by omega]
    simp

lemma other_spread (B p X : ℕ) {s : ℕ} (hs : 0 < s) :
    EvenSpread X (other B p s) := by
  intro d hd
  have he (t : ℕ) : other B p s t = slope B s * t + (K B s - 1 + if s=p then 2 else 0) := by
    unfold other
    rw [← add_assoc, ← row_affine B t hs]
    rfl
  simp only [he]
  apply linear_bound _ _ _ _ hd
  intro t ht
  rw [← he] at ht
  have hc := (other_coprime B p t hs).of_dvd_left ht
  have hk := hc.of_dvd_right (show K B s ∣ row B s t from dvd_mul_right _ _)
  exact hk.mul_right (hk.of_dvd_right (show primorial B ∣ K B s from dvd_mul_left _ _))

lemma m_coprime (B t : ℕ) : (m B t).Coprime (primorial B) := by simp [m]

lemma m_spread (B X : ℕ) : EvenSpread X (m B) := by
  intro d hd
  exact linear_bound X d _ _ hd fun t ht => (m_coprime B t).of_dvd_left ht

lemma rough_of_coprime {B n : ℕ} (hc : n.Coprime (primorial B)) : Rough B n := by
  intro q hq hd
  by_contra! h
  exact (hq.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)) (hq.dvd_primorial_iff.mpr h)

lemma coprime_slope {B s q : ℕ} (hs : s.Prime) (hq : q.Prime) (hb : 2 ≤ B)
    (hl : B < q) (hne : q ≠ s) : q.Coprime (slope B s) := by
  have hc : q.Coprime (primorial B) := hq.coprime_iff_not_dvd.mpr fun h =>
    (not_lt_of_ge (hq.dvd_primorial_iff.mp h)) hl
  have hc' : q.Coprime 2 := hc.of_dvd_right (Nat.prime_two.dvd_primorial_iff.mpr hb)
  have hc'' : q.Coprime s := (Nat.coprime_primes hq hs).mpr hne
  exact ((hc''.mul_right (hc'.pow_right _)).mul_right hc).mul_right hc

def large (B s : ℕ) : Prop := s.Prime ∧ 2^B < s ∧ s ≤ 2^(2*B)

structure Good (B L p s t : ℕ) (V : Finset ℕ) : Prop where
  lower : 1 < row B s t
  upper : row B s t + 1 ≤ 2^(58*B)
  rm : Rough B (m B t)
  ro : Rough B (other B p s t)
  sm : Squarefree (m B t)
  so : Squarefree (other B p s t)
  wm : (m B t).primeFactors.card ≤ L
  wo : (other B p s t).primeFactors.card ≤ L
  disjoint : ∀ q ∈ V, ¬ q ∣ m B t ∧ ¬ q ∣ other B p s t
  avoid : ∀ q ∈ V, q ≠ s → ∀ z ≤ B^3+2, ¬ q ∣ mask B s t + z

lemma row_lower (B t : ℕ) {s : ℕ} (hs : s.Prime) : 1 < row B s t :=
  hs.one_lt.trans_le (Nat.le_of_dvd (row_pos B t hs.pos)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))

lemma choose_row {B L p s : ℕ} (V W : Finset ℕ) (hb : 20 ≤ B)
    (hl : 10*(40*B+2) ≤ 2^L)
    (hs : large B s) (hv : ∀ q ∈ V, large B q)
    (hv' : 20*(V.card * (B^3+3)) ≤ 2^B)
    (hw : ∀ q ∈ W, B < q) (hw' : 20*W.card ≤ B) (hvw : V ⊆ W) :
    ∃ t, Good B L p s t V ∧ ∀ q ∈ W, ¬ q ∣ m B t ∧ ¬ q ∣ other B p s t := by
  have hs' := hs.1.pos
  have hvq : ∀ q ∈ V.erase s, 2^B < q ∧ q.Coprime (slope B s) := by
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have h := hv q hq
    exact ⟨h.2.1, coprime_slope hs.1 h.1 (by omega) ((Nat.lt_two_pow_self).trans h.2.1) hne⟩
  have hv'' := le_trans
    (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right (B^3+3) (card_erase_le : (V.erase s).card ≤ V.card))) hv'
  have hu : 20 * 2^(30*B) ≤ 2^(40*B) := calc
    _ ≤ 2^5 * 2^(30*B) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hax : 2^B ≤ 2^(40*B) := Nat.pow_le_pow_right (by decide) (by omega)
  have hr (t : ℕ) : Rough B (other B p s t) := rough_of_coprime
    ((other_coprime B p t hs').of_dvd_right
      (dvd_mul_of_dvd_left (show primorial B ∣ K B s from dvd_mul_left _ _) _))
  have hsiz (t : ℕ) (ht : t < 2^(40*B)) :
      row B s t + 1 ≤ 2^(30*B) * 2^(30*B) := by
    rw [← pow_add]
    exact (row_le (by omega : 1 ≤ B) hs.2.2 ht).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm (t : ℕ) (ht : t < 2^(40*B)) :
      0 < m B t ∧ m B t ≤ 2^(30*B) * 2^(30*B) := by
    refine ⟨Nat.succ_pos _, le_trans ?_ (hsiz t ht)⟩
    exact Nat.le_succ_of_le (Nat.le_of_dvd (row_pos B t hs') (dvd_mul_left _ _))
  have ho (t : ℕ) (ht : t < 2^(40*B)) :
      0 < other B p s t ∧ other B p s t ≤ 2^(30*B) * 2^(30*B) := by
    have := hsiz t ht
    have := row_lower B t hs.1
    unfold other
    split <;> omega
  obtain ⟨t,ht,sm,so,wm,wo,hwq,havoid⟩ := seed_exists
    (b := K B s - 1) rfl hu hb ((Nat.lt_two_pow_self).le.trans hax) hax
    (by positivity) hl hw hw' hvq hv'' (m_spread B _) (other_spread B p _ hs')
    (fun t _ => rough_of_coprime (m_coprime B t)) (fun t _ => hr t) hm ho
  refine ⟨t, ⟨row_lower B t hs.1, row_le (by omega) hs.2.2 ht,
    rough_of_coprime (m_coprime B t), hr t, sm, so, wm, wo,
    fun q hq => hwq q (hvw hq), ?_⟩, hwq⟩
  intro q hq hne z hz
  rw [row_affine B t hs']
  exact havoid q (mem_erase.mpr ⟨hne,hq⟩) z (mem_range.mpr (by omega))

def pair (B p s t : ℕ) := m B t * other B p s t

lemma Good.opos {B L p s t : ℕ} {V : Finset ℕ} (ht : Good B L p s t V) :
    0 < other B p s t := by
  have := ht.lower
  unfold other
  omega

lemma Good.pairpos {B L p s t : ℕ} {V : Finset ℕ} (ht : Good B L p s t V) :
    0 < pair B p s t := Nat.mul_pos (Nat.succ_pos _) ht.opos

lemma Good.pair_card {B L p s t : ℕ} {V : Finset ℕ} (ht : Good B L p s t V) :
    (pair B p s t).primeFactors.card ≤ 2*L := by
  rw [pair, Nat.primeFactors_mul (show 0 < m B t from Nat.succ_pos _).ne' ht.opos.ne', two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add ht.wm ht.wo)

lemma Good.pair_rough {B L p s t : ℕ} {V : Finset ℕ} (ht : Good B L p s t V) :
    Rough B (pair B p s t) := by
  intro q hq hd
  exact (hq.dvd_mul.mp hd).elim (ht.rm q hq) (ht.ro q hq)

lemma choose_rows {B L p : ℕ} {V : Finset ℕ} (hb : 20 ≤ B)
    (hl : 10*(40*B+2) ≤ 2^L)
    (hv : ∀ q ∈ V, large B q)
    (hv' : 20*(V.card * (B^3+3)) ≤ 2^B)
    (hw' : 20*(V.card * (2*L+1)) ≤ B)
    (S : Finset ℕ) (hSV : S ⊆ V) :
    ∃ t : ℕ → ℕ, (∀ s ∈ S, Good B L p s (t s) V) ∧
      ∀ s ∈ S, ∀ q ∈ S, s ≠ q → (pair B p s (t s)).Coprime (pair B p q (t q)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert s S hs ih =>
    obtain ⟨hsv, hsub⟩ := insert_subset_iff.mp hSV
    obtain ⟨t, ht, hcop⟩ := ih hsub
    let W := V ∪ S.biUnion fun q => (pair B p q (t q)).primeFactors
    have hw : ∀ q ∈ W, B < q := by
      intro q hq
      rcases mem_union.mp hq with h|h
      · exact Nat.lt_two_pow_self.trans (hv q h).2.1
      obtain ⟨r, hr, hq⟩ := mem_biUnion.mp h
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      exact (ht r hr).pair_rough q hp hd
    have hc : W.card ≤ V.card * (2*L+1) := calc
      _ ≤ V.card + ∑ q ∈ S, (pair B p q (t q)).primeFactors.card :=
        (card_union_le _ _).trans (Nat.add_le_add le_rfl card_biUnion_le)
      _ ≤ V.card + ∑ _q ∈ S, 2*L :=
        Nat.add_le_add le_rfl (sum_le_sum fun q hq => (ht q hq).pair_card)
      _ = V.card + S.card * (2*L) := by simp
      _ ≤ V.card * (2*L+1) := by
        rw [mul_add, mul_one, add_comm V.card]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card hsub)) _
    obtain ⟨u,hu,hwq⟩ := choose_row (p := p) V W hb hl (hv s hsv) hv hv' hw
      ((Nat.mul_le_mul_left _ hc).trans hw') subset_union_left
    have hnew (q : ℕ) (hq : q ∈ S) : (pair B p s u).Coprime (pair B p q (t q)) := by
      apply Nat.coprime_of_dvd
      intro r hr hr' hd
      have hrw : r ∈ W := mem_union_right _ (mem_biUnion.mpr
        ⟨q, hq, Nat.mem_primeFactors.mpr ⟨hr, hd, (ht q hq).pairpos.ne'⟩⟩)
      exact (hr.dvd_mul.mp hr').elim (hwq r hrw).1 (hwq r hrw).2
    let t' := Function.update t s u
    have he (q : ℕ) (hq : q ∈ S) : t' q = t q :=
      Function.update_of_ne (by rintro rfl; exact hs hq) _ _
    have hes : t' s = u := Function.update_self _ _ _
    refine ⟨t', ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · rwa [hes]
      · rw [he q hq]
        exact ht q hq
    · intro q hq r hr hne
      rcases mem_insert.mp hq with rfl|hq <;> rcases mem_insert.mp hr with hr'|hr
      · exact False.elim (hne hr'.symm)
      · rw [hes, he r hr]
        exact hnew _ hr
      · rw [hr', hes, he q hq]
        exact (hnew _ hq).symm
      · rw [he q hq, he r hr]
        exact hcop q hq r hr hne

lemma many_primes (B N : ℕ) :
    ∃ V : Finset ℕ, V.card=N ∧ ∀ s ∈ V, s.Prime ∧ 2^B < s ∧ s ≤ 2^(B+N) := by
  induction N with
  | zero => exact ⟨∅, by simp⟩
  | succ N ih =>
    obtain ⟨V,hcard,hv⟩ := ih
    obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(B+N)) (by positivity)
    have hnp : p ∉ V := fun h => (not_lt_of_ge (hv _ h).2.2) hpl
    refine ⟨insert p V, by rw [card_insert_of_notMem hnp, hcard], ?_⟩
    intro q hq
    rw [← add_assoc, pow_succ, mul_comm]
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨hp, lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hpl, hpu⟩
    · obtain ⟨hq1,hq2,hq3⟩ := hv _ hq
      exact ⟨hq1,hq2, by omega⟩

lemma choose_scale (k : ℕ) :
    ∃ L B : ℕ, 1 ≤ L ∧ 1000 ≤ B ∧ (k+2)*L + 10 ≤ B ∧ B^3+10 < 2^B ∧
      10*(40*B+2) ≤ 2^L ∧ 20*((k*(2*L+1)+1) * (B^3+3)) ≤ 2^B ∧
      20*((k*(2*L+1)+1) * (2*L+1)) ≤ B := by
  have he : ∀ᶠ n : ℕ in Filter.atTop, 100000 * n^5 < 2^n := by
    have hh := (tendsto_pow_const_div_const_pow_of_one_lt 5 (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ)<1/100000 by norm_num))
    filter_upwards [hh] with n hn
    have hn' := (div_lt_iff₀ (show (0:ℝ)<2^n by positivity)).mp hn
    have ht : 100000 * (n:ℝ)^5 < 2^n := by linarith
    exact_mod_cast ht
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 he
  let L := N+k+100
  have hl : 100 ≤ L := by unfold L; omega
  have hk : k+2 ≤ L := by unfold L; omega
  have hl2 : 100*L ≤ L^2 := by nlinarith
  have hl3 : 100*L^2 ≤ L^3 := by nlinarith [Nat.mul_le_mul_right (L^2) hl]
  have hl4 : 100*L^3 ≤ L^4 := by nlinarith [Nat.mul_le_mul_right (L^3) hl]
  have hl5 : 100*L^4 ≤ L^5 := by nlinarith [Nat.mul_le_mul_right (L^4) hl]
  let B := L^5
  have hb : 1000 ≤ B := by unfold B; omega
  have hbl : L ≤ B := by unfold B; omega
  have hnl : N ≤ L := by unfold L; omega
  have hbig := hN B (hnl.trans hbl)
  have hsmall := hN L hnl
  have hw : k*(2*L+1)+1 ≤ 4*L^2 := by nlinarith
  have hwB : k*(2*L+1)+1 ≤ B := by unfold B; omega
  have hb2 : 1000*B ≤ B^2 := by nlinarith
  have hb3 : 1000*B^2 ≤ B^3 := by nlinarith [Nat.mul_le_mul_right (B^2) hb]
  have hb4 : 1000*B^3 ≤ B^4 := by nlinarith [Nat.mul_le_mul_right (B^3) hb]
  have hb5 : 1000*B^4 ≤ B^5 := by nlinarith [Nat.mul_le_mul_right (B^4) hb]
  refine ⟨L, B, by omega, hb, ?_, by omega, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right L hk
    unfold B
    nlinarith
  · unfold B
    omega
  · apply le_trans (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right _ hwB))
    rw [mul_add, ← pow_succ', show 3 + 1 = 4 by rfl]
    omega
  · apply le_trans (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right _ hw))
    unfold B
    nlinarith

-- All switch rows in I have the same net change in the number of
-- distinct odd prime factors. V also contains the extra guard prime p.
structure Setup (k : ℕ) where
  B : ℕ
  L : ℕ
  p : ℕ
  V : Finset ℕ
  I : Finset ℕ
  t : ℕ → ℕ
  big : 1000 ≤ B
  room : (k + 2)*L + 10 ≤ B
  lp : 1 ≤ L
  huge : B^3+10 < 2^B
  guard : p ∈ V
  primes : ∀ s ∈ V, large B s
  card : I.card = k
  subset : I ⊆ V
  ng : p ∉ I
  rows : ∀ s ∈ V, Good B L p s (t s) V
  cop : ∀ s ∈ V, ∀ q ∈ V, s ≠ q → (pair B p s (t s)).Coprime (pair B p q (t q))
  balance : ∀ i ∈ I, ∀ j ∈ I,
    (m B (t i)).primeFactors.card + (other B p j (t j)).primeFactors.card =
    (m B (t j)).primeFactors.card + (other B p i (t i)).primeFactors.card

lemma setup_exists (k : ℕ) : Nonempty (Setup k) := by
  obtain ⟨L,B,hl,hb,hroom,hbig,h1,h2,h3⟩ := choose_scale k
  obtain ⟨V,hcard,hps⟩ := many_primes B (k*(2*L+1)+1)
  have hc : k*(2*L+1)+1 ≤ B := by
    have := Nat.mul_le_mul_left (k*(2*L+1)+1) (show 1 ≤ 2*L+1 by omega)
    rw [mul_one] at this
    omega
  have hv : ∀ s ∈ V, large B s := by
    intro s hs
    obtain ⟨h,hh,hu⟩ := hps _ hs
    exact ⟨h,hh,hu.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < V.card by omega)
  rw [← hcard] at h2 h3
  obtain ⟨t,ht,ht'⟩ := choose_rows (p := p) (by omega : 20 ≤ B) h1 hv h2 h3 V (Subset.refl _)
  let f (s : ℕ) := (m B (t s)).primeFactors.card + L - (other B p s (t s)).primeFactors.card
  have hf : ∀ s ∈ V.erase p, f s ∈ range (2*L+1) := by
    intro s hs
    have := (ht s (mem_erase.mp hs).2).wm
    unfold f
    apply mem_range.mpr
    omega
  have hf' : (range (2*L+1)).card * k ≤ (V.erase p).card := by
    rw [card_range, card_erase_of_mem hp, hcard, mul_comm (2*L+1)]
    omega
  obtain ⟨d,_,hd⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    (nonempty_range_iff.mpr (by omega)) hf'
  obtain ⟨I,hI,hk⟩ := exists_subset_card_eq hd
  have hsub : I ⊆ V.erase p := hI.trans (filter_subset _ _)
  have hs : I ⊆ V := hsub.trans (erase_subset _ _)
  refine ⟨⟨B,L,p,V,I,t,hb,hroom,hl,hbig,hp,hv,hk,hs,
    fun h => (notMem_erase p V) (hsub h),ht,ht',?_⟩⟩
  intro i hi j hj
  have hi' := (mem_filter.mp (hI hi)).2
  have hj' := (mem_filter.mp (hI hj)).2
  have hi'' := (ht i (hs hi)).wo
  have hj'' := (ht j (hs hj)).wo
  unfold f at hi' hj'
  omega

-- Elementary exponent bookkeeping for the fixed point equation t = τ(c t).
open scoped Pointwise

lemma submult (x y : ℕ) :
    (x*y).divisors.card ≤ x.divisors.card * y.divisors.card := by
  rw [Nat.divisors_mul]
  exact card_mul_le

lemma omega_add {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    (x*y).primeFactors.card = x.primeFactors.card + y.primeFactors.card := by
  rw [Nat.primeFactors_mul hx.ne' hy.ne', card_union_of_disjoint hc.disjoint_primeFactors]

lemma square_tau {x : ℕ} (hx : 0 < x) (hs : Squarefree x) :
    x.divisors.card = 2 ^ x.primeFactors.card := by
  rw [Nat.card_divisors hx.ne', ← prod_const]
  apply prod_congr rfl
  intro q hq
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have := hp.factorization_pos_of_dvd hx.ne' hd
  have := (Nat.squarefree_iff_factorization_le_one hx.ne').mp hs q
  omega

def bases (F : Finset ℕ) (g : ℕ → ℕ) := ∏ q ∈ F, q^(g q)
def counts (F : Finset ℕ) (g : ℕ → ℕ) := ∏ q ∈ F, (g q + 1)

lemma bases_pos {F : Finset ℕ} (hp : ∀ q ∈ F, Nat.Prime q) (g : ℕ → ℕ) :
    0 < bases F g := prod_pos fun _q hq => pow_pos (hp _ hq).pos _

lemma bases_ord {F : Finset ℕ} (hp : ∀ q ∈ F, Nat.Prime q) (g : ℕ → ℕ)
    {q : ℕ} (hq : q ∈ F) : (bases F g).factorization q = g q := by
  unfold bases
  rw [Nat.factorization_prod_apply (fun x hx => pow_ne_zero _ (hp x hx).ne_zero),
    sum_eq_single_of_mem q hq]
  · exact Nat.factorization_pow_self (hp _ hq)
  · intro j hj hne
    rw [(hp j hj).factorization_pow, Finsupp.single_eq_of_ne hne.symm]

lemma bases_tau {F : Finset ℕ} (hp : ∀ q ∈ F, Nat.Prime q) (g : ℕ → ℕ) :
    (bases F g).divisors.card = counts F g := by
  induction F using Finset.induction_on with
  | empty => simp [bases,counts]
  | @insert s S hs ih =>
    have hps : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hp := hp s (mem_insert_self _ _)
    have hc : (s^(g s)).Coprime (bases S g) := by
      apply Nat.Coprime.pow_left
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((Nat.coprime_primes hp (hps _ hq)).mpr (by rintro rfl; contradiction)).pow_right _
    rw [show bases (insert s S) g = s ^ (g s) * bases S g from prod_insert hs,
      hc.card_divisors_mul, ih hps, Nat.divisors_prime_pow hp, card_map, card_range]
    exact (prod_insert (f := fun q => g q + 1) hs).symm

lemma take_bases {t : ℕ} (ht : 0 < t) (F : Finset ℕ) (hp : ∀ q ∈ F, Nat.Prime q) :
    ∃ u, 0 < u ∧ t = bases F t.factorization * u ∧ ∀ q ∈ F, Nat.Coprime q u := by
  have hdiv : bases F t.factorization ∣ t := by
    have he : bases (t.primeFactors ∪ F) t.factorization = t := by
      have h := prod_subset (subset_union_left : t.primeFactors ⊆ t.primeFactors ∪ F)
        (f := fun q => q^t.factorization q)
      unfold bases
      rw [← h, ← Nat.prod_primeFactors_pow_factorization ht.ne']
      intro q hq hne
      have hn : t.factorization q = 0 := by
        by_contra h'
        apply hne
        exact Nat.mem_primeFactors.mpr ⟨hp q ((mem_union.mp hq).resolve_left hne),
          Nat.dvd_of_factorization_pos h', ht.ne'⟩
      rw [hn,pow_zero]
    exact dvd_trans (prod_dvd_prod_of_subset F (t.primeFactors ∪ F) (fun q => q^t.factorization q)
      subset_union_right) (dvd_of_eq he)
  obtain ⟨u,he⟩ := hdiv
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he; omega)
  refine ⟨u,hu,he,?_⟩
  intro q hq
  apply (hp q hq).coprime_iff_not_dvd.mpr
  intro hd
  have hh := congrArg (fun x : ℕ => x.factorization q) he
  rw [Nat.factorization_mul (bases_pos hp _).ne' hu.ne', Finsupp.add_apply, bases_ord hp _ hq] at hh
  have := (hp q hq).factorization_pos_of_dvd hu.ne' hd
  omega

lemma eq_counts {F : Finset ℕ} (hp : ∀ q ∈ F, Nat.Prime q) (g r : ℕ → ℕ)
    {u : ℕ} (hu : ∀ q ∈ F, Nat.Coprime q u) :
    (bases F g * (bases F r * u)).divisors.card =
      counts F (fun q => g q + r q) * u.divisors.card := by
  have hc : (bases F (fun q => g q + r q)).Coprime u :=
    Nat.coprime_prod_left_iff.mpr fun q hq => (hu _ hq).pow_left _
  have he : bases F g * bases F r = bases F (fun q => g q + r q) := by
    simp [bases, pow_add, prod_mul_distrib]
  rw [← mul_assoc, he, hc.card_divisors_mul, bases_tau hp]

lemma unit_of_tau {w : ℕ} (hw : 0 < w) (ho : ¬2 ∣ w) (h : w ≤ w.divisors.card) : w = 1 := by
  by_contra ne
  have hs : w.divisors ⊆ (Icc 1 w).erase 2 := by
    intro q hq
    have hd := (Nat.mem_divisors.mp hq).1
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hw, Nat.le_of_dvd hw hd⟩⟩
  have hh := h.trans (card_le_card hs)
  rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩), Nat.card_Icc] at hh
  omega

lemma odd_end {R A E u : ℕ} (hE : 0 < E) (ho : Nat.Coprime 2 E)
    (hs : Squarefree E) (hu : 0 < u) (hou : Nat.Coprime 2 u)
    (hR : A + E.primeFactors.card ≤ R)
    (he : 2^R * u = 2^A * E * u.divisors.card) :
    A + E.primeFactors.card = R ∧ u = E := by
  have hd : E ∣ 2^R * u := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨w, hw⟩ := (ho.symm.pow_right _).dvd_of_dvd_mul_left hd
  have hw' : 0 < w := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hw; omega)
  have he' : 2^R * w = 2^A * (E*w).divisors.card := by
    rw [hw] at he
    apply Nat.eq_of_mul_eq_mul_left hE
    rw [← mul_assoc, mul_comm E, mul_assoc]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using he
  have hh : 2^R * w ≤ 2^(A+E.primeFactors.card) * w.divisors.card := calc
    _ = _ := he'
    _ ≤ 2^A * (E.divisors.card * w.divisors.card) := Nat.mul_le_mul_left _ (submult E w)
    _ = _ := by rw [square_tau hE hs,pow_add,mul_assoc]
  have h1 := le_trans hh (Nat.mul_le_mul_left _ (Nat.card_divisors_le_self w))
  have h2 := le_trans (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0 < 2) hR)) hh
  have heq : A + E.primeFactors.card = R := by
    by_contra hn
    have := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (lt_of_le_of_ne hR hn)) hw'
    omega
  have hwo : ¬2 ∣ w := fun hd => Nat.prime_two.coprime_iff_not_dvd.mp hou
    (hw.symm ▸ dvd_mul_of_dvd_right hd E)
  have hw1 := unit_of_tau hw' hwo (Nat.le_of_mul_le_mul_left h2 (by positivity))
  exact ⟨heq, by rwa [hw1,mul_one] at hw⟩

lemma pack {S : Finset ℕ} (a : ℕ → ℕ)
    (hp : ∀ s ∈ S, 0 < a s)
    (hs : ∀ s ∈ S, Squarefree (a s))
    (hc : ∀ s ∈ S, ∀ q ∈ S, s ≠ q → (a s).Coprime (a q)) :
    0 < ∏ s ∈ S, a s ∧ Squarefree (∏ s ∈ S, a s) ∧
      (∏ s ∈ S, a s).primeFactors.card = ∑ s ∈ S, (a s).primeFactors.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hne ih =>
    have hinc : S ⊆ insert s S := subset_insert _ _
    have hmem : s ∈ insert s S := mem_insert_self _ _
    obtain ⟨hp',hs',he'⟩ := ih (fun q hq => hp _ (hinc hq)) (fun q hq => hs _ (hinc hq))
      (fun q hq r hr => hc _ (hinc hq) _ (hinc hr))
    have hco : (a s).Coprime (∏ q ∈ S, a q) := Nat.coprime_prod_right_iff.mpr
      fun q hq => hc _ hmem _ (hinc hq) (by rintro rfl; contradiction)
    rw [prod_insert hne, sum_insert hne, omega_add (hp _ hmem) hp' hco, he']
    exact ⟨Nat.mul_pos (hp _ hmem) hp', (Nat.squarefree_mul hco).mpr ⟨hs _ hmem,hs'⟩, rfl⟩

namespace Setup
variable {k : ℕ} (d : Setup k)

def S := insert d.p d.I
def F := insert 2 d.S
def H := 10*d.B+1
def Q := primorial d.B / 2
def N (s : ℕ) := other d.B d.p s (d.t s)
def M (s : ℕ) := m d.B (d.t s)
def A (s : ℕ) := row d.B s (d.t s)
def item (i s : ℕ) := if s = i then d.M s else d.N s
def rest (i : ℕ) := ∏ s ∈ d.S, d.item i s
def W (i : ℕ) := d.Q * d.rest i

lemma Sp : d.p ∈ d.S := mem_insert_self _ _
lemma Si {i : ℕ} (hi : i ∈ d.I) : i ∈ d.S := mem_insert_of_mem hi
lemma SV : d.S ⊆ d.V := insert_subset_iff.mpr ⟨d.guard, d.subset⟩
lemma S_large {s : ℕ} (hs : s ∈ d.S) : large d.B s := d.primes s (d.SV hs)
lemma S_lower {s : ℕ} (hs : s ∈ d.S) : d.B^3+10 < s :=
  d.huge.trans (d.S_large hs).2.1
lemma S_gt {s : ℕ} (hs : s ∈ d.S) : d.B < s := Nat.lt_two_pow_self.trans (d.S_large hs).2.1
lemma S_two {s : ℕ} (hs : s ∈ d.S) : 2 < s := lt_trans (by have := d.big; omega) (d.S_gt hs)
lemma two_not : 2 ∉ d.S := fun h => (Nat.lt_irrefl _) (d.S_two h)
lemma Fprime (q : ℕ) (hq : q ∈ d.F) : Nat.Prime q := by
  rcases mem_insert.mp hq with rfl|hq
  · exact Nat.prime_two
  · exact (d.S_large hq).1

lemma imp {s : ℕ} (hs : s ∈ d.I) : s ≠ d.p := by
  rintro rfl
  exact d.ng hs

lemma Aeq (s : ℕ) : d.A s = s * 2^d.H * (d.Q * d.M s) := by
  have he : 2 * d.Q = primorial d.B := Nat.mul_div_cancel'
    (Nat.prime_two.dvd_primorial_iff.mpr (by have := d.big; omega))
  unfold H A row K M
  rw [pow_succ]
  calc
    _ = s * 2^(10*d.B) * (2*d.Q) * m d.B (d.t s) := by rw [he]
    _ = _ := by ring

lemma Np : d.N d.p = d.A d.p + 1 := by
  have := (d.rows d.p d.guard).lower
  unfold N other A
  rw [if_pos rfl]
  omega

lemma Ni {i : ℕ} (hi : i ∈ d.I) : d.N i = d.A i - 1 := by
  unfold N other A
  rw [if_neg (d.imp hi), add_zero]

lemma Qprop : 0 < d.Q ∧ Squarefree d.Q ∧ Nat.Coprime 2 d.Q ∧
    d.Q.primeFactors.card ≤ 2*d.B ∧ d.Q ∣ primorial d.B := by
  have he : 2 * d.Q = primorial d.B := Nat.mul_div_cancel'
    (Nat.prime_two.dvd_primorial_iff.mpr (by have := d.big; omega))
  have hs : Squarefree (2*d.Q) := he.symm ▸ squarefree_primorial d.B
  have hc := Nat.coprime_of_squarefree_mul hs
  have hs' := ((Nat.squarefree_mul hc).mp hs).2
  have hp := primorial_pos d.B
  have hq : 0 < d.Q := by omega
  have hd : d.Q ∣ primorial d.B := he ▸ dvd_mul_left _ _
  have hb : 2^d.Q.primeFactors.card ≤ 2^(2*d.B) := calc
    _ = _ := (square_tau hq hs').symm
    _ ≤ d.Q := Nat.card_divisors_le_self _
    _ ≤ _ := (Nat.le_of_dvd hp hd).trans (by rw [pow_mul]; exact primorial_le_four_pow _)
  exact ⟨hq, hs', hc, le_of_not_gt (fun h => (not_lt_of_ge hb)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h)), hd⟩

lemma item_prop (i : ℕ) {s : ℕ} (hs : s ∈ d.S) :
    0 < d.item i s ∧ Squarefree (d.item i s) ∧ (d.item i s).primeFactors.card ≤ d.L ∧
    d.item i s ∣ pair d.B d.p s (d.t s) := by
  have ht := d.rows s (d.SV hs)
  unfold item
  split
  · exact ⟨Nat.succ_pos _,ht.sm,ht.wm,dvd_mul_right _ _⟩
  · exact ⟨ht.opos,ht.so,ht.wo,dvd_mul_left _ _⟩

lemma item_cop (i : ℕ) {s : ℕ} (hs : s ∈ d.S) :
    (primorial d.B).Coprime (d.item i s) ∧
    ∀ q ∈ d.S, Nat.Coprime q (d.item i s) := by
  have ht := d.rows s (d.SV hs)
  have hc : (primorial d.B).Coprime (pair d.B d.p s (d.t s)) := by
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    exact (not_lt_of_ge (hq.dvd_primorial_iff.mp h1)) (ht.pair_rough q hq h2)
  have hd := (d.item_prop i hs).2.2.2
  refine ⟨hc.of_dvd_right hd,?_⟩
  intro q hq
  have hp := (d.S_large hq).1
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have := ht.disjoint q (d.SV hq)
  exact (hp.dvd_mul.mp (dvd_trans h hd)).elim this.1 this.2

lemma rest_prop (i : ℕ) :
    0 < d.rest i ∧ Squarefree (d.rest i) ∧
    (d.rest i).primeFactors.card = ∑ s ∈ d.S, (d.item i s).primeFactors.card := by
  apply pack _ (fun s hs => (d.item_prop i hs).1) (fun s hs => (d.item_prop i hs).2.1)
  intro s hs q hq hn
  exact ((d.cop s (d.SV hs) q (d.SV hq) hn).of_dvd_left
    (d.item_prop i hs).2.2.2).of_dvd_right (d.item_prop i hq).2.2.2

lemma rest_prim (i : ℕ) : (primorial d.B).Coprime (d.rest i) :=
  Nat.coprime_prod_right_iff.mpr fun _ hs => (d.item_cop i hs).1

lemma rest_cop (i : ℕ) (q : ℕ) (hq : q ∈ d.F) : Nat.Coprime q (d.rest i) := by
  rcases mem_insert.mp hq with rfl|hq
  · exact (d.rest_prim i).of_dvd_left
      (Nat.prime_two.dvd_primorial_iff.mpr (by have := d.big; omega))
  · exact Nat.coprime_prod_right_iff.mpr fun _ hs => (d.item_cop i hs).2 q hq

lemma rest_bound (i : ℕ) : (d.rest i).primeFactors.card ≤ d.B := calc
  _ = _ := (d.rest_prop i).2.2
  _ ≤ ∑ _s ∈ d.S, d.L := sum_le_sum fun _ hs => (d.item_prop i hs).2.2.1
  _ = (k+1)*d.L := by rw [sum_const, S, card_insert_of_notMem d.ng,d.card,smul_eq_mul]
  _ ≤ _ := by have := d.room; rw [add_mul] at *; omega

lemma Wprop (i : ℕ) : 0 < d.W i ∧ Squarefree (d.W i) ∧
    (d.W i).primeFactors.card = d.Q.primeFactors.card + (d.rest i).primeFactors.card := by
  have hc := (d.rest_prim i).of_dvd_left d.Qprop.2.2.2.2
  exact ⟨Nat.mul_pos d.Qprop.1 (d.rest_prop i).1, (Nat.squarefree_mul hc).mpr
    ⟨d.Qprop.2.1, (d.rest_prop i).2.1⟩, omega_add d.Qprop.1 (d.rest_prop i).1 hc⟩

lemma Wcop (i : ℕ) (q : ℕ) (hq : q ∈ d.F) : Nat.Coprime q (d.W i) := by
  apply Nat.Coprime.mul_right _ (d.rest_cop i q hq)
  rcases mem_insert.mp hq with rfl|hq
  · exact d.Qprop.2.2.1
  · have hp := (d.S_large hq).1
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_lt_of_ge (hp.dvd_primorial_iff.mp (hd.trans d.Qprop.2.2.2.2))) (d.S_gt hq)

lemma Wsize {i j : ℕ} (hi : i ∈ d.I) (hj : j ∈ d.I) :
    (d.W i).primeFactors.card = (d.W j).primeFactors.card := by
  have he (r : ℕ) (hr : r ∈ d.I) :
      (d.rest r).primeFactors.card + (d.N r).primeFactors.card =
        (d.M r).primeFactors.card + ∑ s ∈ d.S, (d.N s).primeFactors.card := by
    rw [(d.rest_prop r).2.2, ← sum_erase_add _ _ (d.Si hr),
      ← sum_erase_add d.S (fun s => (d.N s).primeFactors.card) (d.Si hr)]
    have he' : (∑ s ∈ d.S.erase r, (d.item r s).primeFactors.card) =
        ∑ s ∈ d.S.erase r, (d.N s).primeFactors.card := by
      exact sum_congr rfl fun s hs => by rw [item,if_neg (mem_erase.mp hs).1]
    rw [he',item, if_pos rfl]
    omega
  have hb : (d.M i).primeFactors.card + (d.N j).primeFactors.card =
      (d.M j).primeFactors.card + (d.N i).primeFactors.card := d.balance i hi j hj
  rw [(d.Wprop i).2.2, (d.Wprop j).2.2]
  have := he i hi
  have := he j hj
  omega

-- The 2-adic exponent is tuned to accept exactly one active switch.
-- Any j in I gives the same tuning.
def R (j : ℕ) := d.H + (d.W j).primeFactors.card
def e (j s : ℕ) :=
  if s=2 then d.p-1-d.R j else if s=d.p then d.A s - 1 else d.A s - 2
def c (j : ℕ) := bases d.F (d.e j)
def output (j : ℕ) (r : ℕ → ℕ) (s : ℕ) := d.e j s + r s + 1

lemma Rlo (j : ℕ) : d.B < d.R j := by unfold R H; omega
lemma Rhi (j : ℕ) : d.R j < 2*d.H := by
  have := d.Qprop.2.2.2.1
  have := d.rest_bound j
  unfold R H
  rw [(d.Wprop j).2.2]
  omega

lemma Rlt (j : ℕ) : d.R j < d.B^3 := by
  have hh := d.Rhi j
  unfold H at hh
  have h := d.big
  have h' : 1000*d.B ≤ d.B^2 := by nlinarith
  have h'' : 1000*d.B^2 ≤ d.B^3 := by nlinarith [Nat.mul_le_mul_right (d.B^2) h]
  omega

lemma pgt (j : ℕ) : d.R j + 1 < d.p := by
  have := d.Rlt j
  have := d.S_lower d.Sp
  omega

lemma cp (j : ℕ) : 0 < d.c j := bases_pos d.Fprime _
lemma pprime : d.p.Prime := (d.S_large d.Sp).1

lemma output_two (j : ℕ) (r : ℕ → ℕ) : d.output j r 2 = d.p-d.R j+r 2 := by
  have := d.pgt j
  unfold output e
  rw [if_pos rfl]
  omega

lemma output_guard (j : ℕ) (r : ℕ → ℕ) : d.output j r d.p = d.A d.p + r d.p := by
  have h : 1 < d.A d.p := (d.rows d.p d.guard).lower
  unfold output e
  rw [if_neg (d.S_two d.Sp).ne',if_pos rfl]
  omega

lemma output_switch (j : ℕ) (r : ℕ → ℕ) {s : ℕ} (hs : s ∈ d.I) :
    d.output j r s = d.A s - 1 + r s := by
  have h : 1 < d.A s := (d.rows s (d.subset hs)).lower
  unfold output e
  rw [if_neg (d.S_two (d.Si hs)).ne', if_neg (d.imp hs)]
  omega

lemma tau_bound (j : ℕ) : (d.c j).divisors.card ≤ 2^(58*d.B*(k+2)) := by
  have hcard : d.F.card = k+2 := by
    rw [F, card_insert_of_notMem d.two_not,S,card_insert_of_notMem d.ng,d.card]
  rw [c, bases_tau d.Fprime, counts, pow_mul _ _ (k+2), ← hcard, ← prod_const]
  apply prod_le_prod'
  intro s hs
  rcases mem_insert.mp hs with rfl|hs
  · have hp := d.pgt j
    have hh := (d.S_large d.Sp).2.2.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*d.B ≤ 58*d.B))
    unfold e
    rw [if_pos rfl]
    omega
  · have hu : d.A s + 1 ≤ 2^(58*d.B) := (d.rows s (d.SV hs)).upper
    unfold e
    rw [if_neg (d.S_two hs).ne']
    split <;> omega

lemma fixed_bound {j t : ℕ} (_ht : 0 < t) (he : t = (d.c j * t).divisors.card) :
    t ≤ 2^(d.B^3) := by
  let z := 58*d.B*(k+2)+1
  have hh : t ≤ 2^z * t.sqrt := calc
    _ = _ := he
    _ ≤ _ := submult _ _
    _ ≤ 2^(58*d.B*(k+2)) * (2*t.sqrt) :=
      Nat.mul_le_mul (d.tau_bound j) (OMA.R_mo_467751_R1.card_divisors_le_twice_sqrt t)
    _ = _ := by unfold z; rw [pow_succ, ← mul_assoc _ 2 t.sqrt]
  have hs : t.sqrt ≤ 2^z := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.sqrt_le t).trans hh))
      (Nat.mul_lt_mul_of_pos_right h (lt_trans (by positivity) h))
  have hz : z+z ≤ d.B^3 := by
    have hu := d.room
    have hkl := Nat.mul_le_mul_left (k+2) d.lp
    rw [mul_one] at hkl
    have hkb : k+2 ≤ d.B := by omega
    have h1 := Nat.mul_le_mul_left d.B hkb
    have h2 := Nat.mul_le_mul_right (d.B^2) d.big
    have h3 := d.big
    unfold z
    nlinarith
  exact hh.trans ((Nat.mul_le_mul_left _ hs).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hz))

lemma ord_bound {t q : ℕ} (ht : t ≤ 2^(d.B^3)) (hq : q.Prime) :
    t.factorization q ≤ d.B^3 :=
  Nat.factorization_le_of_le_pow (ht.trans (Nat.pow_le_pow_left hq.two_le _))

lemma guard_tau {u q : ℕ} (hu : 0 < u) (hub : u ≤ 2^(d.B^3)) (hq : q ∈ d.S) :
    ¬ q ∣ u.divisors.card := by
  have hp := (d.S_large hq).1
  rw [← hp.coprime_iff_not_dvd, Nat.card_divisors hu.ne', Nat.coprime_prod_right_iff]
  intro s hs
  have h := d.ord_bound hub (Nat.mem_primeFactors.mp hs).1
  have := d.S_lower hq
  exact hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)) (by omega)

lemma no_cross (j : ℕ) {r : ℕ → ℕ} (hr : ∀ s ∈ d.F, r s ≤ d.B^3)
    {q s : ℕ} (hq : q ∈ d.S) (hs : s ∈ d.S) (hne : q ≠ s) :
    ¬ q ∣ d.output j r s := by
  have ha := (d.rows s (d.SV hs)).avoid q (d.SV hq) hne
  have hz := hr s (mem_insert_of_mem hs)
  rcases mem_insert.mp hs with rfl|hs
  · rw [d.output_guard]
    have hl : 1 < d.A d.p := (d.rows d.p d.guard).lower
    have he : d.A d.p + r d.p = mask d.B d.p (d.t d.p) + (r d.p + 1) := by
      change d.A d.p + r d.p = d.A d.p - 1 + (r d.p + 1)
      omega
    rw [he]
    exact ha _ (by omega)
  · rw [d.output_switch j r hs]
    exact ha (r s) (by omega)

lemma fixed_ord {j t u q : ℕ} (ht : t ≤ 2^(d.B^3)) (hu : 0 < u) (hub : u ≤ 2^(d.B^3))
    (he : t = (∏ s ∈ d.F, d.output j t.factorization s) * u.divisors.card)
    (hq : q ∈ d.S) :
    t.factorization q = (d.output j t.factorization 2).factorization q +
      (d.output j t.factorization q).factorization q := by
  have hc := d.guard_tau hu hub hq
  have hn : u.divisors.card ≠ 0 := fun h => hc (by rw [h]; exact dvd_zero _)
  have ho (s : ℕ) : d.output j t.factorization s ≠ 0 := Nat.succ_ne_zero _
  have hr (s : ℕ) (hs : s ∈ d.F) := d.ord_bound ht (d.Fprime s hs)
  have h := congrArg (fun x : ℕ => x.factorization q) he
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr (fun x _ => ho x)) hn,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hc,add_zero,
    Nat.factorization_prod_apply (fun x _ => ho x),F,sum_insert d.two_not,
    sum_eq_single_of_mem q hq] at h
  · exact h
  · intro s hs hne
    exact Nat.factorization_eq_zero_of_not_dvd (d.no_cross j hr hq hs hne.symm)

lemma gate_switch {j t u : ℕ} (ht : t ≤ 2^(d.B^3)) (hu : 0 < u) (hub : u ≤ 2^(d.B^3))
    (he : t = (∏ s ∈ d.F, d.output j t.factorization s) * u.divisors.card) :
    t.factorization 2 = d.R j ∧ t.factorization d.p = 1 ∧
    ∀ q ∈ d.I, t.factorization q = 0 ∨ t.factorization q = 1 := by
  have hg := d.fixed_ord ht hu hub he d.Sp
  rw [d.output_two,d.output_guard] at hg
  have hdiv : d.p ∣ d.A d.p := by
    rw [d.Aeq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hpos : 0 < d.A d.p := ((d.rows d.p d.guard).lower).trans' (by decide)
  have hpg : t.factorization d.p ≠ 0 := by
    intro hz
    rw [hz,add_zero] at hg
    have := d.pprime.factorization_pos_of_dvd hpos.ne' hdiv
    omega
  have hpl := d.S_lower d.Sp
  have hpr := d.ord_bound ht d.pprime
  have hnd : ¬d.p ∣ d.A d.p + t.factorization d.p := by
    intro hh
    have hd := (Nat.dvd_add_iff_right hdiv).mpr hh
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hpg) hd
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero] at hg
  have h2 := Nat.dvd_of_factorization_pos (hg ▸ hpg :
    (d.p - d.R j + t.factorization 2).factorization d.p ≠ 0)
  have h2u := d.ord_bound ht Nat.prime_two
  have h2l := d.pgt j
  have he2 : t.factorization 2 = d.R j := by
    obtain ⟨a,ha⟩ := h2
    have h1 : a = 1 := by
      by_cases h : a = 0
      · rw [h,mul_zero] at ha
        omega
      by_contra hn
      have := Nat.mul_le_mul_left d.p (by omega : 2 ≤ a)
      omega
    rw [h1,mul_one] at ha
    omega
  have hguard : d.p - d.R j + t.factorization 2 = d.p := by omega
  rw [hguard, d.pprime.factorization_self] at hg
  refine ⟨he2,hg,?_⟩
  intro q hq
  have hs := d.fixed_ord ht hu hub he (d.Si hq)
  have hp := (d.S_large (d.Si hq)).1
  have hne := (Nat.coprime_primes hp d.pprime).mpr (d.imp hq)
  rw [d.output_two,hguard,Nat.factorization_eq_zero_of_not_dvd
    (hp.coprime_iff_not_dvd.mp hne),zero_add, d.output_switch j _ hq] at hs
  by_cases hz : t.factorization q = 0
  · exact Or.inl hz
  have hdp : q ∣ d.A q - 1 + t.factorization q :=
    Nat.dvd_of_factorization_pos (by rw [← hs]; exact hz)
  have ha : q ∣ d.A q := by
    rw [d.Aeq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hq1 : 1 < d.A q := (d.rows q (d.subset hq)).lower
  rw [show d.A q - 1 + t.factorization q = d.A q + (t.factorization q - 1) by omega] at hdp
  have hd := (Nat.dvd_add_iff_right ha).mpr hdp
  have hh := d.S_lower (d.Si hq)
  have hb := d.ord_bound ht hp
  right
  by_contra h
  have := Nat.le_of_dvd (by omega : 0 < t.factorization q - 1) hd
  omega

lemma unique_switch {j t u : ℕ} (ht : 0 < t)
    (he : t = (∏ s ∈ d.F, d.output j t.factorization s) * u.divisors.card)
    (hr : t.factorization 2 = d.R j)
    {i q : ℕ} (hi : i ∈ d.I) (hq : q ∈ d.I) (hqi : q ≠ i)
    (hi1 : t.factorization i = 1) (hq1 : t.factorization q = 1) : False := by
  let f := d.output j t.factorization
  have hh (s : ℕ) (hs : s ∈ d.I) (hs1 : t.factorization s = 1) :
      2^d.H ∣ f s := by
    have ha : 1 < d.A s := (d.rows s (d.subset hs)).lower
    unfold f
    rw [d.output_switch _ _ hs, hs1, Nat.sub_add_cancel (by omega), d.Aeq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdiv : 2^(2*d.H) ∣ t := by
    rw [two_mul, pow_add]
    apply dvd_trans _ (dvd_of_eq he.symm)
    apply dvd_mul_of_dvd_left
    have him : i ∈ d.F := mem_insert_of_mem (d.Si hi)
    have hqm : q ∈ d.F.erase i := mem_erase.mpr ⟨hqi,mem_insert_of_mem (d.Si hq)⟩
    rw [← mul_prod_erase d.F f him]
    exact mul_dvd_mul (hh i hi hi1) ((hh q hq hq1).trans (dvd_prod_of_mem _ hqm))
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization ht.ne').mp hdiv
  have := d.Rhi j
  omega

lemma base_zero (j : ℕ) (r : ℕ → ℕ) (hr : r 2 = d.R j) (hp : r d.p = 1)
    (hz : ∀ s ∈ d.I, r s = 0) : bases d.F r = 2^(d.R j) * d.p := by
  have he : ∏ s ∈ d.I, s ^ r s = 1 := prod_eq_one fun s hs => by rw [hz s hs,pow_zero]
  rw [bases,F,prod_insert d.two_not,S,prod_insert d.ng,he,hr,hp,pow_one,mul_one]

lemma out_zero (j : ℕ) (r : ℕ → ℕ) (hr : r 2 = d.R j) (hp : r d.p = 1)
    (hz : ∀ s ∈ d.I, r s = 0) : counts d.F (fun s => d.e j s + r s) = d.p * d.rest 0 := by
  have hguard : d.output j r 2 = d.p := by rw [d.output_two, hr]; have := d.pgt j; omega
  have he : ∀ s ∈ d.S, d.output j r s = d.item 0 s := by
    intro s hs
    rw [item,if_neg (d.S_large hs).1.ne_zero]
    rcases mem_insert.mp hs with rfl|hs
    · rw [d.output_guard,hp,d.Np]
    · rw [d.output_switch _ _ hs,hz s hs,add_zero,d.Ni hs]
  change d.F.prod (d.output j r) = _
  rw [F,prod_insert d.two_not,hguard,rest,prod_congr (rfl : d.S = d.S) he]

lemma base_single (j : ℕ) (r : ℕ → ℕ) (hr : r 2 = d.R j) (hp : r d.p = 1)
    {i : ℕ} (hi : i ∈ d.I) (hi1 : r i = 1) (hz : ∀ s ∈ d.I, s ≠ i → r s = 0) :
    bases d.F r = d.p*i * 2^(d.R j) := by
  have he : ∏ s ∈ d.I, s ^ r s = i := by
    rw [prod_eq_single_of_mem i hi, hi1,pow_one]
    exact fun s hs hn => by rw [hz s hs hn,pow_zero]
  rw [bases,F,prod_insert d.two_not,S,prod_insert d.ng,he,hr,hp,pow_one,mul_comm]

lemma out_single (j : ℕ) (r : ℕ → ℕ) (hr : r 2 = d.R j) (hp : r d.p = 1)
    {i : ℕ} (hi : i ∈ d.I) (hi1 : r i = 1) (hz : ∀ s ∈ d.I, s ≠ i → r s = 0) :
    counts d.F (fun s => d.e j s + r s) = d.p*i * (2^d.H * d.W i) := by
  have hguard : d.output j r 2 = d.p := by rw [d.output_two, hr]; have := d.pgt j; omega
  have he : ∀ s ∈ d.S.erase i, d.output j r s = d.item i s := by
    intro s hs
    obtain ⟨hsi,hs⟩ := mem_erase.mp hs
    rw [item,if_neg hsi]
    rcases mem_insert.mp hs with rfl|hs
    · rw [d.output_guard,hp,d.Np]
    · rw [d.output_switch _ _ hs,hz s hs hsi,add_zero,d.Ni hs]
  have hi' : d.output j r i = i * 2^d.H * (d.Q * d.M i) := by
    have ha : 1 < d.A i := (d.rows i (d.subset hi)).lower
    rw [d.output_switch _ _ hi, hi1,Nat.sub_add_cancel (by omega),d.Aeq]
  change d.F.prod (d.output j r) = _
  rw [F,prod_insert d.two_not,hguard,W,rest,← mul_prod_erase d.S (d.output j r) (d.Si hi),
    ← mul_prod_erase d.S (d.item i) (d.Si hi), prod_congr (rfl : d.S.erase i = d.S.erase i) he,
    hi', show d.item i i = d.M i from if_pos rfl]
  ring

def T (j i : ℕ) := d.p*i * 2^(d.R j) * d.W i

lemma required {j t : ℕ} (hj : j ∈ d.I) (ht : 0 < t) (he : t = (d.c j * t).divisors.card) :
    ∃ i ∈ d.I, t = d.T j i := by
  obtain ⟨u,hu,hsplit,hcop⟩ := take_bases ht d.F d.Fprime
  have htbound := d.fixed_bound ht he
  have hub := (Nat.le_of_dvd ht (show u ∣ t from ⟨bases d.F t.factorization,
    hsplit.trans (mul_comm _ _)⟩)).trans htbound
  have hi : t = counts d.F (fun s => d.e j s + t.factorization s) * u.divisors.card := calc
    _ = _ := he
    _ = (d.c j * (bases d.F t.factorization * u)).divisors.card :=
      congrArg (fun x : ℕ => (d.c j * x).divisors.card) hsplit
    _ = _ := eq_counts d.Fprime _ _ hcop
  have hi' : t = (∏ s ∈ d.F, d.output j t.factorization s) * u.divisors.card := hi
  obtain ⟨hr,hp,hs⟩ := d.gate_switch htbound hu hub hi'
  have hu2 := hcop 2 (mem_insert_self _ _)
  by_cases ha : ∃ i ∈ d.I, t.factorization i = 1
  · obtain ⟨i,hi0,hi1⟩ := ha
    have hz : ∀ s ∈ d.I, s ≠ i → t.factorization s = 0 := by
      intro s hs' hne
      exact (hs s hs').resolve_right (d.unique_switch ht hi' hr hi0 hs' hne hi1)
    rw [d.base_single j _ hr hp hi0 hi1 hz] at hsplit
    rw [d.out_single j _ hr hp hi0 hi1 hz] at hi
    have hmul := hsplit.symm.trans hi
    rw [mul_assoc (d.p*i),mul_assoc (d.p*i)] at hmul
    have hcut := Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos d.pprime.pos (d.S_large (d.Si hi0)).1.pos) hmul
    have hh : d.H + (d.W i).primeFactors.card ≤ d.R j := by rw [d.Wsize hi0 hj]; exact le_rfl
    have hwu := odd_end (d.Wprop i).1 (d.Wcop i 2 (mem_insert_self _ _))
      (d.Wprop i).2.1 hu hu2 hh hcut
    exact ⟨i,hi0,hsplit.trans (by rw [hwu.2]; rfl)⟩
  · have hz : ∀ s ∈ d.I, t.factorization s = 0 :=
      fun s hs' => (hs s hs').resolve_right fun h => ha ⟨s,hs',h⟩
    rw [d.base_zero j _ hr hp hz] at hsplit
    rw [d.out_zero j _ hr hp hz] at hi
    have hmul := hsplit.symm.trans hi
    rw [mul_comm _ d.p,mul_assoc d.p,mul_assoc d.p] at hmul
    have hcut : 2^(d.R j) * u = 2^0 * d.rest 0 * u.divisors.card := by
      rw [pow_zero, one_mul]
      exact Nat.eq_of_mul_eq_mul_left d.pprime.pos hmul
    have hh : 0 + (d.rest 0).primeFactors.card < d.R j := by
      rw [zero_add]
      exact lt_of_le_of_lt (d.rest_bound 0) (d.Rlo j)
    have hwu := odd_end (d.rest_prop 0).1 (d.rest_cop 0 2 (mem_insert_self _ _))
      (d.rest_prop 0).2.1 hu hu2 hh.le hcut
    exact False.elim (hh.ne hwu.1)

lemma sufficient {j i : ℕ} (hj : j ∈ d.I) (hi : i ∈ d.I) :
    0 < d.T j i ∧ d.T j i = (d.c j * d.T j i).divisors.card := by
  let r := fun s : ℕ => if s=2 then d.R j else if s=d.p then 1 else if s=i then 1 else 0
  have hr : r 2 = d.R j := if_pos rfl
  have hp : r d.p = 1 := by unfold r; rw [if_neg (d.S_two d.Sp).ne',if_pos rfl]
  have hi1 : r i = 1 := by
    unfold r
    rw [if_neg (d.S_two (d.Si hi)).ne', if_neg (d.imp hi),if_pos rfl]
  have hz : ∀ s ∈ d.I, s ≠ i → r s = 0 := by
    intro s hs hne
    unfold r
    rw [if_neg (d.S_two (d.Si hs)).ne', if_neg (d.imp hs),if_neg hne]
  have ht := eq_counts d.Fprime (d.e j) r (d.Wcop i)
  rw [d.base_single j r hr hp hi hi1 hz, d.out_single j r hr hp hi hi1 hz,
    square_tau (d.Wprop i).1 (d.Wprop i).2.1,d.Wsize hi hj] at ht
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos d.pprime.pos
    (d.S_large (d.Si hi)).1.pos) (by positivity)) (d.Wprop i).1,?_⟩
  change d.p*i * 2^(d.R j) * d.W i = (bases d.F (d.e j) * (d.p*i * 2^(d.R j) * d.W i)).divisors.card
  rw [ht,R,pow_add]
  ring

lemma unique_index {j i l : ℕ} (hi : i ∈ d.I) (hl : l ∈ d.I)
    (he : d.T j i = d.T j l) : i = l := by
  by_contra hn
  have hp := (d.S_large (d.Si hi)).1
  have hc : i.Coprime (d.T j l) :=
    ((((Nat.coprime_primes hp d.pprime).mpr (d.imp hi)).mul_right
      ((Nat.coprime_primes hp (d.S_large (d.Si hl)).1).mpr hn)).mul_right
        (((Nat.coprime_primes hp Nat.prime_two).mpr (d.S_two (d.Si hi)).ne').pow_right (d.R j))).mul_right
      (d.Wcop l i (mem_insert_of_mem (d.Si hi)))
  apply hp.coprime_iff_not_dvd.mp hc
  rw [← he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

open OMA.S_mo_467751 (solutions)

lemma result {j : ℕ} (hj : j ∈ d.I) : (solutions (d.c j)).ncard = k := by
  let f (i : ℕ) := d.c j * d.T j i
  have hs : solutions (d.c j) = ↑(d.I.image f) := by
    ext n
    change (0 < n ∧ n = d.c j * n.divisors.card) ↔ n ∈ d.I.image f
    rw [mem_image]
    constructor
    · rintro ⟨hn,he⟩
      have ht : 0 < n.divisors.card := by
        by_contra! h
        rw [show n.divisors.card = 0 by omega,mul_zero] at he
        omega
      obtain ⟨i,hi,he'⟩ := d.required hj ht (congrArg (fun x : ℕ => x.divisors.card) he)
      exact ⟨i,hi,(he.trans (congrArg (d.c j * ·) he')).symm⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hp,he⟩ := d.sufficient hj hi
      exact ⟨Nat.mul_pos (d.cp j) hp,congrArg (d.c j * ·) he⟩
  have hinj : Set.InjOn f ↑d.I := by
    intro i hi l hl he
    exact d.unique_index hi hl (Nat.eq_of_mul_eq_mul_left (d.cp j) he)
  rw [hs,Set.ncard_coe_finset,card_image_of_injOn hinj,d.card]

end Setup

end Frequency

theorem OMA.solution : OMA.R_mo_467751_R1.H2 := by
  intro k hk
  obtain ⟨d⟩ := Frequency.setup_exists k
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < d.I.card by rw [d.card]; omega)
  exact ⟨d.c j, d.cp j, d.result hj⟩
