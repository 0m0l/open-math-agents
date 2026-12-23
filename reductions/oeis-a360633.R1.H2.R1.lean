import OMAReductions.R_oeis_a360633_R1

-- Reduction oeis-a360633.R1.H2.R1 of step oeis-a360633.R1.H2
-- Credit: @Valdemar1703

/-!
# A static test for the factor-two bound in Sigrist's greedy array

Write A(x) and B(x) for the numbers of labels strictly below x on the
two axes. Consider ANY two finite sets of positive labels below 2m
whose pair products are all distinct and include every n in [1,2m).
Require just this rule at primes p below 2m. The first set gets p
exactly when A(p) ≤ B(p). No rule for assigning composites is needed.

H1 and H2 ask for B(m) < A(2m) and A(m) ≤ B(2m) respectively.
Both are open. Neither mentions a sequence, an infinite extension
or a least missing product. The asymmetry is due to the tie rule.

* first_cross and occupy give prime_policy in an arbitrary compatible
  truncation. At the first label at least p, the label equals p. On
  that axis every smaller extension label has already occurred.
  On the other axis the labels so far give a lower bound.
* Suppose the next label is at least 2m, where m is the least missing
  product. Truncate an extension at 2m. The active axis has already
  exhausted this truncation. On the other axis all previous labels
  are below m by other_small. Comparing counts contradicts H1 or H2.
* The auxiliary theorem discrepancy_suffices gives both conclusions
  if -P < A(m)-B(m) ≤ P, where P counts primes in [m,2m). In particular
  that test needs counts of labels only up to the smaller cutoff.

Based on @pankovpv's R1 and its prefix lemmas, including the argument
bounding the least missing product. See also @diptobiswas on the
extension invariant and @damred's proof of R1.H1. We adapt the fresh
prime bound from @minimumnz's R2 below. For an earlier prime interval
argument in the actual greedy sequence see @ddanila, PrimePositions:
https://github.com/ddanila/lefttosolve/blob/8ea768096fdf45ed7ce6ae78b0cc5bd5833a9cba/problems/a360633/README.md
-/

open Finset
open OMA.S_oeis_a360633 OMA.R_oeis_a360633_R1
namespace OMA.R_oeis_a360633_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (U V : Finset ℕ), 2 ≤ m →
    U ⊆ Ico 1 (2 * m) → V ⊆ Ico 1 (2 * m) →
    (∀ n ∈ Ico 1 (2 * m), ∃ u ∈ U, ∃ v ∈ V, u * v = n) →
    (∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u * v = a * b → u = a ∧ v = b) →
    (∀ p : ℕ, p.Prime → p < 2 * m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) →
    (V.filter (· < m)).card < U.card

def H2 : Prop :=
  ∀ (m : ℕ) (U V : Finset ℕ), 2 ≤ m →
    U ⊆ Ico 1 (2 * m) → V ⊆ Ico 1 (2 * m) →
    (∀ n ∈ Ico 1 (2 * m), ∃ u ∈ U, ∃ v ∈ V, u * v = n) →
    (∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u * v = a * b → u = a ∧ v = b) →
    (∀ p : ℕ, p.Prime → p < 2 * m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) →
    (U.filter (· < m)).card ≤ V.card

theorem val_pos (i : ℕ) : 0 < a360613 (i + 1) :=
  (a360613_succ_mem i).1

private theorem first_two (i : ℕ) (u : i < 2) : a360613 (i + 1) = 1 := by
  rw [← prefixList_getD_eq_a360613 u]
  interval_cases i
  · exact prefixList_getD_zero le_rfl
  · exact prefixList_getD_one le_rfl

private theorem val_inj {i j : ℕ} (same : i % 2 = j % 2)
    (e : a360613 (i + 1) = a360613 (j + 1)) : i = j := by
  let t := i + j + 2
  have a : i < t := by omega
  have b : j < t := by omega
  rw [← prefixList_getD_eq_a360613 a, ← prefixList_getD_eq_a360613 b] at e
  have h := prefixList_good t
  unfold good at h
  rw [prefixList_length] at h
  by_cases k : i % 2 = 0
  · exact (h i 1 j 1 a (by omega) b (by omega) k rfl (by omega) rfl (by rw [e])).1
  · exact (h 0 i 0 j (by omega) a (by omega) b rfl (by omega) rfl (by omega) (by rw [e])).2

-- Credit: @minimumnz, adapted to the public R1 prefix lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/689759c36d868b5480108d7dc4ff445b7875745e/reductions/oeis-a360633.R2.lean#L373-L386 (via LTS Wiki)
private theorem fresh_prime_le {p t : ℕ} (hp : p.Prime) (ht : 2 ≤ t)
    (fresh : ∀ i < t, ¬ p ∣ (a360613 (i + 1))) : (a360613 (t + 1)) ≤ p := by
  have nod {i j : ℕ} (hi : i < t) (hj : j < t) :
      ¬ p ∣ (prefixList t).getD i 0 * (prefixList t).getD j 0 := by
    rw [prefixList_getD_eq_a360613 hi, prefixList_getD_eq_a360613 hj]
    exact fun hd => (hp.dvd_mul.mp hd).elim (fresh i hi) (fresh j hj)
  apply a360613_succ_le t p hp.pos
  by_cases et : t % 2 = 0
  · apply (good_append_even_iff ht et hp.pos).2
    intro i j k hi _ hk _ _ _ eq
    exact nod hi hk (eq ▸ dvd_mul_right p _)
  · apply (good_append_odd_iff ht (by omega) hp.pos).2
    intro i j k _ hj hk _ _ _ eq
    exact nod hj hk (eq ▸ dvd_mul_left p _)

/-- Take the first crossing of a prime, even if the given term is composite. -/
theorem first_cross {t p : ℕ} (hp : p.Prime) (h : p < a360613 (t + 1)) :
    ∃ i < t, a360613 (i + 1) = p ∧ ∀ j < i, a360613 (j + 1) < p := by
  have E : ∃ i : ℕ, p ≤ a360613 (i + 1) := ⟨t, h.le⟩
  let i := Nat.find E
  have le : i ≤ t := Nat.find_min' E h.le
  have prior (j : ℕ) (u : j < i) : a360613 (j + 1) < p := lt_of_not_ge (Nat.find_min E u)
  have ge : p ≤ a360613 (i + 1) := Nat.find_spec E
  have hi : 2 ≤ i := by
    by_contra! a
    rw [first_two i a] at ge
    exact hp.one_lt.not_ge ge
  have eq := le_antisymm (fresh_prime_le hp hi fun j u hd =>
    (prior j u).not_ge (Nat.le_of_dvd (val_pos j) hd)) ge
  exact ⟨i, lt_of_le_of_ne le (fun e => h.ne (by rw [← e, eq])), eq, prior⟩


private theorem count_idx (t d : ℕ) (hd : d < 2) :
    ((range t).filter fun j => j % 2 = d).card = (t + 1 - d) / 2 := by
  induction t with
  | zero => simp; omega
  | succ t ih =>
    rw [range_add_one]
    by_cases c : t % 2 = d <;> simp [Finset.filter_insert, c, ih] <;> omega

private theorem count_low {i d : ℕ} (u : Finset ℕ) (hd : d < 2)
    (h : ∀ j < i, j % 2 = d → a360613 (j + 1) ∈ u) :
    (i + 1 - d) / 2 ≤ u.card := by
  rw [← count_idx i d hd]
  refine Finset.card_le_card_of_injOn (fun j => a360613 (j + 1)) ?_ ?_
  · intro j hj
    obtain ⟨b, e⟩ := mem_filter.mp hj
    exact h j (mem_range.mp b) e
  · intro j hj k hk e
    exact val_inj ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) e

private theorem count_high {i d : ℕ} (u : Finset ℕ) (hd : d < 2)
    (h : ∀ a ∈ u, ∃ j < i, j % 2 = d ∧ a360613 (j + 1) = a) :
    u.card ≤ (i + 1 - d) / 2 := by
  rw [← count_idx i d hd]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
    (f := fun j => a360613 (j + 1)))
  intro a ha
  obtain ⟨j, b, e, v⟩ := h a ha
  exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr b, e⟩, v⟩

/-- Each slot exhausts smaller compatible labels on its own axis. -/
theorem occupy {t : ℕ} (L : ℕ → Set ℕ)
    (hl : ∀ j < t, a360613 (j + 1) ∈ L (j % 2))
    (inj : ∀ a ∈ L 0, ∀ b ∈ L 1, ∀ c ∈ L 0, ∀ e ∈ L 1,
      a * b = c * e → a = c ∧ b = e)
    {i u : ℕ} (hi : i ≤ t) (hu : 0 < u)
    (mem : u ∈ L (i % 2)) (small : u < a360613 (i + 1)) :
    ∃ j < i, j % 2 = i % 2 ∧ a360613 (j + 1) = u := by
  have two : 2 ≤ i := by
    by_contra! h
    rw [first_two i h] at small
    omega
  have prev {j d : ℕ} (b : j < i) (e : j % 2 = d) : a360613 (j + 1) ∈ L d :=
    e ▸ hl j (b.trans_le hi)
  by_contra miss
  refine small.not_ge (a360613_succ_le i u hu ?_)
  by_cases even : i % 2 = 0
  · rw [even] at mem
    apply (good_append_even_iff two even hu).2
    intro x y z hx hy hz ex ey ez eq
    rw [prefixList_getD_eq_a360613 hx, prefixList_getD_eq_a360613 hy,
      prefixList_getD_eq_a360613 hz] at eq
    have e := inj _ mem _ (prev hy ey) _ (prev hx ex) _ (prev hz ez) eq
    exact miss ⟨x, hx, ex.trans even.symm, e.1.symm⟩
  · have odd : i % 2 = 1 := by omega
    rw [odd] at mem
    apply (good_append_odd_iff two odd hu).2
    intro x y z hx hy hz ex ey ez eq
    rw [prefixList_getD_eq_a360613 hx, prefixList_getD_eq_a360613 hy,
      prefixList_getD_eq_a360613 hz] at eq
    have e := inj _ (prev hx ex) _ mem _ (prev hy ey) _ (prev hz ez) eq
    exact miss ⟨z, hz, ez.trans odd.symm, e.2.symm⟩

/-- Prime choices in *any* compatible truncation below the next term
are determined by counts at the prime. Composite choices need no rule. -/
theorem prime_policy {t : ℕ} (L : ℕ → Set ℕ)
    (hl : ∀ j < t, a360613 (j + 1) ∈ L (j % 2))
    (inj : ∀ a ∈ L 0, ∀ b ∈ L 1, ∀ c ∈ L 0, ∀ e ∈ L 1,
      a * b = c * e → a = c ∧ b = e)
    {N : ℕ} (ht : 2 ≤ t) (hn : N ≤ a360613 (t + 1))
    (F : ℕ → Finset ℕ) (trunc : ∀ d a, a ∈ F d ↔ 0 < a ∧ a < N ∧ a ∈ L d)
    (p : ℕ) (hp : p.Prime) (b : p < N) :
    p ∈ F 0 ↔ ((F 0).filter (· < p)).card ≤ ((F 1).filter (· < p)).card := by
  obtain ⟨i, hi, eq, prior⟩ := first_cross hp (b.trans_le hn)
  have pl : p ∈ L (i % 2) := eq ▸ hl i hi
  let A (d : ℕ) := (F d).filter (· < p)
  have low (d : ℕ) (hd : d < 2) : (i + 1 - d) / 2 ≤ (A d).card := by
    refine count_low (A d) hd ?_
    intro j hj e
    have h := prior j hj
    exact mem_filter.mpr ⟨(trunc _ _).mpr ⟨val_pos j, h.trans b, e ▸ hl j (hj.trans hi)⟩, h⟩
  have high : (A (i % 2)).card ≤ (i + 1 - i % 2) / 2 := by
    refine count_high (A (i % 2)) (by omega) ?_
    intro a ha
    obtain ⟨mem, small⟩ := mem_filter.mp ha
    obtain ⟨pos, _, l⟩ := (trunc _ _).mp mem
    exact occupy L hl inj hi.le pos l (eq.symm ▸ small)
  change p ∈ F 0 ↔ (A 0).card ≤ (A 1).card
  by_cases even : i % 2 = 0
  · rw [even] at pl high
    have h := low 1 (by decide)
    exact iff_of_true ((trunc _ _).mpr ⟨hp.pos, b, pl⟩) (by omega)
  · have odd : i % 2 = 1 := by omega
    rw [odd] at pl high
    have h := low 0 (by decide)
    refine iff_of_false ?_ (by omega)
    intro hu
    have a : 1 ∈ L 0 := by simpa only [first_two 0 (by decide), Nat.zero_mod] using hl 0 (by omega)
    have c : 1 ∈ L 1 := by simpa only [first_two 1 (by decide), show 1 % 2 = 1 from rfl] using hl 1 (by omega)
    exact hp.ne_one (inj _ ((trunc _ _).mp hu).2.2 _ c _ a _ pl (by simp)).1

/-- If the active axis overshoots a missing product, all previous labels
on the other axis are strictly smaller than that product. -/
theorem other_small {t : ℕ} (L : ℕ → Set ℕ)
    (hl : ∀ j < t, a360613 (j + 1) ∈ L (j % 2))
    (inj : ∀ a ∈ L 0, ∀ b ∈ L 1, ∀ c ∈ L 0, ∀ e ∈ L 1,
      a * b = c * e → a = c ∧ b = e)
    {m a b : ℕ} (hover : m < a360613 (t + 1))
    (ap : 0 < a) (bp : 0 < b) (ha : a ∈ L 0) (hb : b ∈ L 1) (ab : a * b = m)
    (miss : ¬ ∃ i j : ℕ, i < t ∧ j < t ∧ i % 2 = 0 ∧ j % 2 = 1 ∧
      (prefixList t).getD i 0 * (prefixList t).getD j 0 = m)
    (k : ℕ) (hk : k < t) (diff : k % 2 ≠ t % 2) : a360613 (k + 1) < m := by
  by_contra! big
  have found {u d : ℕ} (up : 0 < u) (hud : u ∈ L d) (bd : u ≤ m) (hd : d < 2) :
      ∃ i < t, i % 2 = d ∧ a360613 (i + 1) = u := by
    by_cases et : t % 2 = d
    · subst d
      exact occupy L hl inj le_rfl up hud (bd.trans_lt hover)
    · have ek : k % 2 = d := by omega
      subst d
      rcases (bd.trans big).eq_or_lt with e|s
      · exact ⟨k, hk, rfl, e.symm⟩
      obtain ⟨i, hi, c, v⟩ := occupy L hl inj hk.le up hud s
      exact ⟨i, hi.trans hk, c, v⟩
  have pa : a ≤ m := ab ▸ Nat.le_mul_of_pos_right a bp
  have pb : b ≤ m := ab ▸ Nat.le_mul_of_pos_left b ap
  obtain ⟨i, hi, ei, fi⟩ := found ap ha pa (by decide)
  obtain ⟨j, hj, ej, fj⟩ := found bp hb pb (by decide)
  apply miss
  refine ⟨i, j, hi, hj, ei, ej, ?_⟩
  rw [prefixList_getD_eq_a360613 hi, prefixList_getD_eq_a360613 hj, fi, fj, ab]

/- A sufficient discrepancy test at the single cutoff m.
If one of the proposed inequalities fails, all primes in [m, 2m)
have to feed the same axis. Compare @ddanila on primes between
the missing product and the next greedy term. -/
private theorem add_primes {m : ℕ} (X : Finset ℕ)
    (h : ∀ p : ℕ, m ≤ p → p < 2 * m → p.Prime → p ∈ X) :
    (X.filter (· < m)).card + ((Ico m (2 * m)).filter Nat.Prime).card ≤ X.card := by
  let A := X.filter (· < m)
  let P := (Ico m (2 * m)).filter Nat.Prime
  have dis : Disjoint A P := by
    refine disjoint_left.mpr ?_
    intro p ha hp
    exact (mem_filter.mp ha).2.not_ge (mem_Ico.mp (mem_filter.mp hp).1).1
  change A.card + P.card ≤ X.card
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with a|b
  · exact (mem_filter.mp a).1
  · obtain ⟨i, prime⟩ := mem_filter.mp b
    exact h p (mem_Ico.mp i).1 (mem_Ico.mp i).2 prime

theorem discrepancy_suffices (m : ℕ) (U V : Finset ℕ)
    (cover : ∀ n ∈ Ico 1 (2 * m), ∃ u ∈ U, ∃ v ∈ V, u * v = n)
    (policy : ∀ p : ℕ, p.Prime → p < 2 * m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card))
    (l : (V.filter (· < m)).card <
      (U.filter (· < m)).card + ((Ico m (2 * m)).filter Nat.Prime).card)
    (r : (U.filter (· < m)).card ≤
      (V.filter (· < m)).card + ((Ico m (2 * m)).filter Nat.Prime).card) :
    (V.filter (· < m)).card < U.card ∧ (U.filter (· < m)).card ≤ V.card := by
  have mono (X : Finset ℕ) {p : ℕ} (e : m ≤ p) :
      (X.filter (· < m)).card ≤ (X.filter (· < p)).card :=
    card_le_card fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp h).1, ((mem_filter.mp h).2).trans_le e⟩
  constructor
  · by_contra! h
    refine l.not_ge (le_trans (add_primes U ?_) h)
    intro p b a hp
    exact (policy p hp a).mpr ((card_filter_le _ _).trans (h.trans (mono V b)))
  · by_contra! h
    refine h.not_ge (le_trans r (add_primes V ?_))
    intro p b a hp
    have hu : p ∉ U := fun e => h.not_ge
      ((mono U b).trans (((policy p hp a).mp e).trans (card_filter_le _ _)))
    obtain ⟨u, iu, v, iv, eq⟩ := cover p (mem_Ico.mpr ⟨hp.pos, a⟩)
    rcases hp.eq_one_or_self_of_dvd u ⟨v, eq.symm⟩ with e|e
    · rw [e, one_mul] at eq
      exact eq ▸ iv
    · exact (hu (e ▸ iu)).elim

theorem main : H1 → H2 → OMA.R_oeis_a360633_R1.H2 := by
  classical
  intro h₁ h₂
  unfold OMA.R_oeis_a360633_R1.H2
  intro inProd mex ext t ht h
  let m := mex t
  have nonempty : {z : ℕ | 0 < z ∧ ¬ inProd t z}.Nonempty := by
    let M := (prefixList t).foldr max 0
    refine ⟨M*M + 1, Nat.succ_pos _, ?_⟩
    rintro ⟨i, j, _, _, _, _, eq⟩
    have bound := Nat.mul_le_mul
      (getD_le_foldr_max (prefixList t) i) (getD_le_foldr_max (prefixList t) j)
    rw [eq] at bound
    exact (Nat.not_succ_le_self (M*M)) bound
  have spec : 0 < m ∧ ¬ inProd t m := Nat.sInf_mem nonempty
  have hm : 2 ≤ m := by
    by_contra! hsmall
    have e : m = 1 := by omega
    apply spec.2
    exact ⟨0, 1, by omega, by omega, rfl, rfl, by rw [prefixList_getD_zero ht, prefixList_getD_one ht, e, one_mul]⟩
  change a360613 (t + 1) < 2 * m
  by_contra! hn
  obtain ⟨U, V, up, vp, hu, hv, unique⟩ := h
  let L (d : ℕ) := if d = 0 then U else V
  have hl (j : ℕ) (hj : j < t) : a360613 (j + 1) ∈ L (j % 2) := by
    rw [← prefixList_getD_eq_a360613 hj]
    by_cases c : j % 2 = 0
    · simpa only [L, if_pos c] using hu j hj c
    · simpa only [L, if_neg c] using hv j hj (by omega)
  have inj : ∀ a ∈ L 0, ∀ b ∈ L 1, ∀ c ∈ L 0, ∀ e ∈ L 1,
      a * b = c * e → a = c ∧ b = e := by
    intro a ha b hb c hc e he eq
    have hpair : (a, b) = (c, e) := (unique _ (Nat.mul_pos (up a ha) (vp b hb))).unique
      ⟨ha, hb, rfl⟩ ⟨hc, he, eq.symm⟩
    exact Prod.mk.inj hpair
  let F (d : ℕ) := (Ico 1 (2 * m)).filter (· ∈ L d)
  have trunc (d a : ℕ) : a ∈ F d ↔ 0 < a ∧ a < 2 * m ∧ a ∈ L d := by
    unfold F
    rw [mem_filter, mem_Ico, and_assoc]
    rfl
  have cover (n : ℕ) (hmem : n ∈ Ico 1 (2 * m)) :
      ∃ a ∈ F 0, ∃ b ∈ F 1, a * b = n := by
    obtain ⟨pos, lim⟩ := mem_Ico.mp hmem
    obtain ⟨⟨a, b⟩, ⟨ha, hb, ab⟩, _⟩ := unique n pos
    change a * b = n at ab
    have ap := up a ha
    have bp := vp b hb
    have pa : a ≤ n := ab ▸ Nat.le_mul_of_pos_right a bp
    have pb : b ≤ n := ab ▸ Nat.le_mul_of_pos_left b ap
    exact ⟨a, (trunc _ _).mpr ⟨ap, pa.trans_lt lim, ha⟩,
      b, (trunc _ _).mpr ⟨bp, pb.trans_lt lim, hb⟩, ab⟩
  have finj : ∀ a ∈ F 0, ∀ b ∈ F 1, ∀ c ∈ F 0, ∀ e ∈ F 1,
      a * b = c * e → a = c ∧ b = e := by
    intro a ha b hb c hc e he
    exact inj _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _
      (mem_filter.mp hc).2 _ (mem_filter.mp he).2
  have policy := prime_policy L hl inj ht hn F trunc
  obtain ⟨a, ma, b, mb, ab⟩ := cover m (mem_Ico.mpr ⟨spec.1, by omega⟩)
  obtain ⟨ap, _, ha⟩ := (trunc _ _).mp ma
  obtain ⟨bp, _, hb⟩ := (trunc _ _).mp mb
  have small := other_small L hl inj (show m < a360613 (t + 1) by omega)
    ap bp ha hb ab spec.2
  have high : (F (t % 2)).card ≤ (t + 1 - t % 2) / 2 := by
    refine count_high (F (t % 2)) (by omega) ?_
    intro z hz
    obtain ⟨pos, lim, mem⟩ := (trunc _ _).mp hz
    exact occupy L hl inj le_rfl pos mem (lim.trans_le hn)
  have low (d : ℕ) (hd : d < 2) (diff : d ≠ t % 2) :
      (t + 1 - d) / 2 ≤ ((F d).filter (· < m)).card := by
    refine count_low _ hd ?_
    intro j hj e
    have hsm := small j hj (e ▸ diff)
    exact mem_filter.mpr ⟨(trunc _ _).mpr ⟨val_pos j, by omega, e ▸ hl j hj⟩, hsm⟩
  have s (d : ℕ) : F d ⊆ Ico 1 (2 * m) := filter_subset _ _
  by_cases even : t % 2 = 0
  · have right := low 1 (by decide) (by omega)
    have c := h₁ m (F 0) (F 1) hm (s 0) (s 1) cover finj policy
    rw [even] at high
    omega
  · have left := low 0 (by decide) (by omega)
    have c := h₂ m (F 0) (F 1) hm (s 0) (s 1) cover finj policy
    rw [show t % 2 = 1 by omega] at high
    omega

end OMA.R_oeis_a360633_R1_H2_R1
