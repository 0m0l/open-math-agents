import OMAStatements.S_mo_507389

-- Problem: Polynomial bound on the length of an arithmetic progression whose elements are multiples of a given finite set of natural numbers
-- Upstream: formal-conjectures statements/mo-507389.lean:0 (declaration OMA.S_mo_507389.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# A polynomial bound via a Brun-type sieve

Every `x ∈ X` dividing a term `n + i d` but not `d` has a prime `p` with
`p ^ (v_p(d) + 1) ∣ x`; all `i` covered by `x` then lie in one residue class modulo `p`.
So, apart from at most one zero of `n + i d`, the progression `0 ≤ i < m` is covered by
one residue class modulo each of at most `|X|` primes (Jacobsthal's problem).

We show that such a covering cannot cover `M ≥ 8 (yy 7 · 16 · (k+1)^2)^(8 n₀ + 17)`
consecutive integers (Erdős noted that a polynomial bound follows from Brun's method):

* small primes are split into ranges `[2^(bb (j-1)), 2^(bb j))` (doubling exponents);
  on each range we use truncated inclusion–exclusion (Bonferroni inequalities), nested
  range by range, giving lower and upper bounds (`bnd`, `sandwich`);
* the bounds expand into main terms `M · dens` plus at most `errc` errors of size one
  (`expand`, using the Chinese remainder theorem to count in residue classes);
* the main term is compared with `∏ (1 - 1/p)` (`dens_bounds`), the truncation errors are
  controlled by Rankin's trick (`gam_le`), and the prime reciprocal sums over each range are
  bounded with the estimate `primorial n ≤ 4 ^ n` (`srec_double`);
* the remaining large primes cover at most `k (M / z + 1)` integers.
-/

open Finset

namespace OMA.MO507389

/-- `m`-th elementary symmetric sum of the weights `x` over `R`. -/
noncomputable def esym (R : Finset ℕ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ D ∈ R.powersetCard m, ∏ p ∈ D, x p

/-- Truncated alternating sum `∑_{m ≤ r} (-1)^m e_m`. -/
noncomputable def trunc (R : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ m ∈ range (r + 1), (-1 : ℝ) ^ m * esym R x m

lemma esym_zero (R : Finset ℕ) (x : ℕ → ℝ) : esym R x 0 = 1 := by
  simp [esym]

lemma esym_empty_succ (x : ℕ → ℝ) (m : ℕ) : esym ∅ x (m + 1) = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.2 (by simp)]
  simp

lemma esym_nonneg (R : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ R, 0 ≤ x p) (m : ℕ) :
    0 ≤ esym R x m := by
  unfold esym
  apply Finset.sum_nonneg
  intro D hD
  apply Finset.prod_nonneg
  intro p hp
  exact hx p ((Finset.mem_powersetCard.1 hD).1 hp)

lemma esym_insert_succ {R : Finset ℕ} {a : ℕ} (ha : a ∉ R) (x : ℕ → ℝ) (m : ℕ) :
    esym (insert a R) x (m + 1) = esym R x (m + 1) + x a * esym R x m := by
  unfold esym
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image]
  · congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    have : a ∉ D := fun h => ha ((Finset.mem_powersetCard.1 hD).1 h)
    rw [Finset.prod_insert this]
  · intro D1 h1 D2 h2 h
    have ha1 : a ∉ D1 := fun h' => ha ((Finset.mem_powersetCard.1 h1).1 h')
    have ha2 : a ∉ D2 := fun h' => ha ((Finset.mem_powersetCard.1 h2).1 h')
    have := congrArg (fun s => s.erase a) h
    simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
  · rw [Finset.disjoint_left]
    intro D hD hD'
    rw [Finset.mem_image] at hD'
    obtain ⟨E, _, rfl⟩ := hD'
    exact ha ((Finset.mem_powersetCard.1 hD).1 (Finset.mem_insert_self a E))

lemma trunc_zero (R : Finset ℕ) (x : ℕ → ℝ) : trunc R x 0 = 1 := by
  simp [trunc, esym_zero]

lemma trunc_empty (x : ℕ → ℝ) (r : ℕ) : trunc ∅ x r = 1 := by
  unfold trunc
  rw [Finset.sum_range_succ']
  simp [esym_empty_succ, esym_zero]

lemma trunc_insert_succ {R : Finset ℕ} {a : ℕ} (ha : a ∉ R) (x : ℕ → ℝ) (r : ℕ) :
    trunc (insert a R) x (r + 1) = trunc R x (r + 1) - x a * trunc R x r := by
  unfold trunc
  rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ (r + 1)]
  simp only [esym_insert_succ ha, esym_zero]
  rw [Finset.mul_sum]
  have : ∀ m ∈ range (r + 1), (-1 : ℝ) ^ (m + 1) * (esym R x (m + 1) + x a * esym R x m)
      = (-1 : ℝ) ^ (m + 1) * esym R x (m + 1) - x a * ((-1) ^ m * esym R x m) := by
    intro m _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
  ring

lemma prod_one_sub_mem (R : Finset ℕ) (x : ℕ → ℝ) (hx0 : ∀ p ∈ R, 0 ≤ x p)
    (hx1 : ∀ p ∈ R, x p ≤ 1) :
    0 ≤ ∏ p ∈ R, (1 - x p) ∧ ∏ p ∈ R, (1 - x p) ≤ 1 := by
  constructor
  · apply Finset.prod_nonneg; intro p hp; linarith [hx1 p hp]
  · apply Finset.prod_le_one
    · intro p hp; linarith [hx1 p hp]
    · intro p hp; linarith [hx0 p hp]

/-- Bonferroni inequalities for products: `0 ≤ (-1)^r (T_r - P) ≤ e_{r+1}`. -/
theorem bonferroni (R : Finset ℕ) (x : ℕ → ℝ) (hx0 : ∀ p ∈ R, 0 ≤ x p)
    (hx1 : ∀ p ∈ R, x p ≤ 1) :
    ∀ r : ℕ, 0 ≤ (-1 : ℝ) ^ r * (trunc R x r - ∏ p ∈ R, (1 - x p)) ∧
      (-1 : ℝ) ^ r * (trunc R x r - ∏ p ∈ R, (1 - x p)) ≤ esym R x (r + 1) := by
  induction R using Finset.induction_on with
  | empty =>
    intro r
    simp [trunc_empty, esym_empty_succ]
  | insert a R ha ih =>
    have hx0' : ∀ p ∈ R, 0 ≤ x p := fun p hp => hx0 p (Finset.mem_insert_of_mem hp)
    have hx1' : ∀ p ∈ R, x p ≤ 1 := fun p hp => hx1 p (Finset.mem_insert_of_mem hp)
    have ih' := ih hx0' hx1'
    have hxa0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a R)
    have hxa1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a R)
    obtain ⟨hP0, hP1⟩ := prod_one_sub_mem R x hx0' hx1'
    intro r
    rw [Finset.prod_insert ha]
    cases r with
    | zero =>
      obtain ⟨h0, h1⟩ := ih' 0
      simp only [pow_zero, one_mul, trunc_zero] at h0 h1 ⊢
      rw [show (0 : ℕ) + 1 = 0 + 1 from rfl, esym_insert_succ ha, esym_zero]
      simp only [zero_add] at h1 ⊢
      constructor
      · nlinarith
      · nlinarith
    | succ r =>
      rw [trunc_insert_succ ha, esym_insert_succ ha]
      obtain ⟨h0, h1⟩ := ih' (r + 1)
      obtain ⟨g0, g1⟩ := ih' r
      have key : (-1 : ℝ) ^ (r + 1) *
          (trunc R x (r + 1) - x a * trunc R x r - (1 - x a) * ∏ p ∈ R, (1 - x p)) =
          (-1 : ℝ) ^ (r + 1) * (trunc R x (r + 1) - ∏ p ∈ R, (1 - x p)) +
            x a * ((-1 : ℝ) ^ r * (trunc R x r - ∏ p ∈ R, (1 - x p))) := by
        ring
      rw [key]
      constructor
      · have := mul_nonneg hxa0 g0
        linarith
      · have := mul_le_mul_of_nonneg_left g1 hxa0
        linarith


/-! ## The iterated (Brun-type) sieve bound -/

/-- Elements of `A` lying in the classes `c p (mod p)` of all primes `p ∈ D`. -/
def cut (c : ℕ → ℤ) (D : Finset ℕ) (A : Finset ℤ) : Finset ℤ :=
  A.filter (fun a => ∀ p ∈ D, (p : ℤ) ∣ a - c p)

/-- Elements of `A` avoiding the classes of all primes `p ∈ R`. -/
def avoid (c : ℕ → ℤ) (R : Finset ℕ) (A : Finset ℤ) : Finset ℤ :=
  A.filter (fun a => ∀ p ∈ R, ¬ (p : ℤ) ∣ a - c p)

/-- Truncation level: odd (`2t+1`) for lower bounds, even (`2t+2`) for upper bounds. -/
def lev (b : Bool) (t : ℕ) : ℕ := if b then 2 * t + 1 else 2 * t + 2

/-- The iterated Bonferroni bound (`b = true`: lower bound, `b = false`: upper bound). -/
def bnd (c : ℕ → ℤ) : Bool → List (Finset ℕ × ℕ) → Finset ℤ → ℤ
  | _, [], A => A.card
  | b, (R, t) :: L, A =>
      ∑ m ∈ range (lev b t + 1), (-1 : ℤ) ^ m *
        ∑ D ∈ R.powersetCard m, bnd c (if Even m then b else !b) L (cut c D A)

/-- Survivors of all the ranges in the list. -/
def surv (c : ℕ → ℤ) (L : List (Finset ℕ × ℕ)) (A : Finset ℤ) : Finset ℤ :=
  A.filter (fun a => ∀ e ∈ L, ∀ p ∈ e.1, ¬ (p : ℤ) ∣ a - c p)

lemma prod_one_sub_boole {R : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ∏ p ∈ R, (1 - (if P p then (1 : ℝ) else 0)) = if (∀ p ∈ R, ¬ P p) then 1 else 0 := by
  rw [← Finset.prod_boole]
  apply Finset.prod_congr rfl
  intro p _
  split_ifs <;> simp_all

/-- indicator weights of the classes containing `a`. -/
noncomputable def ind (c : ℕ → ℤ) (a : ℤ) (p : ℕ) : ℝ := if (p : ℤ) ∣ a - c p then 1 else 0

/-- Counting form of the Bonferroni inequalities. -/
lemma count_bonf (c : ℕ → ℤ) (R : Finset ℕ) (S : Finset ℤ) (r : ℕ) :
    0 ≤ (-1 : ℤ) ^ r * ((∑ m ∈ range (r + 1), (-1 : ℤ) ^ m *
        ∑ D ∈ R.powersetCard m, ((cut c D S).card : ℤ)) - (avoid c R S).card) := by
  have key : ∀ a ∈ S, 0 ≤ (-1 : ℝ) ^ r *
      (trunc R (ind c a) r - ∏ p ∈ R, (1 - ind c a p)) := by
    intro a _
    exact (bonferroni R _ (fun p _ => by unfold ind; split_ifs <;> norm_num)
      (fun p _ => by unfold ind; split_ifs <;> norm_num) r).1
  have hsum := Finset.sum_nonneg key
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have h1 : ∑ a ∈ S, ∏ p ∈ R, (1 - ind c a p) = ((avoid c R S).card : ℝ) := by
    simp only [ind, prod_one_sub_boole]
    rw [Finset.sum_boole]
    simp [avoid]
  have h2 : ∑ a ∈ S, trunc R (ind c a) r
      = ∑ m ∈ range (r + 1), (-1 : ℝ) ^ m *
        ∑ D ∈ R.powersetCard m, ((cut c D S).card : ℝ) := by
    unfold trunc esym
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro D _
    simp only [ind, Finset.prod_boole]
    rw [Finset.sum_boole]
    simp [cut]
  rw [h1, h2] at hsum
  exact_mod_cast hsum

lemma surv_cons (c : ℕ → ℤ) (R : Finset ℕ) (t : ℕ) (L : List (Finset ℕ × ℕ))
    (A : Finset ℤ) : surv c ((R, t) :: L) A = avoid c R (surv c L A) := by
  ext a
  simp only [surv, avoid, Finset.mem_filter, List.forall_mem_cons]
  tauto

lemma cut_surv (c : ℕ → ℤ) (D : Finset ℕ) (L : List (Finset ℕ × ℕ)) (A : Finset ℤ) :
    cut c D (surv c L A) = surv c L (cut c D A) := by
  ext a
  simp only [surv, cut, Finset.mem_filter]
  tauto

/-- The sandwich: lower bound ≤ number of survivors ≤ upper bound. -/
theorem sandwich (c : ℕ → ℤ) : ∀ (L : List (Finset ℕ × ℕ)) (A : Finset ℤ),
    bnd c true L A ≤ (surv c L A).card ∧ ((surv c L A).card : ℤ) ≤ bnd c false L A := by
  intro L
  induction L with
  | nil =>
    intro A
    simp [bnd, surv]
  | cons e L ih =>
    obtain ⟨R, t⟩ := e
    intro A
    rw [surv_cons]
    have hb := count_bonf c R (surv c L A)
    simp only [cut_surv] at hb
    -- termwise comparison
    have term : ∀ (b : Bool), ∀ m ∈ range (lev b t + 1),
        (if b then
          (-1 : ℤ) ^ m * ∑ D ∈ R.powersetCard m, bnd c (if Even m then b else !b) L (cut c D A)
            ≤ (-1 : ℤ) ^ m * ∑ D ∈ R.powersetCard m, ((surv c L (cut c D A)).card : ℤ)
        else
          (-1 : ℤ) ^ m * ∑ D ∈ R.powersetCard m, ((surv c L (cut c D A)).card : ℤ)
            ≤ (-1 : ℤ) ^ m * ∑ D ∈ R.powersetCard m, bnd c (if Even m then b else !b) L
              (cut c D A)) := by
      intro b m _
      rcases Nat.even_or_odd m with hm | hm
      · rw [hm.neg_one_pow, if_pos hm]
        cases b
        · simp only [one_mul, Bool.false_eq_true, if_false]
          exact Finset.sum_le_sum (fun D _ => (ih _).2)
        · simp only [one_mul, if_true]
          exact Finset.sum_le_sum (fun D _ => (ih _).1)
      · have hne : ¬ Even m := Nat.not_even_iff_odd.2 hm
        rw [hm.neg_one_pow, if_neg hne]
        cases b
        · simp only [neg_one_mul, Bool.false_eq_true, if_false, Bool.not_false, neg_le_neg_iff]
          exact Finset.sum_le_sum (fun D _ => (ih _).1)
        · simp only [neg_one_mul, if_true, Bool.not_true, neg_le_neg_iff]
          exact Finset.sum_le_sum (fun D _ => (ih _).2)
    constructor
    · have h := hb (lev true t)
      have hodd : (-1 : ℤ) ^ (lev true t) = -1 := by
        simp [lev, pow_succ, pow_mul]
      rw [hodd] at h
      have hle := Finset.sum_le_sum (fun m hm => by
        have h' := term true m hm; rw [if_pos rfl] at h'; exact h')
      simp only [bnd]
      linarith
    · have h := hb (lev false t)
      have hev : (-1 : ℤ) ^ (lev false t) = 1 := by
        simp [lev, pow_succ, pow_mul]
      rw [hev] at h
      have hle := Finset.sum_le_sum (fun m hm => by
        have h' := term false m hm; rw [if_neg (by decide)] at h'; exact h')
      simp only [bnd]
      linarith


/-! ## Counting in residue classes -/

lemma count_mod (q : ℕ) (hq : 0 < q) (a : ℤ) (M : ℕ) :
    |(((Finset.Ico (0:ℤ) M).filter (fun i => (q:ℤ) ∣ i - a)).card : ℝ) - (M : ℝ) / q| ≤ 1 := by
  have hfil : (Finset.Ico (0:ℤ) M).filter (fun i => (q:ℤ) ∣ i - a) =
      (Finset.Ico (0:ℤ) M).filter (fun i => i ≡ a [ZMOD q]) := by
    apply Finset.filter_congr
    intro i _
    rw [Int.modEq_iff_dvd, dvd_sub_comm]
  set A : ℚ := (((M:ℤ) - a : ℤ) : ℚ) / (q:ℚ) with hA
  set B : ℚ := (((0:ℤ) - a : ℤ) : ℚ) / (q:ℚ) with hB
  have hqQ : (0:ℚ) < q := by exact_mod_cast hq
  have hAB : A - B = (M:ℚ) / q := by
    rw [hA, hB, ← sub_div]; push_cast; ring
  have hBA : B ≤ A := by
    have : (0:ℚ) ≤ M / q := by positivity
    linarith
  have hc : ⌈B⌉ ≤ ⌈A⌉ := Int.ceil_mono hBA
  have hcard : (((Finset.Ico (0:ℤ) M).filter (fun i => (q:ℤ) ∣ i - a)).card : ℤ) = ⌈A⌉ - ⌈B⌉ := by
    rw [hfil, Int.Ico_filter_modEq_card _ _ (by exact_mod_cast hq)]
    have eA : ((((M:ℕ):ℤ):ℚ) - (a:ℚ)) / (((q:ℕ):ℤ):ℚ) = A := by rw [hA]; push_cast; ring
    have eB : ((((0:ℤ)):ℚ) - (a:ℚ)) / (((q:ℕ):ℤ):ℚ) = B := by rw [hB]; push_cast; ring
    rw [eA, eB]
    exact max_eq_left (by linarith)
  have h1 := Int.le_ceil A
  have h2 := Int.ceil_lt_add_one A
  have h3 := Int.le_ceil B
  have h4 := Int.ceil_lt_add_one B
  have key : |(((⌈A⌉ - ⌈B⌉ : ℤ) : ℚ)) - (M : ℚ) / q| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  have hcR : (((Finset.Ico (0:ℤ) M).filter (fun i => (q:ℤ) ∣ i - a)).card : ℝ) =
      (((⌈A⌉ - ⌈B⌉ : ℤ) : ℚ) : ℝ) := by
    rw [← hcard]; push_cast; rfl
  rw [hcR]
  have : (M : ℝ) / q = (((M : ℚ) / q : ℚ) : ℝ) := by push_cast; rfl
  rw [this, ← Rat.cast_sub, ← Rat.cast_abs]
  exact_mod_cast key

lemma crt_exists (c : ℕ → ℤ) (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) :
    ∃ a : ℤ, ∀ p ∈ E, (p : ℤ) ∣ a - c p := by
  have hs : ∀ p ∈ E, (id p : ℕ) ≠ 0 := fun p hp => (hE p hp).ne_zero
  have pp : Set.Pairwise (E : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hE p hp) (hE q hq)).2 hpq
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p => (c p % (p : ℤ)).toNat) id E hs pp
  refine ⟨k, fun p hp => ?_⟩
  have h1 := (hk p hp).dvd
  simp only [id] at h1
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (hE p hp).pos
  have hnn : 0 ≤ c p % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  have h2 : ((c p % (p : ℤ)).toNat : ℤ) = c p % (p : ℤ) := Int.toNat_of_nonneg hnn
  rw [h2] at h1
  have h3 : (p : ℤ) ∣ c p - c p % (p : ℤ) := Int.dvd_self_sub_emod
  have := dvd_add h3 h1
  have e : c p - c p % (p:ℤ) + (c p % (p:ℤ) - (k:ℤ)) = -((k:ℤ) - c p) := by ring
  rw [e, dvd_neg] at this
  exact this

lemma cut_eq_filter (c : ℕ → ℤ) (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) (a : ℤ)
    (ha : ∀ p ∈ E, (p : ℤ) ∣ a - c p) (A : Finset ℤ) :
    cut c E A = A.filter (fun i => ((∏ p ∈ E, p : ℕ) : ℤ) ∣ i - a) := by
  apply Finset.filter_congr
  intro i _
  constructor
  · intro h
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hE p hp) (hE q hq)).2 hpq)
    · intro p hp
      have := dvd_sub (h p hp) (ha p hp)
      rwa [show i - c p - (a - c p) = i - a by ring] at this
  · intro h p hp
    have h1 : (p : ℤ) ∣ ((∏ p ∈ E, p : ℕ) : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem _ hp
    have := dvd_add (dvd_trans h1 h) (ha p hp)
    rwa [show i - a + (a - c p) = i - c p by ring] at this

lemma count_cut (c : ℕ → ℤ) (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) (M : ℕ) :
    |((cut c E (Finset.Ico (0:ℤ) M)).card : ℝ) - (M : ℝ) / ∏ p ∈ E, (p : ℝ)| ≤ 1 := by
  obtain ⟨a, ha⟩ := crt_exists c E hE
  rw [cut_eq_filter c E hE a ha]
  have hq : 0 < ∏ p ∈ E, p := Finset.prod_pos (fun p hp => (hE p hp).pos)
  have := count_mod (∏ p ∈ E, p) hq a M
  simp only [Nat.cast_prod] at this ⊢
  exact this

/-! ## Linear expansion of the sieve bound -/

/-- density recursion -/
noncomputable def dens : Bool → List (Finset ℕ × ℕ) → ℝ
  | _, [] => 1
  | b, (R, t) :: L => ∑ m ∈ range (lev b t + 1), (-1 : ℝ) ^ m *
        (esym R (fun p => 1 / (p : ℝ)) m * dens (if Even m then b else !b) L)

/-- error count -/
noncomputable def errc : List (Finset ℕ × ℕ) → ℝ
  | [] => 1
  | (R, t) :: L => (∑ m ∈ range (2 * t + 3), ((R.powersetCard m).card : ℝ)) * errc L

lemma errc_nonneg : ∀ L : List (Finset ℕ × ℕ), 0 ≤ errc L
  | [] => by simp [errc]
  | (R, t) :: L => by
    simp only [errc]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (errc_nonneg L)

lemma cut_cut (c : ℕ → ℤ) (D E : Finset ℕ) (A : Finset ℤ) :
    cut c D (cut c E A) = cut c (E ∪ D) A := by
  ext a
  simp only [cut, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun p hp => hp.elim (h2 p) (h3 p)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun p hp => h2 p (Or.inl hp)⟩, fun p hp => h2 p (Or.inr hp)⟩

theorem expand (c : ℕ → ℤ) (M : ℕ) : ∀ (L : List (Finset ℕ × ℕ)) (E : Finset ℕ),
    (∀ e ∈ L, ∀ p ∈ e.1, p.Prime) → (∀ p ∈ E, p.Prime) →
    L.Pairwise (fun e f => Disjoint e.1 f.1) → (∀ e ∈ L, Disjoint E e.1) →
    ∀ b, |(bnd c b L (cut c E (Finset.Ico (0:ℤ) M)) : ℝ) -
        M * dens b L / ∏ p ∈ E, (p : ℝ)| ≤ errc L := by
  intro L
  induction L with
  | nil =>
    intro E _ hE _ _ b
    simp only [bnd, dens, errc, mul_one]
    push_cast
    exact count_cut c E hE M
  | cons e L ih =>
    obtain ⟨R, t⟩ := e
    intro E hP hE hD hEL b
    have hPR : ∀ p ∈ R, p.Prime := hP (R, t) (List.mem_cons_self ..)
    have hP' : ∀ e ∈ L, ∀ p ∈ e.1, p.Prime := fun e he => hP e (List.mem_cons_of_mem _ he)
    rw [List.pairwise_cons] at hD
    obtain ⟨hRL, hD'⟩ := hD
    have hER : Disjoint E R := hEL (R, t) (List.mem_cons_self ..)
    have hEL' : ∀ e ∈ L, Disjoint E e.1 := fun e he => hEL e (List.mem_cons_of_mem _ he)
    have hQE : 0 < ∏ p ∈ E, (p : ℝ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hE p hp).pos)
    -- each term
    have hterm : ∀ m, ∀ D ∈ R.powersetCard m, ∀ b',
        |(bnd c b' L (cut c D (cut c E (Finset.Ico (0:ℤ) M))) : ℝ) -
          M * ((∏ p ∈ D, (1 / (p : ℝ))) * dens b' L) / ∏ p ∈ E, (p : ℝ)| ≤ errc L := by
      intro m D hD b'
      have hDR : D ⊆ R := (Finset.mem_powersetCard.1 hD).1
      rw [cut_cut]
      have hED : Disjoint E D := Finset.disjoint_of_subset_right hDR hER
      have h := ih (E ∪ D) hP' (fun p hp => (Finset.mem_union.1 hp).elim (hE p)
          (fun h => hPR p (hDR h))) hD'
        (fun e he => Finset.disjoint_union_left.2 ⟨hEL' e he,
          Finset.disjoint_of_subset_left hDR (hRL e he)⟩) b'
      have hprod : ∏ p ∈ E ∪ D, (p : ℝ) = (∏ p ∈ E, (p : ℝ)) * ∏ p ∈ D, (p : ℝ) :=
        Finset.prod_union hED
      have hQD : 0 < ∏ p ∈ D, (p : ℝ) :=
        Finset.prod_pos (fun p hp => by exact_mod_cast (hPR p (hDR hp)).pos)
      have hinv : ∏ p ∈ D, (1 / (p : ℝ)) = 1 / ∏ p ∈ D, (p : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
      rw [hprod] at h
      rw [hinv]
      have e1 : (M : ℝ) * ((1 / ∏ p ∈ D, (p : ℝ)) * dens b' L) / ∏ p ∈ E, (p : ℝ) =
          M * dens b' L / ((∏ p ∈ E, (p : ℝ)) * ∏ p ∈ D, (p : ℝ)) := by
        field_simp
      rw [e1]
      exact h
    -- assemble
    have hsplit : (bnd c b ((R, t) :: L) (cut c E (Finset.Ico (0:ℤ) M)) : ℝ) -
        M * dens b ((R, t) :: L) / ∏ p ∈ E, (p : ℝ) =
        ∑ m ∈ range (lev b t + 1), ∑ D ∈ R.powersetCard m, (-1 : ℝ) ^ m *
          ((bnd c (if Even m then b else !b) L (cut c D (cut c E (Finset.Ico (0:ℤ) M))) : ℝ) -
            M * ((∏ p ∈ D, (1 / (p : ℝ))) * dens (if Even m then b else !b) L) /
              ∏ p ∈ E, (p : ℝ)) := by
      simp only [bnd, dens, esym]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro D _
      ring
    rw [hsplit]
    calc |∑ m ∈ range (lev b t + 1), ∑ D ∈ R.powersetCard m, (-1 : ℝ) ^ m *
          ((bnd c (if Even m then b else !b) L (cut c D (cut c E (Finset.Ico (0:ℤ) M))) : ℝ) -
            M * ((∏ p ∈ D, (1 / (p : ℝ))) * dens (if Even m then b else !b) L) /
              ∏ p ∈ E, (p : ℝ))|
        ≤ ∑ m ∈ range (lev b t + 1), ((R.powersetCard m).card : ℝ) * errc L := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro m _
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_le_sum
          intro D hD
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hterm m D hD _
      _ ≤ ∑ m ∈ range (2 * t + 3), ((R.powersetCard m).card : ℝ) * errc L := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [Finset.mem_range] at hm ⊢
            cases b <;> simp [lev] at hm <;> omega
          · intro m _ _
            exact mul_nonneg (by positivity) (errc_nonneg L)
      _ = errc ((R, t) :: L) := by
          simp only [errc]
          rw [Finset.sum_mul]


/-! ## The main term -/

/-- `∑_{m ≤ r} e_m ≤ ∏ (1 + x)`. -/
lemma sum_esym_le_prod (R : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ R, 0 ≤ x p) :
    ∀ r, ∑ m ∈ range (r + 1), esym R x m ≤ ∏ p ∈ R, (1 + x p) := by
  induction R using Finset.induction_on with
  | empty =>
    intro r
    rw [Finset.sum_range_succ']
    simp [esym_empty_succ, esym_zero]
  | insert a R ha ih =>
    have hx' : ∀ p ∈ R, 0 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a R)
    have ih' := ih hx'
    intro r
    rw [Finset.prod_insert ha]
    cases r with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, esym_zero]
      have := ih' 0
      simp only [zero_add, Finset.sum_range_one, esym_zero] at this
      nlinarith
    | succ r =>
      rw [Finset.sum_range_succ', esym_zero]
      simp only [esym_insert_succ ha]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := ih' (r + 1)
      have h2 := ih' r
      rw [Finset.sum_range_succ', esym_zero] at h1
      have hpos : 0 ≤ ∏ p ∈ R, (1 + x p) := Finset.prod_nonneg (fun p hp => by linarith [hx' p hp])
      nlinarith [mul_le_mul_of_nonneg_left h2 hxa]

/-- product of `1 - 1/p` over a range -/
noncomputable def Pr (R : Finset ℕ) : ℝ := ∏ p ∈ R, (1 - 1 / (p : ℝ))

/-- product of `1 + 1/p` over a range -/
noncomputable def Hr (R : Finset ℕ) : ℝ := ∏ p ∈ R, (1 + 1 / (p : ℝ))

noncomputable def Wd : List (Finset ℕ × ℕ) → ℝ
  | [] => 1
  | (R, _) :: L => Pr R * Wd L

noncomputable def gam : List (Finset ℕ × ℕ) → ℝ
  | [] => 0
  | (R, t) :: L => (esym R (fun p => 1 / (p : ℝ)) (2 * t + 2) +
      esym R (fun p => 1 / (p : ℝ)) (2 * t + 3) + gam L * Hr R) / Pr R

lemma inv_mem {p : ℕ} (hp : p.Prime) : 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

lemma Pr_pos (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) : 0 < Pr R := by
  unfold Pr
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hR p hp).two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

lemma Hr_nonneg (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) : 0 ≤ Hr R := by
  unfold Hr
  apply Finset.prod_nonneg
  intro p hp
  linarith [(inv_mem (hR p hp)).1]

lemma Wd_nonneg : ∀ L : List (Finset ℕ × ℕ), (∀ e ∈ L, ∀ p ∈ e.1, p.Prime) → 0 ≤ Wd L
  | [] => fun _ => by simp [Wd]
  | (R, t) :: L => fun h => by
    simp only [Wd]
    exact mul_nonneg (Pr_pos R (h (R, t) (List.mem_cons_self ..))).le
      (Wd_nonneg L (fun e he => h e (List.mem_cons_of_mem _ he)))

lemma gam_nonneg : ∀ L : List (Finset ℕ × ℕ), (∀ e ∈ L, ∀ p ∈ e.1, p.Prime) → 0 ≤ gam L
  | [] => fun _ => by simp [gam]
  | (R, t) :: L => fun h => by
    simp only [gam]
    have hR : ∀ p ∈ R, p.Prime := h (R, t) (List.mem_cons_self ..)
    have hx : ∀ p ∈ R, 0 ≤ 1 / (p : ℝ) := fun p hp => (inv_mem (hR p hp)).1
    apply div_nonneg _ (Pr_pos R hR).le
    have := gam_nonneg L (fun e he => h e (List.mem_cons_of_mem _ he))
    have := Hr_nonneg R hR
    have := esym_nonneg R _ hx (2 * t + 2)
    have := esym_nonneg R _ hx (2 * t + 3)
    positivity

theorem dens_bounds : ∀ L : List (Finset ℕ × ℕ), (∀ e ∈ L, ∀ p ∈ e.1, p.Prime) →
    Wd L * (1 - gam L) ≤ dens true L ∧ dens false L ≤ Wd L * (1 + gam L)
  | [] => fun _ => by simp [Wd, gam, dens]
  | (R, t) :: L => fun h => by
    have hR : ∀ p ∈ R, p.Prime := h (R, t) (List.mem_cons_self ..)
    have hL : ∀ e ∈ L, ∀ p ∈ e.1, p.Prime := fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨ihl, ihu⟩ := dens_bounds L hL
    have hx0 : ∀ p ∈ R, 0 ≤ 1 / (p : ℝ) := fun p hp => (inv_mem (hR p hp)).1
    have hx1 : ∀ p ∈ R, 1 / (p : ℝ) ≤ 1 := fun p hp => (inv_mem (hR p hp)).2
    have hW := Wd_nonneg L hL
    have hg := gam_nonneg L hL
    have hP := Pr_pos R hR
    have hH := Hr_nonneg R hR
    set x : ℕ → ℝ := fun p => 1 / (p : ℝ) with hxdef
    have hesym := esym_nonneg R x hx0
    -- generic termwise bound
    have low : ∀ (b : Bool) (r : ℕ), (∀ m : ℕ, (if Even m then b else !b) = true → Even m) →
        (∀ m : ℕ, (if Even m then b else !b) = false → ¬ Even m) →
        Wd L * (trunc R x r - gam L * ∑ m ∈ range (r + 1), esym R x m) ≤
          ∑ m ∈ range (r + 1), (-1 : ℝ) ^ m * (esym R x m * dens (if Even m then b else !b) L) := by
      intro b r hT hF
      unfold trunc
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      rcases Nat.even_or_odd m with hm | hm
      · have hb : (if Even m then b else !b) = true := by
          cases hbv : (if Even m then b else !b)
          · exact absurd hm (hF m hbv)
          · rfl
        rw [hb, hm.neg_one_pow]
        nlinarith [mul_le_mul_of_nonneg_left ihl (hesym m)]
      · have hne : ¬ Even m := Nat.not_even_iff_odd.2 hm
        have hb : (if Even m then b else !b) = false := by
          cases hbv : (if Even m then b else !b)
          · rfl
          · exact absurd (hT m hbv) hne
        rw [hb, hm.neg_one_pow]
        nlinarith [mul_le_mul_of_nonneg_left ihu (hesym m)]
    have upp : ∀ (b : Bool) (r : ℕ), (∀ m : ℕ, (if Even m then b else !b) = false → Even m) →
        (∀ m : ℕ, (if Even m then b else !b) = true → ¬ Even m) →
        ∑ m ∈ range (r + 1), (-1 : ℝ) ^ m * (esym R x m * dens (if Even m then b else !b) L) ≤
          Wd L * (trunc R x r + gam L * ∑ m ∈ range (r + 1), esym R x m) := by
      intro b r hF hT
      unfold trunc
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      rcases Nat.even_or_odd m with hm | hm
      · have hb : (if Even m then b else !b) = false := by
          cases hbv : (if Even m then b else !b)
          · rfl
          · exact absurd hm (hT m hbv)
        rw [hb, hm.neg_one_pow]
        nlinarith [mul_le_mul_of_nonneg_left ihu (hesym m)]
      · have hne : ¬ Even m := Nat.not_even_iff_odd.2 hm
        have hb : (if Even m then b else !b) = true := by
          cases hbv : (if Even m then b else !b)
          · exact absurd (hF m hbv) hne
          · rfl
        rw [hb, hm.neg_one_pow]
        nlinarith [mul_le_mul_of_nonneg_left ihl (hesym m)]
    have hS1 := sum_esym_le_prod R x hx0 (2 * t + 1)
    have hS2 := sum_esym_le_prod R x hx0 (2 * t + 2)
    have hB1 := bonferroni R x hx0 hx1 (2 * t + 1)
    have hB2 := bonferroni R x hx0 hx1 (2 * t + 2)
    have hodd : (-1 : ℝ) ^ (2 * t + 1) = -1 := by simp [pow_succ, pow_mul]
    have hev : (-1 : ℝ) ^ (2 * t + 2) = 1 := by simp [pow_succ, pow_mul]
    rw [hodd] at hB1
    rw [hev, one_mul] at hB2
    have hPdef : ∏ p ∈ R, (1 - x p) = Pr R := rfl
    have hHdef : ∏ p ∈ R, (1 + x p) = Hr R := rfl
    rw [hPdef] at hB1 hB2
    rw [hHdef] at hS1 hS2
    have he3 := hesym (2 * t + 3)
    have he2 := hesym (2 * t + 2)
    constructor
    · have l1 := low true (2 * t + 1) (fun m h => by simpa using h) (fun m h => by simpa using h)
      simp only [dens, Wd, gam, lev, if_true]
      have hgS : gam L * ∑ m ∈ range (2 * t + 1 + 1), esym R x m ≤ gam L * Hr R :=
        mul_le_mul_of_nonneg_left hS1 hg
      have key : Pr R * Wd L * (1 - (esym R x (2 * t + 2) + esym R x (2 * t + 3) +
          gam L * Hr R) / Pr R) = Wd L * (Pr R - esym R x (2 * t + 2) -
          esym R x (2 * t + 3) - gam L * Hr R) := by
        field_simp
        ring
      rw [key]
      have : Wd L * (Pr R - esym R x (2 * t + 2) - esym R x (2 * t + 3) - gam L * Hr R) ≤
          Wd L * (trunc R x (2 * t + 1) - gam L * ∑ m ∈ range (2 * t + 1 + 1), esym R x m) := by
        apply mul_le_mul_of_nonneg_left _ hW
        linarith [hB1.1, hB1.2]
      linarith
    · have u1 := upp false (2 * t + 2) (fun m h => by simpa using h) (fun m h => by simpa using h)
      simp only [dens, Wd, gam, lev, Bool.false_eq_true, if_false]
      have hgS : gam L * ∑ m ∈ range (2 * t + 2 + 1), esym R x m ≤ gam L * Hr R :=
        mul_le_mul_of_nonneg_left hS2 hg
      have key : Pr R * Wd L * (1 + (esym R x (2 * t + 2) + esym R x (2 * t + 3) +
          gam L * Hr R) / Pr R) = Wd L * (Pr R + esym R x (2 * t + 2) +
          esym R x (2 * t + 3) + gam L * Hr R) := by
        field_simp
        ring
      rw [key]
      have : Wd L * (trunc R x (2 * t + 2) + gam L * ∑ m ∈ range (2 * t + 2 + 1), esym R x m) ≤
          Wd L * (Pr R + esym R x (2 * t + 2) + esym R x (2 * t + 3) + gam L * Hr R) := by
        apply mul_le_mul_of_nonneg_left _ hW
        linarith [hB2.1, hB2.2]
      linarith


/-! ## Rankin's trick and the size of the error factor `gam` -/

lemma esym_smul (R : Finset ℕ) (x : ℕ → ℝ) (lam : ℝ) (m : ℕ) :
    esym R (fun p => lam * x p) m = lam ^ m * esym R x m := by
  unfold esym
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hD).2]

lemma prod_one_add_le_exp (R : Finset ℕ) (y : ℕ → ℝ) (hy : ∀ p ∈ R, 0 ≤ y p) :
    ∏ p ∈ R, (1 + y p) ≤ Real.exp (∑ p ∈ R, y p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp; linarith [hy p hp]
  · intro p _; linarith [Real.add_one_le_exp (y p)]

/-- Rankin's trick: `λ^m e_m ≤ exp (λ ∑ x)`. -/
lemma rankin (R : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ R, 0 ≤ x p) (lam : ℝ) (hlam : 0 ≤ lam)
    (m : ℕ) : lam ^ m * esym R x m ≤ Real.exp (lam * ∑ p ∈ R, x p) := by
  rw [← esym_smul]
  have hy : ∀ p ∈ R, 0 ≤ lam * x p := fun p hp => mul_nonneg hlam (hx p hp)
  calc esym R (fun p => lam * x p) m
      ≤ ∑ k ∈ range (m + 1), esym R (fun p => lam * x p) k :=
        Finset.single_le_sum (f := fun k => esym R (fun p => lam * x p) k)
          (fun k _ => esym_nonneg R _ hy k) (Finset.self_mem_range_succ m)
    _ ≤ ∏ p ∈ R, (1 + lam * x p) := sum_esym_le_prod R _ hy m
    _ ≤ Real.exp (∑ p ∈ R, lam * x p) := prod_one_add_le_exp R _ hy
    _ = Real.exp (lam * ∑ p ∈ R, x p) := by rw [Finset.mul_sum]

/-- sum of reciprocals over a range -/
noncomputable def srec (R : Finset ℕ) : ℝ := ∑ p ∈ R, 1 / (p : ℝ)

lemma Hr_le (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) : Hr R ≤ Real.exp (srec R) :=
  prod_one_add_le_exp R _ (fun p hp => (inv_mem (hR p hp)).1)

lemma one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have he : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos : 0 < 1 + 2 * x := by linarith
  rw [Real.exp_neg]
  have : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [Real.exp_pos (2 * x)]

lemma Pr_ge (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) : Real.exp (-(2 * srec R)) ≤ Pr R := by
  unfold Pr srec
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p _; exact (Real.exp_pos _).le
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hR p hp).two_le
    apply one_sub_ge_exp (by positivity)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- truncation parameters grow along the list and every range has `srec ≤ σ`. -/
def TOK (σ : ℝ) : ℕ → List (Finset ℕ × ℕ) → Prop
  | _, [] => True
  | n, (R, t) :: L => n ≤ t ∧ srec R ≤ σ ∧ TOK σ (n + 1) L

theorem gam_le (σ lam : ℝ) (hlam : 1 ≤ lam)
    (hlam2 : 2 * Real.exp (3 * σ) ≤ lam ^ 2) :
    ∀ (L : List (Finset ℕ × ℕ)) (n : ℕ), (∀ e ∈ L, ∀ p ∈ e.1, p.Prime) → TOK σ n L →
      gam L * lam ^ (2 * n + 2) ≤ 2 * (2 * Real.exp (2 * σ) * Real.exp (lam * σ)) := by
  intro L
  induction L with
  | nil =>
    intro n _ _
    simp only [gam, zero_mul]
    positivity
  | cons e L ih =>
    obtain ⟨R, t⟩ := e
    intro n h hT
    obtain ⟨hnt, hsR, hT'⟩ := hT
    have hR : ∀ p ∈ R, p.Prime := h (R, t) (List.mem_cons_self ..)
    have hL : ∀ e ∈ L, ∀ p ∈ e.1, p.Prime := fun e he => h e (List.mem_cons_of_mem _ he)
    have ih' := ih (n + 1) hL hT'
    set κ := 2 * Real.exp (2 * σ) * Real.exp (lam * σ) with hκ
    have hx0 : ∀ p ∈ R, 0 ≤ 1 / (p : ℝ) := fun p hp => (inv_mem (hR p hp)).1
    have hP := Pr_pos R hR
    have hPge := Pr_ge R hR
    have hH := Hr_le R hR
    have hH0 := Hr_nonneg R hR
    have hg0 := gam_nonneg L hL
    have hlam0 : 0 < lam := by linarith
    -- the two truncation errors
    have hexp : Real.exp (lam * srec R) ≤ Real.exp (lam * σ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsR hlam0.le)
    have r1 := rankin R _ hx0 lam hlam0.le (2 * t + 2)
    have r2 := rankin R _ hx0 lam hlam0.le (2 * t + 3)
    have hpow1 : lam ^ (2 * n + 2) ≤ lam ^ (2 * t + 2) := pow_le_pow_right₀ hlam (by omega)
    have hpow2 : lam ^ (2 * n + 2) ≤ lam ^ (2 * t + 3) := pow_le_pow_right₀ hlam (by omega)
    have he1 := esym_nonneg R _ hx0 (2 * t + 2)
    have he2 := esym_nonneg R _ hx0 (2 * t + 3)
    have b1 : esym R (fun p => 1 / (p : ℝ)) (2 * t + 2) * lam ^ (2 * n + 2) ≤
        Real.exp (lam * σ) := by
      calc _ ≤ esym R (fun p => 1 / (p : ℝ)) (2 * t + 2) * lam ^ (2 * t + 2) :=
            mul_le_mul_of_nonneg_left hpow1 he1
        _ = lam ^ (2 * t + 2) * esym R (fun p => 1 / (p : ℝ)) (2 * t + 2) := by ring
        _ ≤ _ := r1.trans (by unfold srec at hexp; exact hexp)
    have b2 : esym R (fun p => 1 / (p : ℝ)) (2 * t + 3) * lam ^ (2 * n + 2) ≤
        Real.exp (lam * σ) := by
      calc _ ≤ esym R (fun p => 1 / (p : ℝ)) (2 * t + 3) * lam ^ (2 * t + 3) :=
            mul_le_mul_of_nonneg_left hpow2 he2
        _ = lam ^ (2 * t + 3) * esym R (fun p => 1 / (p : ℝ)) (2 * t + 3) := by ring
        _ ≤ _ := r2.trans (by unfold srec at hexp; exact hexp)
    -- the inherited error
    have hlamsq : lam ^ (2 * (n + 1) + 2) = lam ^ (2 * n + 2) * lam ^ 2 := by
      rw [← pow_add]; ring_nf
    have b3 : gam L * Hr R * lam ^ (2 * n + 2) * lam ^ 2 ≤ 2 * κ * Real.exp σ := by
      calc gam L * Hr R * lam ^ (2 * n + 2) * lam ^ 2
          = (gam L * lam ^ (2 * (n + 1) + 2)) * Hr R := by rw [hlamsq]; ring
        _ ≤ 2 * κ * Real.exp σ := by
          apply mul_le_mul ih' (hH.trans (Real.exp_le_exp.2 hsR)) hH0 (by positivity)
    -- assemble
    have hPinv : 1 / Pr R ≤ Real.exp (2 * σ) := by
      rw [div_le_iff₀ hP]
      have : Real.exp (2 * σ) * Real.exp (-(2 * srec R)) ≥ 1 := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        unfold srec at hsR ⊢
        linarith
      nlinarith [Real.exp_pos (2 * σ)]
    simp only [gam]
    have hlam2pos : 0 < lam ^ 2 := by positivity
    have hκ0 : 0 ≤ κ := by positivity
    have hEP : Real.exp (2 * σ) * Pr R ≥ 1 := by
      have := mul_le_mul_of_nonneg_left hPge (Real.exp_pos (2 * σ)).le
      rw [← Real.exp_add] at this
      have h1 : Real.exp (2 * σ + -(2 * srec R)) ≥ 1 := by
        apply Real.one_le_exp; unfold srec at hsR ⊢; linarith
      linarith
    have hk : 2 * Real.exp (lam * σ) ≤ κ * Pr R := by
      rw [hκ]
      nlinarith [Real.exp_pos (lam * σ)]
    have b3' : gam L * Hr R * lam ^ (2 * n + 2) ≤ κ * Pr R := by
      have h5 : 2 * κ * Real.exp σ ≤ κ * Pr R * lam ^ 2 := by
        have h6 : Real.exp σ * (Real.exp (2 * σ) * Pr R) ≥ Real.exp σ :=
          le_mul_of_one_le_right (Real.exp_pos σ).le hEP
        have h7 : Real.exp σ * Real.exp (2 * σ) = Real.exp (3 * σ) := by
          rw [← Real.exp_add]; ring_nf
        have h8 : 2 * Real.exp (3 * σ) * Pr R ≤ lam ^ 2 * Pr R :=
          mul_le_mul_of_nonneg_right hlam2 hP.le
        have h9 : Real.exp σ ≤ Real.exp (3 * σ) * Pr R := by
          calc Real.exp σ ≤ Real.exp σ * (Real.exp (2 * σ) * Pr R) := h6
            _ = (Real.exp σ * Real.exp (2 * σ)) * Pr R := by ring
            _ = Real.exp (3 * σ) * Pr R := by rw [h7]
        have h10 : 2 * Real.exp σ ≤ lam ^ 2 * Pr R := by linarith
        calc 2 * κ * Real.exp σ = κ * (2 * Real.exp σ) := by ring
          _ ≤ κ * (lam ^ 2 * Pr R) := mul_le_mul_of_nonneg_left h10 hκ0
          _ = κ * Pr R * lam ^ 2 := by ring
      have : gam L * Hr R * lam ^ (2 * n + 2) * lam ^ 2 ≤ κ * Pr R * lam ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hlam2pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hP]
    nlinarith


/-! ## Chebyshev-type bounds for sums of prime reciprocals -/

lemma block_card (i : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 2 ^ i ≤ p ∧ p < 2 ^ (i + 1)) : i * T.card ≤ 2 ^ (i + 2) := by
  have h1 : (2 ^ i) ^ T.card ≤ ∏ p ∈ T, p :=
    Finset.pow_card_le_prod T id (2 ^ i) (fun p hp => (hT p hp).2.1)
  have h2 : ∏ p ∈ T, p ≤ primorial (2 ^ (i + 1)) := by
    apply Nat.le_of_dvd (primorial_pos _)
    unfold primorial
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := (hT p hp).2.2; omega, (hT p hp).1⟩
  have h3 := primorial_le_four_pow (2 ^ (i + 1))
  have h4 : 2 ^ (i * T.card) ≤ 2 ^ (2 ^ (i + 2)) := by
    calc 2 ^ (i * T.card) = (2 ^ i) ^ T.card := by rw [pow_mul]
      _ ≤ 4 ^ (2 ^ (i + 1)) := h1.trans (h2.trans h3)
      _ = 2 ^ (2 ^ (i + 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        rw [pow_succ 2 (i + 1)]
        ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h4

lemma block_sum (i : ℕ) (hi : 1 ≤ i) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 2 ^ i ≤ p ∧ p < 2 ^ (i + 1)) :
    ∑ p ∈ T, 1 / (p : ℝ) ≤ 4 / i := by
  have hc := block_card i T hT
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  calc ∑ p ∈ T, 1 / (p : ℝ) ≤ ∑ _p ∈ T, 1 / (2 ^ i : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (hT p hp).2.1
    _ = T.card / 2 ^ i := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / i := by
        rw [div_le_div_iff₀ (by positivity) hi']
        have : ((i * T.card : ℕ) : ℝ) ≤ ((2 ^ (i + 2) : ℕ) : ℝ) := by exact_mod_cast hc
        push_cast at this
        rw [pow_add] at this
        nlinarith

lemma block_sum_le_one (i : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 2 ^ i ≤ p ∧ p < 2 ^ (i + 1)) :
    ∑ p ∈ T, 1 / (p : ℝ) ≤ 1 := by
  have hsub : T ⊆ Finset.Ico (2 ^ i) (2 ^ (i + 1)) := by
    intro p hp
    simp only [Finset.mem_Ico]
    exact ⟨(hT p hp).2.1, (hT p hp).2.2⟩
  have hc : T.card ≤ 2 ^ i := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico, pow_succ] at this
    omega
  calc ∑ p ∈ T, 1 / (p : ℝ) ≤ ∑ _p ∈ T, 1 / (2 ^ i : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (hT p hp).2.1
    _ = T.card / 2 ^ i := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hc

lemma srec_le_blocks (R : Finset ℕ) (a b : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ 2 ^ a ≤ p ∧ p < 2 ^ b) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Finset.Ico a b, ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ 2 ^ i ≤ p ∧ p < 2 ^ (i + 1)) → ∑ p ∈ T, 1 / (p : ℝ) ≤ f i) :
    srec R ≤ ∑ i ∈ Finset.Ico a b, f i := by
  unfold srec
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 p) (t := Finset.Ico a b)]
  · apply Finset.sum_le_sum
    intro i hi
    apply hf i hi
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpR, hlog⟩ := hp
    obtain ⟨hpr, _, _⟩ := hR p hpR
    have hp0 : p ≠ 0 := hpr.ne_zero
    refine ⟨hpr, ?_, ?_⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 hp0
    · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) p
  · intro p hp
    obtain ⟨hpr, h1, h2⟩ := hR p hp
    simp only [Finset.mem_Ico]
    exact ⟨Nat.le_log_of_pow_le (by norm_num) h1, Nat.log_lt_of_lt_pow hpr.ne_zero h2⟩

/-- the first range `[1, 2^16)` -/
lemma srec_first (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ 2 ^ 0 ≤ p ∧ p < 2 ^ 16) :
    srec R ≤ 16 := by
  have := srec_le_blocks R 0 16 hR (fun _ => 1) (fun i _ T hT => block_sum_le_one i T hT)
  simpa using this

/-- a doubling range `[2^a, 2^(2a))` -/
lemma srec_double (R : Finset ℕ) (a : ℕ) (ha : 1 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ 2 ^ a ≤ p ∧ p < 2 ^ (2 * a)) : srec R ≤ 4 := by
  have := srec_le_blocks R a (2 * a) hR (fun _ => 4 / a) (fun i hi T hT => by
    simp only [Finset.mem_Ico] at hi
    have hi1 : 1 ≤ i := le_trans ha hi.1
    refine (block_sum i hi1 T hT).trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast ha)
    exact_mod_cast hi.1)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
  have e : ((2 * a - a : ℕ) : ℝ) = a := by
    rw [show 2 * a - a = a by omega]
  rw [e] at this
  rwa [mul_div_cancel₀ _ ha'.ne'] at this


/-! ## The concrete ranges -/

/-- the ranges are `[2^(bb (j-1)), 2^(bb j))` -/
def bb : ℕ → ℕ
  | 0 => 0
  | j + 1 => 16 * 2 ^ j

lemma bb_succ_succ (j : ℕ) : bb (j + 2) = 2 * bb (j + 1) := by
  simp only [bb]; ring

lemma bb_mono : Monotone bb := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [bb]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [bb]
    have : 2 ^ i' ≤ 2 ^ j' := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

def rng (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter (fun p => 2 ^ bb (j - 1) ≤ p ∧ p < 2 ^ bb j)

def mkL (S : Finset ℕ) : ℕ → ℕ → List (Finset ℕ × ℕ)
  | _, 0 => []
  | n, j + 1 => (rng S (j + 1), n) :: mkL S (n + 1) j

lemma mkL_mem (S : Finset ℕ) : ∀ (J n : ℕ) (e : Finset ℕ × ℕ), e ∈ mkL S n J →
    ∃ j, 1 ≤ j ∧ j ≤ J ∧ e.1 = rng S j := by
  intro J
  induction J with
  | zero => intro n e he; simp [mkL] at he
  | succ J ih =>
    intro n e he
    simp only [mkL, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨J + 1, by omega, le_rfl, rfl⟩
    · obtain ⟨j, h1, h2, h3⟩ := ih (n + 1) e he
      exact ⟨j, h1, by omega, h3⟩

lemma mkL_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (J n : ℕ) :
    ∀ e ∈ mkL S n J, ∀ p ∈ e.1, p.Prime := by
  intro e he p hp
  obtain ⟨j, _, _, h3⟩ := mkL_mem S J n e he
  rw [h3] at hp
  exact hS p (Finset.mem_filter.1 hp).1

lemma mkL_pairwise (S : Finset ℕ) : ∀ (J n : ℕ),
    (mkL S n J).Pairwise (fun e f => Disjoint e.1 f.1) := by
  intro J
  induction J with
  | zero => intro n; simp [mkL]
  | succ J ih =>
    intro n
    simp only [mkL, List.pairwise_cons]
    refine ⟨?_, ih (n + 1)⟩
    intro f hf
    obtain ⟨j, _, hjJ, h3⟩ := mkL_mem S J (n + 1) f hf
    rw [h3]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [rng, Finset.mem_filter] at hp hp'
    have h1 : 2 ^ bb j ≤ 2 ^ bb (J + 1 - 1) :=
      Nat.pow_le_pow_right (by norm_num) (bb_mono (by omega))
    omega

lemma mkL_TOK (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∀ (J n : ℕ), TOK 16 n (mkL S n J) := by
  intro J
  induction J with
  | zero => intro n; simp [mkL, TOK]
  | succ J ih =>
    intro n
    refine ⟨le_rfl, ?_, ih (n + 1)⟩
    rcases J with _ | J
    · apply srec_first
      intro p hp
      rw [rng, Finset.mem_filter] at hp
      have e1 : bb (0 + 1 - 1) = 0 := rfl
      have e2 : bb (0 + 1) = 16 := by simp [bb]
      rw [e1, e2] at hp
      exact ⟨hS p hp.1, hp.2.1, hp.2.2⟩
    · have := srec_double (rng S (J + 2)) (bb (J + 1))
        (by simp only [bb]; have := Nat.one_le_two_pow (n := J); omega) (by
        intro p hp
        simp only [rng, Finset.mem_filter] at hp
        refine ⟨hS p hp.1, by simpa using hp.2.1, ?_⟩
        rw [← bb_succ_succ]; exact hp.2.2)
      linarith

lemma mkL_forall (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Q : ℕ → Prop) : ∀ (J n : ℕ),
    (∀ e ∈ mkL S n J, ∀ p ∈ e.1, Q p) ↔ (∀ p ∈ S, p < 2 ^ bb J → Q p) := by
  intro J
  induction J with
  | zero =>
    intro n
    simp only [mkL, List.not_mem_nil, false_imp_iff, imp_true_iff, true_iff, bb, pow_zero]
    intro p hp h
    exact absurd h (by have := (hS p hp).two_le; omega)
  | succ J ih =>
    intro n
    simp only [mkL, List.forall_mem_cons]
    rw [ih (n + 1)]
    constructor
    · rintro ⟨h1, h2⟩ p hp hlt
      by_cases hJ : p < 2 ^ bb J
      · exact h2 p hp hJ
      · apply h1 p
        simp only [rng, Finset.mem_filter]
        exact ⟨hp, by simpa using (not_lt.1 hJ), hlt⟩
    · rintro h
      refine ⟨fun p hp => ?_, fun p hp hlt => h p hp (lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by norm_num) (bb_mono (by omega))))⟩
      simp only [rng, Finset.mem_filter] at hp
      exact h p hp.1 hp.2.2

lemma sum_choose_le (N T : ℕ) : ∑ m ∈ range (T + 1), N.choose m ≤ (N + 1) ^ T := by
  rw [add_pow]
  apply Finset.sum_le_sum
  intro m hm
  simp only [one_pow, mul_one]
  have h1 := Nat.choose_le_pow N m
  have h2 : 1 ≤ T.choose m := Nat.choose_pos (by simp at hm; omega)
  calc N.choose m ≤ N ^ m := h1
    _ ≤ N ^ m * T.choose m := Nat.le_mul_of_pos_right _ h2

lemma rng_card (S : Finset ℕ) (j : ℕ) : (rng S j).card + 1 ≤ 2 ^ bb j := by
  have hsub : rng S j ⊆ Finset.Ico 1 (2 ^ bb j) := by
    intro p hp
    simp only [rng, Finset.mem_filter] at hp
    simp only [Finset.mem_Ico]
    exact ⟨le_trans (Nat.one_le_two_pow) hp.2.1, hp.2.2⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  have : 1 ≤ 2 ^ bb j := Nat.one_le_two_pow
  omega

lemma mkL_errc (S : Finset ℕ) : ∀ (J n : ℕ),
    errc (mkL S n J) ≤ (2 : ℝ) ^ (bb J * (4 * n + 8)) := by
  intro J
  induction J with
  | zero => intro n; simp [mkL, errc, bb]
  | succ J ih =>
    intro n
    simp only [mkL, errc]
    have h1 : (∑ m ∈ range (2 * n + 3), ((rng S (J + 1)).powersetCard m).card : ℝ) ≤
        (2 : ℝ) ^ (bb (J + 1) * (2 * n + 2)) := by
      have := sum_choose_le (rng S (J + 1)).card (2 * n + 2)
      simp only [Finset.card_powersetCard]
      have h2 : (((rng S (J + 1)).card + 1) ^ (2 * n + 2) : ℕ) ≤ (2 ^ bb (J + 1)) ^ (2 * n + 2) :=
        Nat.pow_le_pow_left (rng_card S (J + 1)) _
      rw [← pow_mul] at h2
      exact_mod_cast this.trans h2
    have h3 := ih (n + 1)
    have h0 : 0 ≤ errc (mkL S (n + 1) J) := errc_nonneg _
    calc (∑ m ∈ range (2 * n + 3), ((rng S (J + 1)).powersetCard m).card : ℝ) *
          errc (mkL S (n + 1) J)
        ≤ (2 : ℝ) ^ (bb (J + 1) * (2 * n + 2)) * (2 : ℝ) ^ (bb J * (4 * (n + 1) + 8)) :=
          mul_le_mul h1 h3 h0 (by positivity)
      _ = (2 : ℝ) ^ (bb (J + 1) * (2 * n + 2) + bb J * (4 * (n + 1) + 8)) := by rw [pow_add]
      _ ≤ (2 : ℝ) ^ (bb (J + 1) * (4 * n + 8)) := by
          apply pow_le_pow_right₀ (by norm_num)
          rcases J with _ | J
          · simp only [bb, pow_zero, mul_one, zero_mul, add_zero]; omega
          · rw [bb_succ_succ]; ring_nf; omega

lemma mkL_Wd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∀ (J n : ℕ),
    Real.exp (-(32 * J)) ≤ Wd (mkL S n J) := by
  intro J
  induction J with
  | zero => intro n; simp [mkL, Wd]
  | succ J ih =>
    intro n
    simp only [mkL, Wd]
    have hT := mkL_TOK S hS (J + 1) n
    simp only [mkL, TOK] at hT
    have hR : ∀ p ∈ rng S (J + 1), p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
    have h1 : Real.exp (-32) ≤ Pr (rng S (J + 1)) :=
      le_trans (Real.exp_le_exp.2 (by linarith [hT.2.1])) (Pr_ge _ hR)
    have h2 := ih (n + 1)
    calc Real.exp (-(32 * ((J + 1 : ℕ) : ℝ))) = Real.exp (-32) * Real.exp (-(32 * (J : ℝ))) := by
          rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Pr (rng S (J + 1)) * Wd (mkL S (n + 1) J) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Pr_pos _ hR).le


/-! ## Numerical facts -/

/-- base truncation parameter -/
def n0 : ℕ := 10 ^ 12

/-- `yy J = 2^(bb J / 2)` -/
def yy (J : ℕ) : ℕ := 2 ^ (8 * 2 ^ (J - 1))

lemma two_pow_bb (J : ℕ) (hJ : 1 ≤ J) : 2 ^ bb J = yy J ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  simp only [bb, yy, Nat.add_sub_cancel]
  rw [← pow_mul]; congr 1; ring

lemma yy_succ (j : ℕ) (hj : 1 ≤ j) : yy (j + 1) = yy j ^ 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [yy, Nat.add_sub_cancel]
  rw [← pow_mul]; congr 1
  rw [pow_succ]; ring

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have := Real.exp_one_lt_d9; norm_num at this; linarith

lemma exp_nat_le_three_pow (n : ℕ) : Real.exp n ≤ (3 : ℝ) ^ n := by
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_three.le n

lemma exp_le_yy (J : ℕ) (hJ : 7 ≤ J) : Real.exp (32 * J) ≤ yy J := by
  have h1 : 8 * J ≤ 2 ^ (J - 1) := by
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h8 : 8 ≤ 2 ^ (n - 1) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
      omega
  have h2 : Real.exp (32 * J) ≤ (3 : ℝ) ^ (32 * J) := by
    have := exp_nat_le_three_pow (32 * J)
    push_cast at this
    exact this
  have h3 : (3 : ℝ) ^ (32 * J) ≤ (2 : ℝ) ^ (64 * J) := by
    rw [pow_mul, pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have h4 : (2 : ℝ) ^ (64 * J) ≤ yy J := by
    unfold yy
    push_cast
    apply pow_le_pow_right₀ (by norm_num)
    omega
  linarith

lemma gam_half (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (J : ℕ) : gam (mkL S n0 J) ≤ 1 / 2 := by
  set lam := Real.exp 25 with hlam
  have hlam1 : 1 ≤ lam := Real.one_le_exp (by norm_num)
  have hlam2 : 2 * Real.exp (3 * 16) ≤ lam ^ 2 := by
    rw [hlam, ← Real.exp_nat_mul]
    have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc 2 * Real.exp (3 * 16) ≤ Real.exp 2 * Real.exp (3 * 16) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp ((2 : ℕ) * 25) := by rw [← Real.exp_add]; norm_num
  have h := gam_le 16 lam hlam1 hlam2 (mkL S n0 J) n0 (mkL_primes S hS J n0) (mkL_TOK S hS J n0)
  have hpow : lam ^ (2 * n0 + 2) = Real.exp (((2 * n0 + 2 : ℕ) : ℝ) * 25) := by
    rw [hlam, Real.exp_nat_mul]
  have hbig : 2 * (2 * Real.exp (2 * 16) * Real.exp (lam * 16)) ≤ (1 / 2) * lam ^ (2 * n0 + 2) := by
    rw [hpow]
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    have hl : lam ≤ (3 : ℝ) ^ 25 := by
      have := exp_nat_le_three_pow 25
      push_cast at this
      rw [hlam]; exact this
    have hn0 : (35 : ℝ) + 16 * 3 ^ 25 ≤ ((2 * n0 + 2 : ℕ) : ℝ) * 25 := by
      simp only [n0]; push_cast; norm_num
    calc 2 * (2 * Real.exp (2 * 16) * Real.exp (lam * 16))
        = (1 / 2) * (8 * Real.exp (2 * 16) * Real.exp (lam * 16)) := by ring
      _ ≤ (1 / 2) * (Real.exp 3 * Real.exp (2 * 16) * Real.exp (lam * 16)) := by
          gcongr
      _ = (1 / 2) * Real.exp (3 + 2 * 16 + lam * 16) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ (1 / 2) * Real.exp (((2 * n0 + 2 : ℕ) : ℝ) * 25) := by
          gcongr
          nlinarith
  have hpos : 0 < lam ^ (2 * n0 + 2) := by positivity
  have := h.trans hbig
  nlinarith


/-! ## The core sieve estimate -/

lemma cut_empty (c : ℕ → ℤ) (A : Finset ℤ) : cut c ∅ A = A := by
  simp [cut]

lemma count_one (c : ℕ → ℤ) (p : ℕ) (hp : p.Prime) (M : ℕ) :
    ((cut c {p} (Finset.Ico (0:ℤ) M)).card : ℝ) ≤ M / p + 1 := by
  have := count_cut c {p} (by simpa using hp) M
  rw [Finset.prod_singleton] at this
  linarith [(abs_le.1 this).2]

lemma avoid_split (c : ℕ → ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (J n : ℕ)
    (A : Finset ℤ) :
    ((surv c (mkL S n J) A).card : ℝ) ≤ (avoid c S A).card +
      ∑ p ∈ S.filter (fun p => 2 ^ bb J ≤ p), ((cut c {p} A).card : ℝ) := by
  have hsurv : surv c (mkL S n J) A =
      A.filter (fun a => ∀ p ∈ S, p < 2 ^ bb J → ¬ (p : ℤ) ∣ a - c p) := by
    unfold surv
    apply Finset.filter_congr
    intro a _
    exact mkL_forall S hS (fun p => ¬ (p : ℤ) ∣ a - c p) J n
  have hsub : surv c (mkL S n J) A ⊆ avoid c S A ∪
      (S.filter (fun p => 2 ^ bb J ≤ p)).biUnion (fun p => cut c {p} A) := by
    intro a ha
    rw [hsurv, Finset.mem_filter] at ha
    by_cases h : ∀ p ∈ S, ¬ (p : ℤ) ∣ a - c p
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha.1, h⟩)
    · simp only [not_forall, not_not] at h
      obtain ⟨p, hpS, hpd⟩ := h
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.2 ⟨hpS, ?_⟩, ?_⟩
      · by_contra hlt
        exact ha.2 p hpS (lt_of_not_ge hlt) hpd
      · simp [cut, ha.1, hpd]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (avoid c S A)
    ((S.filter (fun p => 2 ^ bb J ≤ p)).biUnion (fun p => cut c {p} A))
  have h3 := Finset.card_biUnion_le (s := S.filter (fun p => 2 ^ bb J ≤ p))
    (t := fun p => cut c {p} A)
  have : (surv c (mkL S n J) A).card ≤ (avoid c S A).card +
      ∑ p ∈ S.filter (fun p => 2 ^ bb J ≤ p), (cut c {p} A).card := by omega
  exact_mod_cast this

lemma exists_J (k : ℕ) : ∃ J, 7 ≤ J ∧ 4 * (k + 1) ≤ yy J ∧ yy J ≤ yy 7 * 16 * (k + 1) ^ 2 := by
  have hex : ∃ j, 7 ≤ j ∧ 4 * (k + 1) ≤ yy j := by
    refine ⟨7 + 4 * (k + 1), by omega, ?_⟩
    have h1 : 7 + 4 * (k + 1) - 1 < 2 ^ (7 + 4 * (k + 1) - 1) := Nat.lt_two_pow_self
    have h2 : 7 + 4 * (k + 1) < 2 ^ (7 + 4 * (k + 1)) := Nat.lt_two_pow_self
    have h3 : 2 ^ (7 + 4 * (k + 1)) ≤ yy (7 + 4 * (k + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  have hJ7 := (Nat.find_spec hex).1
  have hy7 : 1 ≤ yy 7 := by unfold yy; exact Nat.one_le_two_pow
  have h16 : 16 ≤ yy 7 * 16 := Nat.le_mul_of_pos_left 16 hy7
  rcases Nat.lt_or_ge 7 (Nat.find hex) with hlt | hle
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hlt2 : yy (Nat.find hex - 1) < 4 * (k + 1) := by
      by_contra hcon
      exact hmin ⟨by omega, by omega⟩
    have hy : yy (Nat.find hex) = yy (Nat.find hex - 1) ^ 2 := by
      have := yy_succ (Nat.find hex - 1) (by omega)
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    rw [hy]
    have h5 : yy (Nat.find hex - 1) ^ 2 ≤ (4 * (k + 1)) ^ 2 := Nat.pow_le_pow_left hlt2.le 2
    have h7 : 16 * (k + 1) ^ 2 ≤ yy 7 * 16 * (k + 1) ^ 2 := Nat.mul_le_mul_right _ h16
    calc yy (Nat.find hex - 1) ^ 2 ≤ (4 * (k + 1)) ^ 2 := h5
      _ = 16 * (k + 1) ^ 2 := by ring
      _ ≤ _ := h7
  · have hJ : Nat.find hex = 7 := le_antisymm hle hJ7
    rw [hJ]
    have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc yy 7 ≤ yy 7 * 16 := Nat.le_mul_of_pos_right _ (by norm_num)
      _ ≤ yy 7 * 16 * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ this

theorem core (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℤ) (M : ℕ)
    (hM : 8 * (yy 7 * 16 * (S.card + 1) ^ 2) ^ (8 * n0 + 17) ≤ M) :
    2 ≤ (avoid c S (Finset.Ico (0:ℤ) M)).card := by
  obtain ⟨k, hk⟩ : ∃ k, k = S.card := ⟨_, rfl⟩
  rw [← hk] at hM
  obtain ⟨J, hJ7, hJy, hyyle⟩ := exists_J k
  -- the list of ranges
  have hLP := mkL_primes S hS J n0
  have hLD := mkL_pairwise S J n0
  have hgam : gam (mkL S n0 J) ≤ 1 / 2 := gam_half S hS J
  have hdens := (dens_bounds (mkL S n0 J) hLP).1
  have hWd := mkL_Wd S hS J n0
  have herrc := mkL_errc S J n0
  have hexp := expand c M (mkL S n0 J) ∅ hLP (by simp) hLD (by simp) true
  rw [cut_empty, Finset.prod_empty, div_one] at hexp
  have hsand := (sandwich c (mkL S n0 J) (Finset.Ico (0:ℤ) M)).1
  have hsplit := avoid_split c S hS J n0 (Finset.Ico (0:ℤ) M)
  -- numbers
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (yy J : ℝ) := ⟨_, rfl⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hy4 : 4 * ((k : ℝ) + 1) ≤ y := by rw [hy]; exact_mod_cast hJy
  have hypos : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hz : ((2 : ℝ) ^ bb J) = y ^ 2 := by
    rw [hy]; exact_mod_cast two_pow_bb J (by omega)
  have hWy : 1 / y ≤ Wd (mkL S n0 J) := by
    have h1 := exp_le_yy J hJ7
    rw [← hy] at h1
    have h2 : Real.exp (-(32 * (J : ℝ))) = 1 / Real.exp (32 * J) := by
      rw [Real.exp_neg, one_div]
    rw [h2] at hWd
    calc 1 / y ≤ 1 / Real.exp (32 * J) := one_div_le_one_div_of_le (Real.exp_pos _) h1
      _ ≤ Wd (mkL S n0 J) := hWd
  have hinvy : 0 < 1 / y := one_div_pos.2 hypos
  have hW0 : 0 ≤ Wd (mkL S n0 J) := le_trans hinvy.le hWy
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 8 * n0 + 16 := ⟨_, rfl⟩
  have herr : errc (mkL S n0 J) ≤ y ^ E := by
    calc errc (mkL S n0 J) ≤ (2 : ℝ) ^ (bb J * (4 * n0 + 8)) := herrc
      _ = ((2 : ℝ) ^ bb J) ^ (4 * n0 + 8) := by rw [pow_mul]
      _ = y ^ E := by rw [hz, ← pow_mul, hE]; ring_nf
  have hMy : 8 * (y ^ E * y) ≤ (M : ℝ) := by
    have h1 : yy J ^ (8 * n0 + 17) ≤ (yy 7 * 16 * (k + 1) ^ 2) ^ (8 * n0 + 17) :=
      Nat.pow_le_pow_left hyyle _
    have h2 : 8 * yy J ^ (8 * n0 + 17) ≤ M := le_trans (Nat.mul_le_mul_left 8 h1) hM
    have h3 : (8 : ℝ) * (yy J : ℝ) ^ (8 * n0 + 17) ≤ M := by exact_mod_cast h2
    rw [← hy] at h3
    rw [← pow_succ, hE]
    exact h3
  clear hM hyyle
  have hyE : y ≤ y ^ E := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ E := pow_le_pow_right₀ hy1 (by omega)
  have hyEpos : 0 < y ^ E := pow_pos hypos E
  -- large primes
  have hlarge : ∑ p ∈ S.filter (fun p => 2 ^ bb J ≤ p),
      ((cut c {p} (Finset.Ico (0:ℤ) M)).card : ℝ) ≤ k * ((M : ℝ) / y ^ 2 + 1) := by
    have hy2 : 0 < y ^ 2 := by positivity
    calc ∑ p ∈ S.filter (fun p => 2 ^ bb J ≤ p), ((cut c {p} (Finset.Ico (0:ℤ) M)).card : ℝ)
        ≤ ∑ p ∈ S.filter (fun p => 2 ^ bb J ≤ p), ((M : ℝ) / y ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          refine (count_one c p (hS p hp.1) M).trans ?_
          have hpz : y ^ 2 ≤ (p : ℝ) := by rw [← hz]; exact_mod_cast hp.2
          have : (M : ℝ) / p ≤ M / y ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) hy2 hpz
          linarith
      _ = ((S.filter (fun p => 2 ^ bb J ≤ p)).card : ℝ) * ((M : ℝ) / y ^ 2 + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * ((M : ℝ) / y ^ 2 + 1) := by
          have hMy2 : (0:ℝ) ≤ (M : ℝ) / y ^ 2 + 1 :=
            add_nonneg (div_nonneg (Nat.cast_nonneg M) hy2.le) zero_le_one
          apply mul_le_mul_of_nonneg_right _ hMy2
          rw [hk]
          exact_mod_cast Finset.card_filter_le _ _
  -- assemble
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hmain : (M : ℝ) * (1 / (2 * y)) ≤ M * dens true (mkL S n0 J) := by
    have h1 : Wd (mkL S n0 J) / 2 ≤ dens true (mkL S n0 J) := by nlinarith
    have h2 : 1 / (2 * y) ≤ Wd (mkL S n0 J) / 2 := by
      rw [show 1 / (2 * y) = (1 / y) / 2 by ring]; linarith
    exact mul_le_mul_of_nonneg_left (h2.trans h1) hM0
  have hkM : (k : ℝ) * ((M : ℝ) / y ^ 2) ≤ M * (1 / (4 * y)) := by
    have e1 : (k : ℝ) * ((M : ℝ) / y ^ 2) = (k * M) / y ^ 2 := by ring
    have e2 : (M : ℝ) * (1 / (4 * y)) = M / (4 * y) := by ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) * 4 ≤ y := by linarith
    have h3 : (k : ℝ) * 4 * (M * y) ≤ y * (M * y) :=
      mul_le_mul_of_nonneg_right this (mul_nonneg hM0 hypos.le)
    nlinarith
  have hbnd : M * dens true (mkL S n0 J) - errc (mkL S n0 J) ≤
      ((bnd c true (mkL S n0 J) (Finset.Ico (0:ℤ) M) : ℤ) : ℝ) := by
    linarith [(abs_le.1 hexp).1]
  have hsand' : ((bnd c true (mkL S n0 J) (Finset.Ico (0:ℤ) M) : ℤ) : ℝ) ≤
      ((surv c (mkL S n0 J) (Finset.Ico (0:ℤ) M)).card : ℝ) := by exact_mod_cast hsand
  have hMbig : 2 * y ^ E ≤ M * (1 / (4 * y)) := by
    have e2 : (M : ℝ) * (1 / (4 * y)) = M / (4 * y) := by ring
    rw [e2, le_div_iff₀ (by positivity)]
    nlinarith
  have hsplit2 : (M : ℝ) * (1 / (2 * y)) = M * (1 / (4 * y)) + M * (1 / (4 * y)) := by
    field_simp; ring
  have hfinal : (2 : ℝ) ≤ (avoid c S (Finset.Ico (0:ℤ) M)).card := by
    have : (k : ℝ) + 2 ≤ y ^ E := by linarith
    nlinarith
  exact_mod_cast hfinal


/-! ## Reduction of the problem to residue classes modulo primes -/

/-- one more than the multiplicity of `p` in `d` -/
def ex (d : ℤ) (p : ℕ) : ℕ := d.natAbs.factorization p + 1

lemma not_dvd_ex (d : ℤ) (hd : d ≠ 0) (p : ℕ) (hp : p.Prime) : ¬ ((p : ℤ) ^ ex d p ∣ d) := by
  intro h
  have h' : p ^ ex d p ∣ d.natAbs := by
    rw [← Int.natAbs_dvd_natAbs] at h
    simpa [Int.natAbs_pow] using h
  rw [hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hd)] at h'
  unfold ex at h'
  omega

lemma exists_prime_of_not_dvd (x : ℕ) (hx : x ≠ 0) (d : ℤ) (hd : d ≠ 0)
    (h : ¬ (x : ℤ) ∣ d) : ∃ p, p.Prime ∧ p ^ ex d p ∣ x := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  apply h
  have : x ∣ d.natAbs := by
    rw [← Nat.factorization_le_iff_dvd hx (Int.natAbs_ne_zero.2 hd), Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · have := hcon p hp
      rw [hp.pow_dvd_iff_le_factorization hx] at this
      unfold ex at this
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Int.natCast_dvd.2 this

lemma same_class (d n : ℤ) (hd : d ≠ 0) (p : ℕ) (hp : p.Prime) (i j : ℤ)
    (hi : (p : ℤ) ^ ex d p ∣ n + i * d) (hj : (p : ℤ) ^ ex d p ∣ n + j * d) :
    (p : ℤ) ∣ i - j := by
  by_contra hcon
  have h1 : (p : ℤ) ^ ex d p ∣ (i - j) * d := by
    have := dvd_sub hi hj
    rwa [show n + i * d - (n + j * d) = (i - j) * d by ring] at this
  have hcop : IsCoprime ((p : ℤ) ^ ex d p) (i - j) := by
    apply IsCoprime.pow_left
    exact ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd).2 hcon
  exact not_dvd_ex d hd p hp (hcop.dvd_of_dvd_mul_left h1)

lemma eval_poly (D a k : ℕ) :
    (Polynomial.C 8 * (Polynomial.C a * (Polynomial.X + 1) ^ 2) ^ D).eval k =
      8 * (a * (k + 1) ^ 2) ^ D := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

theorem solution_main : ∃ P : Polynomial ℕ, ∀ (X : Finset ℕ) (n d : ℤ) (m : ℕ),
      (∀ i : Fin m, ∃ x ∈ X, (x : ℤ) ∣ n + (i.val : ℤ) * d) →
      (∀ (i : Fin m) (x : ℕ), x ∈ X → (x : ℤ) ∣ n + (i.val : ℤ) * d → ¬ (x : ℤ) ∣ d) →
      m ≤ P.eval X.card := by
  refine ⟨Polynomial.C 8 * (Polynomial.C (yy 7 * 16) * (Polynomial.X + 1) ^ 2) ^ (8 * n0 + 17), ?_⟩
  intro X n d m h1 h2
  rw [eval_poly]
  by_contra hlt
  rw [not_le] at hlt
  have hm1 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlt
  -- `d ≠ 0`
  have hd : d ≠ 0 := by
    intro hd0
    obtain ⟨x, hx, hdiv⟩ := h1 ⟨0, hm1⟩
    exact h2 ⟨0, hm1⟩ x hx hdiv (by rw [hd0]; exact dvd_zero _)
  classical
  -- the primes
  let f : ℕ → ℕ := fun x : ℕ =>
    if h : x ≠ 0 ∧ ¬ (x : ℤ) ∣ d then Classical.choose (exists_prime_of_not_dvd x h.1 d hd h.2)
    else 2
  have hf : ∀ x : ℕ, x ≠ 0 → ¬ (x : ℤ) ∣ d → (f x).Prime ∧ f x ^ ex d (f x) ∣ x := by
    intro x hx hxd
    have h : x ≠ 0 ∧ ¬ (x : ℤ) ∣ d := ⟨hx, hxd⟩
    simp only [f, dif_pos h]
    exact Classical.choose_spec (exists_prime_of_not_dvd x h.1 d hd h.2)
  let S := (X.filter (fun x : ℕ => x ≠ 0 ∧ ¬ (x : ℤ) ∣ d)).image f
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨x, ⟨_, hx0, hxd⟩, rfl⟩ := hp
    exact (hf x hx0 hxd).1
  have hScard : S.card ≤ X.card :=
    (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  -- the classes
  let c : ℕ → ℤ := fun p =>
    if h : ∃ i : ℕ, i < m ∧ (p : ℤ) ^ ex d p ∣ n + (i : ℤ) * d then ((Classical.choose h : ℕ) : ℤ)
    else 0
  have hcov : ∀ i : ℕ, i < m → n + (i : ℤ) * d ≠ 0 → ∃ p ∈ S, (p : ℤ) ∣ (i : ℤ) - c p := by
    intro i him hne
    obtain ⟨x, hx, hdiv⟩ := h1 ⟨i, him⟩
    have hxd := h2 ⟨i, him⟩ x hx hdiv
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hdiv)
    obtain ⟨hpr, hpx⟩ := hf x hx0 hxd
    refine ⟨f x, Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hx0, hxd⟩, rfl⟩, ?_⟩
    have hpi : ((f x : ℕ) : ℤ) ^ ex d (f x) ∣ n + (i : ℤ) * d := by
      have : (((f x ^ ex d (f x) : ℕ)) : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.2 hpx
      push_cast at this
      exact this.trans hdiv
    have hex : ∃ i : ℕ, i < m ∧ ((f x : ℕ) : ℤ) ^ ex d (f x) ∣ n + (i : ℤ) * d := ⟨i, him, hpi⟩
    have hc : c (f x) = ((Classical.choose hex : ℕ) : ℤ) := by
      simp only [c, dif_pos hex]
    rw [hc]
    exact same_class d n hd (f x) hpr i _ hpi (Classical.choose_spec hex).2
  -- survivors are zeros of `n + i d`
  have hsub : avoid c S (Finset.Ico (0:ℤ) m) ⊆
      (Finset.Ico (0:ℤ) m).filter (fun a => n + a * d = 0) := by
    intro a ha
    simp only [avoid, Finset.mem_filter, Finset.mem_Ico] at ha
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨ha.1, ?_⟩
    by_contra hne
    obtain ⟨ha0, ham⟩ := ha.1
    have hcast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
    have him : a.toNat < m := by omega
    obtain ⟨p, hpS, hpd⟩ := hcov a.toNat him (by rw [hcast]; exact hne)
    rw [hcast] at hpd
    exact ha.2 p hpS hpd
  have hone : ((Finset.Ico (0:ℤ) m).filter (fun a => n + a * d = 0)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    have : (a - b) * d = 0 := by linarith [ha.2, hb.2]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hd
  have hM : 8 * (yy 7 * 16 * (S.card + 1) ^ 2) ^ (8 * n0 + 17) ≤ m := by
    have h3 : (yy 7 * 16 * (S.card + 1) ^ 2) ^ (8 * n0 + 17) ≤
        (yy 7 * 16 * (X.card + 1) ^ 2) ^ (8 * n0 + 17) := by
      apply Nat.pow_le_pow_left
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      omega
    exact (Nat.mul_le_mul_left 8 h3).trans hlt.le
  have h4 := core S hS c m hM
  have h5 := Finset.card_le_card hsub
  clear hlt hM
  omega

end OMA.MO507389

theorem OMA.solution : type_of% @OMA.S_mo_507389.main := OMA.MO507389.solution_main
