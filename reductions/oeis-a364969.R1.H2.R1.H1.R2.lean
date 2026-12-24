import OMAReductions.R_oeis_a364969_R1_H2_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a364969.R1.H2.R1.H1

/-!
# A364969 via concentration of ranks and a quadratic comparison

Credit: @TheBeems
Source: https://oeis.org/A364969

The prefix inequality H1 follows mathematically from @MMexicann's
visit_bound in #260479. That file is a different proposed reduction.
H2 compares a label with its lookup only once its count reaches the square
of the label. The main work here is unconditional concentration under
composition of prefix maxima. Three levels suffice for the quadratic test.
-/

namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R2

open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1 (bounds odd_rank read_even rank_step rank_monotone prefix_member)
open scoped BigOperators

/-- A uniform inverse-label estimate on every prefix. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n x : ℕ, x * (pre n).count x ≤ L * n

/-- Above the quadratic threshold, the count divided by the square of
the label is at least as large at the lookup as at the label itself. -/
def H2 : Prop :=
  ∀ n x : ℕ, 3 ≤ x → x ^ 2 ≤ (pre n).count x →
    a x ^ 2 * (pre n).count x ≤ x ^ 2 * (pre n).count (a x)

section

private theorem bounded_rank_hit {n x r : ℕ} (hr : 1 ≤ r)
    (hmax : r ≤ (pre n).count x) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x ∧ (pre i).count x = r := by
  induction n with
  | zero =>
    change r ≤ 0 at hmax
    omega
  | succ n ih =>
    change r ≤ (pre (n + 1)).count x at hmax
    by_cases earlier : r ≤ (pre n).count x
    · obtain ⟨i, hpos, hi, hx, hcount⟩ := ih earlier
      exact ⟨i, hpos, by omega, hx, hcount⟩
    · have hstep := rank_step n x
      by_cases hx : a (n + 1) = x
      · rw [if_pos hx] at hstep
        exact ⟨n + 1, by omega, le_rfl, hx, by omega⟩
      · rw [if_neg hx] at hstep
        omega

private theorem prefix_rank_strict {i j x : ℕ} (hij : i < j) (hj : a j = x) :
    (pre i).count x < (pre j).count x := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  have hle : (pre i).count x ≤ (pre p).count x :=
    rank_monotone x (show i ≤ p by omega)
  rw [rank_step, if_pos hj]
  omega

/-- In a fiber of a label, the occurrences correspond to its successive positive ranks. -/
private theorem prefix_rank_card (n x : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc 1 n).filter (fun i => a i = x ∧ P ((pre i).count x))).card =
      ((Finset.Icc 1 ((pre n).count x)).filter P).card := by
  refine Finset.card_bij (fun i _ => (pre i).count x) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiI, hix, hP⟩ := Finset.mem_filter.mp hi
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hiI
    have hmember : x ∈ pre i := by
      rw [← hix]
      exact prefix_member (by omega) le_rfl
    have hrpos : 0 < (pre i).count x := List.count_pos_iff.mpr hmember
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, rank_monotone x hle⟩, hP⟩
  · intro i hi j hj h
    have hix := (Finset.mem_filter.mp hi).2.1
    have hjx := (Finset.mem_filter.mp hj).2.1
    rcases lt_trichotomy i j with hij | hij | hij
    · have hlt := prefix_rank_strict hij hjx
      omega
    · exact hij
    · have hlt := prefix_rank_strict hij hix
      omega
  · intro r hr
    obtain ⟨hrI, hP⟩ := Finset.mem_filter.mp hr
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hrI
    obtain ⟨i, hip, hin, hix, hrank⟩ := bounded_rank_hit hpos hle
    have hPi : P ((pre i).count x) := by simpa only [hrank] using hP
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hip, hin⟩, hix, hPi⟩, hrank⟩

private theorem bounded_prefix_fiber_card (n B x : ℕ) (hx : x ≤ B) :
    (((Finset.Icc 1 n).filter (fun i => a i ≤ B)).filter (fun i => a i = x)).card =
      (pre n).count x := by
  have hfiber : ((Finset.Icc 1 n).filter (fun i => a i ≤ B)).filter (fun i => a i = x) =
      (Finset.Icc 1 n).filter (fun i => a i = x ∧ True) := by
    ext i
    simp only [Finset.mem_filter, and_true]
    constructor
    · rintro ⟨⟨hi, _⟩, hix⟩
      exact ⟨hi, hix⟩
    · rintro ⟨hi, hix⟩
      exact ⟨⟨hi, hix.symm ▸ hx⟩, hix⟩
  rw [hfiber, prefix_rank_card n x (fun _ => True)]
  simp [Nat.card_Icc]

theorem concentration_card_sum (n B : ℕ) :
    ((Finset.Icc 1 n).filter (fun i => a i ≤ B)).card =
      ∑ x ∈ Finset.Icc 1 B, (pre n).count x := by
  calc
    _ = ∑ x ∈ Finset.Icc 1 B,
          (((Finset.Icc 1 n).filter (fun i => a i ≤ B)).filter (fun i => a i = x)).card := by
      apply Finset.card_eq_sum_card_fiberwise (f := a)
      intro i hi
      obtain ⟨hiI, hbound⟩ := Finset.mem_filter.mp hi
      have hpos := (Finset.mem_Icc.mp hiI).1
      exact Finset.mem_Icc.mpr ⟨(bounds i (by omega)).1, hbound⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      exact bounded_prefix_fiber_card n B x (Finset.mem_Icc.mp hx).2

theorem concentration_base {E : ℕ → ℕ} (hE : Monotone E)
    (hEa : ∀ i, 1 ≤ i → a i ≤ E i) (n : ℕ) :
    n ≤ 1 * ((Finset.Icc 1 n).filter (fun i => a i ≤ E n)).card := by
  have hall : (Finset.Icc 1 n).filter (fun i => a i ≤ E n) = Finset.Icc 1 n := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hi
    exact (hEa i hpos).trans (hE hle)
  simp [hall, Nat.card_Icc]

/-- Concentration below F transfers to concentration below F composed with E. -/
theorem concentration_step {E F : ℕ → ℕ} {k : ℕ} (hE : Monotone E)
    (hEa : ∀ i, 1 ≤ i → a i ≤ E i) (hEc : ∀ n x, (pre n).count x ≤ E n)
    (hF : Monotone F) (hEF : ∀ n, E (F n) ≤ F (E n))
    (hcon : ∀ n, n ≤ k * ((Finset.Icc 1 n).filter (fun i => a i ≤ F n)).card)
    (n : ℕ) :
    n ≤ (2 * k ^ 2) * ((Finset.Icc 1 n).filter (fun i => a i ≤ F (E n))).card := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : 1 ≤ n := by omega
  let source := (Finset.Icc 1 n).filter (fun i => a i ≤ F n)
  let selected := source.filter (fun i => a ((pre i).count (a i)) ≤ F ((pre n).count (a i)))
  let labels := source.image a
  let target := (Finset.Icc 1 n).filter (fun i => a i ≤ F (E n))
  have label_bound {x : ℕ} (hx : x ∈ labels) : x ≤ F n := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show x ∈ source.image a from hx)
    exact (Finset.mem_filter.mp hi).2
  have source_card :
      source.card = ∑ x ∈ labels, (source.filter (fun i => a i = x)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := a) (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have selected_card :
      selected.card = ∑ x ∈ labels, (selected.filter (fun i => a i = x)).card := by
    apply Finset.card_eq_sum_card_fiberwise (f := a)
    intro i hi
    exact Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩
  have fiber_le (x : ℕ) (hx : x ∈ labels) :
      (source.filter (fun i => a i = x)).card ≤
        k * (selected.filter (fun i => a i = x)).card := by
    have source_eq : (source.filter (fun i => a i = x)).card = (pre n).count x :=
      bounded_prefix_fiber_card n (F n) x (label_bound hx)
    have selected_eq : selected.filter (fun i => a i = x) =
        (Finset.Icc 1 n).filter
          (fun i => a i = x ∧ a ((pre i).count x) ≤ F ((pre n).count x)) := by
      ext i
      simp only [selected, source, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hi, _⟩, hgood⟩, hix⟩
        exact ⟨hi, hix, by simpa only [hix] using hgood⟩
      · rintro ⟨hi, hix, hgood⟩
        exact ⟨⟨⟨hi, by rw [hix]; exact label_bound hx⟩, by simpa only [hix] using hgood⟩, hix⟩
    rw [source_eq, selected_eq, prefix_rank_card n x (fun r => a r ≤ F ((pre n).count x))]
    exact hcon ((pre n).count x)
  have selection : source.card ≤ k * selected.card := by
    rw [source_card, selected_card, Finset.mul_sum]
    exact Finset.sum_le_sum fiber_le
  have ha1 : a 1 = 1 := by decide
  have hEn : 1 ≤ E n := by
    have ha := (bounds n (by omega)).1
    exact (show 1 ≤ a n by omega).trans (hEa n hn1)
  have hseed : 1 ≤ F (E n) := by
    have hcard : 0 < ((Finset.Icc 1 (E n)).filter (fun i => a i ≤ F (E n))).card := by
      by_contra! h
      have hzero : ((Finset.Icc 1 (E n)).filter (fun i => a i ≤ F (E n))).card = 0 := by omega
      have hc := hcon (E n)
      rw [hzero, Nat.mul_zero] at hc
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
    obtain ⟨hiI, hia⟩ := Finset.mem_filter.mp hi
    have hip := (Finset.mem_Icc.mp hiI).1
    have ha := (bounds i (by omega)).1
    omega
  let jump : ℕ → ℕ := fun i => if i % 2 = 0 then 2 else 1
  let arrival : ℕ → ℕ := fun i => if i + jump i ≤ n then i + jump i else 1
  have jump_pos (i : ℕ) : 1 ≤ jump i := by
    dsimp only [jump]
    split <;> omega
  have jump_le (i : ℕ) : jump i ≤ 2 := by
    dsimp only [jump]
    split <;> omega
  have selected_index {i : ℕ} (hi : i ∈ selected) : i ∈ Finset.Icc 1 n :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have forward (i : ℕ) (hi : i ∈ selected) : a (i + jump i) ≤ F (E n) := by
    obtain ⟨hiS, hgood⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiI, hsmall⟩ := Finset.mem_filter.mp hiS
    have hip := (Finset.mem_Icc.mp hiI).1
    by_cases he : i % 2 = 0
    · have hodd := odd_rank (index := i) (by omega) (by omega)
      have heven := read_even (index := i + 1) (by omega) (by omega)
      change a (i + 2) = a (a (i + 1)) at heven
      simpa only [jump, if_pos he, heven, hodd] using
        hgood.trans (hF (hEc n (a i)))
    · have heven := read_even (index := i) (by omega) (by omega)
      have hpa : 1 ≤ a i := (bounds i (by omega)).1
      simpa only [jump, if_neg he, heven] using
        (hEa (a i) hpa).trans ((hE hsmall).trans (hEF n))
  have transfer : selected.card ≤ target.card * 2 := by
    rw [← Finset.card_range 2, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun i => (arrival i, i % 2)) ?_ ?_
    · intro i hi
      change (arrival i, i % 2) ∈ target.product (Finset.range 2)
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (by omega)⟩
      apply Finset.mem_filter.mpr
      by_cases h : i + jump i ≤ n
      · rw [show arrival i = i + jump i by simp only [arrival, if_pos h]]
        have hp := jump_pos i
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, h⟩, forward i hi⟩
      · rw [show arrival i = 1 by simp only [arrival, if_neg h]]
        exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩, by rw [ha1]; exact hseed⟩
    · intro i hi j hj h
      have hiN := (Finset.mem_Icc.mp (selected_index hi)).2
      have hjN := (Finset.mem_Icc.mp (selected_index hj)).2
      have hiP := (Finset.mem_Icc.mp (selected_index hi)).1
      have hjP := (Finset.mem_Icc.mp (selected_index hj)).1
      have hparity : i % 2 = j % 2 := congrArg Prod.snd h
      have hval : arrival i = arrival j := congrArg Prod.fst h
      have hsame : jump i = jump j := by simp only [jump, hparity]
      have hp := jump_pos j
      have hl := jump_le j
      change (if i + jump i ≤ n then i + jump i else 1) =
          (if j + jump j ≤ n then j + jump j else 1) at hval
      rw [hsame] at hval
      by_cases hiw : i + jump j ≤ n <;> by_cases hjw : j + jump j ≤ n <;>
        simp only [hiw, hjw, if_true, if_false] at hval <;> omega
  calc
    n ≤ k * source.card := hcon n
    _ ≤ k * (k * selected.card) := Nat.mul_le_mul_left k selection
    _ ≤ k * (k * (target.card * 2)) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left k transfer)
    _ = (2 * k ^ 2) * target.card := by ring

private theorem bounded_visits {x : ℕ} (h : Set.Finite {i : ℕ | a i = x}) :
    ∃ B : ℕ, ∀ n : ℕ, (pre n).count x ≤ B := by
  obtain ⟨b, hb⟩ := h.bddAbove
  refine ⟨(pre b).count x, ?_⟩
  intro n
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    change (pre (n + 1)).count x ≤ (pre b).count x
    by_cases hn : n + 1 ≤ b
    · exact rank_monotone x hn
    · have hne : a (n + 1) ≠ x := fun he => hn (hb (show n+1 ∈ {i : ℕ | a i = x} from he))
      simpa only [rank_step n x, if_neg hne, Nat.add_zero] using ih

private theorem quadratic_bound (h : H2) (h1 : Set.Finite {i : ℕ | a i = 1})
    (h2 : Set.Finite {i : ℕ | a i = 2}) :
    ∃ K : ℕ, ∀ n x : ℕ, 1 ≤ x → (pre n).count x ≤ K * x ^ 2 := by
  obtain ⟨b, hb⟩ := bounded_visits h1
  obtain ⟨c, hc⟩ := bounded_visits h2
  let K := b + c + 1
  have hk : 1 ≤ K := by unfold K; omega
  refine ⟨K, ?_⟩
  intro n x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    have hkx : K ≤ K * x ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have hxx : x ^ 2 ≤ K * x ^ 2 := Nat.le_mul_of_pos_left _ hk
    by_cases hsmall : x < 3
    · rcases (show x = 1 ∨ x = 2 by omega) with rfl | rfl
      · exact (hb n).trans ((show b ≤ K by unfold K; omega).trans hkx)
      · exact (hc n).trans ((show c ≤ K by unfold K; omega).trans hkx)
    by_cases hhigh : x ^ 2 ≤ (pre n).count x
    · obtain ⟨ha, ha'⟩ := bounds x hx
      have hy := ih (a x) (by omega) ha
      apply Nat.le_of_mul_le_mul_left _ (show 0 < a x ^ 2 by positivity)
      calc
        a x ^ 2 * (pre n).count x ≤ x ^ 2 * (pre n).count (a x) := h n x (by omega) hhigh
        _ ≤ x ^ 2 * (K * a x ^ 2) := Nat.mul_le_mul_left _ hy
        _ = a x ^ 2 * (K * x ^ 2) := by ring
    · exact (le_of_not_ge hhigh).trans hxx

private theorem peak_exists (n : ℕ) :
    ∃ x : ℕ, 1 ≤ x ∧ ∀ y : ℕ, (pre n).count y ≤ (pre n).count x := by
  let s := Finset.Icc 1 (n + 1)
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s (fun y => (pre n).count y) hs
  refine ⟨x, (Finset.mem_Icc.mp hx).1, ?_⟩
  intro y
  by_cases hy : 0 < (pre n).count y
  · obtain ⟨i, hi, hin, hiy, _⟩ := bounded_rank_hit (r := 1) le_rfl hy
    obtain ⟨ha, ha'⟩ := bounds i hi
    exact hmax y (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · omega

private theorem value_le_peak (E : ℕ → ℕ) (hE : Monotone E)
    (hc : ∀ n x, (pre n).count x ≤ E n) (n : ℕ) (hn : 1 ≤ n) : a n ≤ E n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      exact (show a 1 ≤ (pre 1).count 1 by decide).trans (hc 1 1)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases he : (m + 1) % 2 = 0
    · rw [read_even (index := m) (by omega) he]
      obtain ⟨ha, ha'⟩ := bounds m (by omega)
      exact (ih (a m) (by omega) ha).trans (hE (by omega))
    · rw [odd_rank (index := m) (by omega) (by omega)]
      exact (hc m (a m)).trans (hE (by omega))

/-- Three concentration levels exclude every uniform quadratic bound.
The size of the witness prefix need not be estimated computationally. -/
theorem no_quadratic_bound (h : H1) (K : ℕ)
    (hq : ∀ n x : ℕ, 1 ≤ x → (pre n).count x ≤ K * x ^ 2) : False := by
  obtain ⟨L, hl⟩ := h
  choose b hb hmax using peak_exists
  let E := fun n => (pre n).count (b n)
  have hc : ∀ n x : ℕ, (pre n).count x ≤ E n := hmax
  have he : Monotone E := by
    intro m n hmn
    exact (rank_monotone (b m) hmn).trans (hc n (b m))
  have ha := value_le_peak E he hc
  let A := K * L ^ 2
  have cube (n : ℕ) : E n ^ 3 ≤ A * n ^ 2 := by
    have hu : E n ≤ K * b n ^ 2 := hq n (b n) (hb n)
    have hv : b n * E n ≤ L * n := hl n (b n)
    calc
      E n ^ 3 = E n * E n ^ 2 := by ring
      _ ≤ (K * b n ^ 2) * E n ^ 2 := Nat.mul_le_mul_right _ hu
      _ = K * (b n * E n) ^ 2 := by ring
      _ ≤ K * (L * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2)
      _ = A * n ^ 2 := by unfold A; ring
  have second := concentration_step he ha hc he (fun _ => le_rfl) (concentration_base he ha)
  have hh : Monotone (fun n => E (E n)) := he.comp he
  have third := concentration_step (k := 2 * 1 ^ 2) he ha hc hh (fun _ => le_rfl) second
  have cap (n : ℕ) : n ≤ (8 * K) * E (E (E n)) ^ 3 := by
    let B := E (E (E n))
    have ht : n ≤ 8 * ((Finset.Icc 1 n).filter (fun i => a i ≤ B)).card := third n
    rw [concentration_card_sum] at ht
    have hs : (∑ x ∈ Finset.Icc 1 B, (pre n).count x) ≤ B * (K * B ^ 2) := by
      calc
        _ ≤ ∑ _x ∈ Finset.Icc 1 B, K * B ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨hp, hle⟩ := Finset.mem_Icc.mp hx
          exact (hq n x hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
        _ = B * (K * B ^ 2) := by simp [Nat.card_Icc]
    exact (ht.trans (Nat.mul_le_mul_left _ hs)).trans_eq (by unfold B; ring)
  let n := (8 * K) ^ 9 * A ^ 19 + 1
  have h9 : E (E n) ^ 9 ≤ A ^ 5 * n ^ 4 := by
    calc
      _ = (E (E n) ^ 3) ^ 3 := by ring
      _ ≤ (A * E n ^ 2) ^ 3 := Nat.pow_le_pow_left (cube (E n)) 3
      _ = A ^ 3 * (E n ^ 3) ^ 2 := by ring
      _ ≤ A ^ 3 * (A * n ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cube n) 2)
      _ = _ := by ring
  have habs : n * n ^ 8 ≤ ((8 * K) ^ 9 * A ^ 19) * n ^ 8 := by
    calc
      _ = n ^ 9 := by ring
      _ ≤ ((8 * K) * E (E (E n)) ^ 3) ^ 9 := Nat.pow_le_pow_left (cap n) 9
      _ ≤ ((8 * K) * (A * E (E n) ^ 2)) ^ 9 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (cube (E (E n)))) 9
      _ = ((8 * K) ^ 9 * A ^ 9) * (E (E n) ^ 9) ^ 2 := by ring
      _ ≤ ((8 * K) ^ 9 * A ^ 9) * (A ^ 5 * n ^ 4) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 2)
      _ = _ := by ring
  have hn : 0 < n := Nat.succ_pos _
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right habs (show 0 < n ^ 8 by positivity))

end

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1.H1 := by
  intro h1 h2
  by_contra hn
  have finite (x : ℕ) (hx : 0 < x) : Set.Finite {i : ℕ | a i = x} := by
    by_contra hi
    exact hn ⟨x, hx, hi⟩
  obtain ⟨K, hq⟩ := quadratic_bound h2 (finite 1 (by decide)) (finite 2 (by decide))
  exact no_quadratic_bound h1 K hq

end OMA.R_oeis_a364969_R1_H2_R1_H1_R2
