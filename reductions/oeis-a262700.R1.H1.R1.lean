import OMAReductions.R_oeis_a262700_R1
import Mathlib

-- Reduction oeis-a262700.R1.H1.R1 of step oeis-a262700.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a262700_R1_H1_R1


/-!
First we show that the finite-set step is equivalent to infinitude of
A262700. In particular the colliding square class may vary with the
cutoff. The second part pursues a weighted square test across
all multipliers d ≤ X, separating a discrepancy on the integers from a
correlation with the squarefree von Mangoldt weight.
-/

open Finset OMA.S_oeis_a262700 ArithmeticFunction
open scoped ArithmeticFunction Classical

lemma count_pos {p : ℕ} (hp : p.Prime) : 0 < (p^2).primeCounting := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq, Nat.primeCounting_eq_zero_iff]
  have := Nat.pow_le_pow_left hp.two_le 2
  omega

/-- Transfer a chosen squarefree representative along a square product. -/
lemma transfer {A B d t : ℕ} (hd : Squarefree d) (ht : 0 < t)
    (he : t^2 * d = B) (h : IsSquare (A * B)) : ∃ a : ℕ, A = d * a^2 := by
  obtain ⟨m, hm⟩ := h
  have heq : m^2 = t^2 * (d*A) := by rw [sq, ← hm, ← he]; ring
  have htm : t ∣ m := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [heq]; exact dvd_mul_right _ _)
  obtain ⟨s, rfl⟩ := htm
  rw [mul_pow] at heq
  have hs : s^2 = d*A := Nat.mul_left_cancel (by positivity) heq
  have hds : d ∣ s := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [hs]; exact dvd_mul_right _ _)
  obtain ⟨a, rfl⟩ := hds
  refine ⟨a, Nat.mul_left_cancel (Nat.pos_of_ne_zero hd.ne_zero) ?_⟩
  rw [← hs]
  ring

lemma pair_cover {B p q d : ℕ} (hp : B < p) (hp' : p.Prime)
    (hq : B < q) (hq' : q.Prime) (hne : p ≠ q) (hd : Squarefree d)
    (ha : ∃ a : ℕ, (p^2).primeCounting = d*a^2)
    (hb : ∃ a : ℕ, (q^2).primeCounting = d*a^2) :
    ∃ P D : Finset ℕ, D.card < P.card ∧ ∀ x ∈ P, B < x ∧ x.Prime ∧
      ∃ e ∈ D, Squarefree e ∧ ∃ a : ℕ, (x^2).primeCounting = e*a^2 := by
  refine ⟨{p,q}, {d}, by simp [hne], ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨hp, hp', d, mem_singleton_self _, hd, ha⟩
  · exact ⟨hq, hq', d, mem_singleton_self _, hd, hb⟩

/-- Reverse the parent pigeonhole argument. If every earlier witness
q is small, two different large terms have exactly the same q. -/
lemma converse (h : S.Infinite) : OMA.R_oeis_a262700_R1.H1 := by
  intro B
  let T := S \ Set.Iic B
  have ht : T.Infinite := h.sdiff (Set.finite_Iic B)
  have hex : ∀ p ∈ T, ∃ q : ℕ, q.Prime ∧ q < p ∧
      IsSquare ((p^2).primeCounting * (q^2).primeCounting) := fun _ hp => hp.1.2
  choose! f hf using hex
  by_cases hs : Set.MapsTo f T (Set.Iic B)
  · obtain ⟨p, hp, q, hq, hne, he⟩ :=
      ht.exists_ne_map_eq_of_mapsTo hs (Set.finite_Iic B)
    obtain ⟨d, t, _, ht', hd, hsf⟩ := Nat.sq_mul_squarefree_of_pos (count_pos (hf p hp).1)
    have hqf := (hf q hq).2.2
    rw [← he] at hqf
    exact pair_cover (lt_of_not_ge hp.2) hp.1.1 (lt_of_not_ge hq.2) hq.1.1 hne hsf
      (transfer hsf ht' hd (hf p hp).2.2) (transfer hsf ht' hd hqf)
  · unfold Set.MapsTo at hs
    push Not at hs
    obtain ⟨p, hp, hbig⟩ := hs
    obtain ⟨hfp, hlt, hm⟩ := hf p hp
    obtain ⟨d, t, _, ht', hd, hsf⟩ := Nat.sq_mul_squarefree_of_pos (count_pos hfp)
    exact pair_cover (lt_of_not_ge hp.2) hp.1.1 (lt_of_not_ge hbig) hfp hlt.ne' hsf
      (transfer hsf ht' hd hm) ⟨t, hd.symm.trans (mul_comm _ _)⟩


lemma prime_weight {n : ℕ} (hn : 2 ≤ n) :
    (moebius n : ℝ)^2 * Λ n / Real.log n = if n.Prime then 1 else 0 := by
  by_cases hp : n.Prime
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    rw [if_pos hp, moebius_apply_prime hp, vonMangoldt_apply_prime hp]
    simp [hlog.ne']
  rw [if_neg hp]
  by_cases he : IsPrimePow n
  · obtain ⟨p, r, hpr, hr, rfl⟩ := (isPrimePow_nat_iff _).mp he
    have hne : r ≠ 1 := by rintro rfl; simp [hpr] at hp
    simp [moebius_apply_prime_pow hpr hr.ne', hne]
  · simp [vonMangoldt_eq_zero_iff.mpr he]

lemma floor_jump {m : ℕ} (hm : 1 ≤ m) :
    (⌊Real.sqrt (m : ℝ)⌋ : ℝ) - (⌊Real.sqrt ((m : ℝ)-1)⌋ : ℝ) =
      if IsSquare m then (1 : ℝ) else 0 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  split
  · rename_i hs
    obtain ⟨a, rfl⟩ := hs
    have ha : 1 ≤ a := by by_contra! h; interval_cases a; simp at hm
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    rw [Nat.cast_mul, ← sq] at hm' ⊢
    have h₁ : ⌊Real.sqrt ((a : ℝ)^2)⌋ = (a : ℤ) := by
      rw [Real.sqrt_sq (by positivity)]
      simp
    have h₂ : ⌊Real.sqrt ((a : ℝ)^2 - 1)⌋ = (a : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · exact (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)
      · rw [sub_add_cancel]
        exact (Real.sqrt_lt (by linarith) (by linarith)).mpr (by linarith)
    rw [h₁, h₂]
    push_cast
    ring
  · rename_i hs
    let a := ⌊Real.sqrt (m : ℝ)⌋₊
    have han : (a : ℝ) ≤ Real.sqrt m := Nat.floor_le (Real.sqrt_nonneg _)
    have ha : a^2 ≤ m := by
      exact_mod_cast (Real.le_sqrt (by positivity : (0 : ℝ) ≤ a) (by positivity :
        (0 : ℝ) ≤ m)).mp han
    have hlt : a^2 < m := lt_of_le_of_ne ha fun h => hs ⟨a, by rw [← h, sq]⟩
    have hl : (a : ℝ)^2+1 ≤ m := by exact_mod_cast (show a^2+1 ≤ m from hlt)
    have he : ⌊Real.sqrt ((m : ℝ)-1)⌋₊ = a := by
      apply le_antisymm (Nat.floor_mono (Real.sqrt_le_sqrt (by linarith)))
      exact Nat.le_floor ((Real.le_sqrt (by positivity) (by linarith)).mpr (by linarith))
    rw [← Int.natCast_floor_eq_floor (Real.sqrt_nonneg (m : ℝ)),
        ← Int.natCast_floor_eq_floor (Real.sqrt_nonneg ((m : ℝ)-1)), he]
    exact sub_self _

/-- Rationalizing the square-root increment turns its smooth part into
the constant 1. The fractional parts are evaluated before division. -/
lemma discrepancy {m : ℕ} (hm : 1 ≤ m) :
    let A := (m : ℝ)
    (Real.sqrt A + Real.sqrt (A-1)) *
        (Int.fract (Real.sqrt (A-1)) - Int.fract (Real.sqrt A)) =
      (if IsSquare m then Real.sqrt A + Real.sqrt (A-1) else 0) - 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ))
  have h₂ := Real.sq_sqrt (by linarith : 0 ≤ (m : ℝ)-1)
  have hf := floor_jump hm
  dsimp only [Int.fract]
  split_ifs at hf ⊢ <;> rw [sub_eq_iff_eq_add.mp hf] <;> nlinarith


lemma count_le_square (n : ℕ) : (n^2).primeCounting ≤ n^2 := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])

lemma prime_harmonic (M : ℝ) : ∃ X : ℕ, M < (∑ n ∈ Icc 2 X, if n.Prime then 1 / (n : ℝ) else 0) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := M)
  · intro n
    rw [Set.indicator_apply]
    split <;> positivity
  intro u
  apply le_trans _ (h (u.sup id))
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← sum_filter, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨hu, hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, le_sup (f := id) hu⟩, hp⟩


/-- No squarefree restriction on the auxiliary multiplier is needed. -/
lemma cancel_squares {d x y : ℕ} (hd : 0 < d)
    (hx : IsSquare (d*x)) (hy : IsSquare (d*y)) : IsSquare (x*y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have he : (a*b)^2 = d^2 * (x*y) := by
    rw [mul_pow, sq a, sq b, ← ha, ← hb]; ring
  have hdiv : d ∣ a*b := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨t, ht⟩ := hdiv
  rw [ht, mul_pow] at he
  exact ⟨t, by rw [← sq]; exact (Nat.mul_left_cancel (by positivity) he).symm⟩

/-- For a fixed multiplier at most one hit can precede all collisions
of its class. The same estimate applies to every multiplier. -/
lemma first_occurrence (X d : ℕ) (hd : 0 < d) :
    ((Icc 2 X).filter (fun n => n.Prime ∧ IsSquare (d * (n^2).primeCounting))).card ≤
      ((Icc 2 X).filter (fun n => n ∈ S)).card + 1 := by
  let H := (Icc 2 X).filter (fun n => n.Prime ∧ IsSquare (d * (n^2).primeCounting))
  have later {p q : ℕ} (hp : p ∈ H) (hq : q ∈ H) (hlt : p < q) : q ∈ S := by
    obtain ⟨_, hpp, ha⟩ := mem_filter.mp hp
    obtain ⟨_, hqp, hb⟩ := mem_filter.mp hq
    exact ⟨hqp, p, hpp, hlt, cancel_squares hd hb ha⟩
  have h₁ : (H.filter (fun x => x ∉ S)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    exact le_antisymm (le_of_not_gt fun h => hp' (later hq hp h))
      (le_of_not_gt fun h => hq' (later hp hq h))
  have h₂ : (H.filter (fun x => x ∈ S)).card ≤ ((Icc 2 X).filter (fun n => n ∈ S)).card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨hm, hs⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, hs⟩
  exact (card_filter_add_card_filter_not (s := H) (fun n => n ∈ S)).symm.le.trans
    (Nat.add_le_add h₂ h₁)

lemma budget (X : ℕ) : (∑ d ∈ Icc 1 X, 2 / (d : ℝ)^2) ≤ 4 := by
  let f := fun d : ℕ => -(4 / (d : ℝ))
  have hset : Icc 1 X = Ico 1 (X+1) := by ext; simp
  rw [hset]
  calc
    _ ≤ ∑ d ∈ Ico 1 (X+1), (f (d+1) - f d) := by
      refine sum_le_sum fun d hd => ?_
      have h : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
      have hd' : (0 : ℝ) < d := by linarith
      unfold f
      push_cast
      field_simp
      linarith
    _ = f (X+1) - f 1 := sum_Ico_sub f (by omega)
    _ ≤ 4 := by
      unfold f
      push_cast
      linarith [show 0 ≤ 4 / ((X : ℝ)+1) by positivity]


/-- One-sided control of the weighted fractional-part sum on integers.
The fixed cubic decay makes the total weight of first occurrences
bounded independently of X. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, -C ≤ ∑ d ∈ Icc 1 X, ∑ n ∈ Icc 2 X,
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      let E := (Real.sqrt A + Real.sqrt (A-1)) *
        (Int.fract (Real.sqrt (A-1)) - Int.fract (Real.sqrt A))
      E / Real.log n / n / (d : ℝ)^3

/-- One-sided control of its correlation with the centered squarefree
von Mangoldt weight. The factor μ² removes all higher prime powers. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, -C ≤ ∑ d ∈ Icc 1 X, ∑ n ∈ Icc 2 X,
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      let E := (Real.sqrt A + Real.sqrt (A-1)) *
        (Int.fract (Real.sqrt (A-1)) - Int.fract (Real.sqrt A))
      ((moebius n : ℝ)^2 * Λ n - 1) * E / Real.log n / n / (d : ℝ)^3

lemma pointwise {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
    let E := (Real.sqrt A + Real.sqrt (A-1)) *
        (Int.fract (Real.sqrt (A-1)) - Int.fract (Real.sqrt A))
    (if n.Prime then 1 / (n : ℝ) else 0) / (d : ℝ)^3 +
      (E / Real.log n / n / (d : ℝ)^3 +
        ((moebius n : ℝ)^2 * Λ n - 1) * E / Real.log n / n / (d : ℝ)^3) ≤
      if n.Prime ∧ IsSquare (d * (n^2).primeCounting) then 2/(d : ℝ)^2 else 0 := by
  intro A E
  have hcomb :
      E / Real.log n / n / (d : ℝ)^3 + ((moebius n : ℝ)^2 * Λ n - 1) * E / Real.log n / n / (d : ℝ)^3 =
        ((moebius n : ℝ)^2 * Λ n / Real.log n) * E / n / (d : ℝ)^3 := by ring
  rw [hcomb, prime_weight hn]
  by_cases hp : n.Prime
  · have he : E = (if IsSquare (d * (n^2).primeCounting) then
        Real.sqrt A + Real.sqrt (A-1) else 0) - 1 :=
      discrepancy (Nat.mul_pos hd (count_pos hp))
    rw [he, if_pos hp, if_pos hp, one_mul, ← add_div, ← add_div]
    have hpos : 0 < (n : ℝ) := by positivity
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    by_cases hs : IsSquare (d * (n^2).primeCounting)
    · rw [if_pos hs, if_pos ⟨hp, hs⟩]
      have ha : A ≤ ((d : ℝ)*n)^2 := by
        unfold A
        rw [mul_pow]
        exact_mod_cast Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) d) (count_le_square n)
      have hu := (Real.sqrt_le_iff).mpr ⟨mul_nonneg hd'.le hpos.le, ha⟩
      have hv := Real.sqrt_le_sqrt (by linarith : A - 1 ≤ A)
      field_simp
      linarith
    · simp [hs]
  · simp [hp]


lemma all_hits (X : ℕ) :
    (∑ d ∈ Icc 1 X, ∑ n ∈ Icc 2 X,
      if n.Prime ∧ IsSquare (d * (n^2).primeCounting) then 2/(d : ℝ)^2 else 0) ≤
    ((((Icc 2 X).filter (fun n => n ∈ S)).card : ℝ) + 1) * 4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget X) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter (fun n : ℕ => n.Prime ∧ IsSquare (d * (n^2).primeCounting)) (fun _ => 2/(d : ℝ)^2),
    sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast first_occurrence X d (mem_Icc.mp hd).1

lemma main_term (X : ℕ) :
    (∑ n ∈ Icc 2 X, if n.Prime then 1 / (n : ℝ) else 0) ≤
    ∑ d ∈ Icc 1 X, ∑ n ∈ Icc 2 X,
      (if n.Prime then 1 / (n : ℝ) else 0) / (d : ℝ)^3 := by
  by_cases hX : X = 0
  · subst X
    simp
  have h₁ : 1 ∈ Icc 1 X := mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hX⟩
  refine le_trans ?_ (single_le_sum ?_ h₁)
  · simp
  · intro d _
    refine sum_nonneg fun n _ => ?_
    split <;> positivity

/-- A quantitative sufficient criterion, counting actual A262700 terms.
No fixed class is singled out in the conclusion. -/
lemma collision_bound (smooth : H1) (corr : H2) :
    ∃ C : ℝ, ∀ X : ℕ, (∑ n ∈ Icc 2 X, if n.Prime then 1 / (n : ℝ) else 0) ≤
      C + 4 * (((Icc 2 X).filter (fun n => n ∈ S)).card : ℝ) := by
  obtain ⟨C, hc⟩ := smooth
  obtain ⟨D, hd⟩ := corr
  refine ⟨C + D + 4, fun X => ?_⟩
  have h := sum_le_sum (s := Icc 1 X) (fun d hd' =>
    sum_le_sum (s := Icc 2 X) (fun n hn => pointwise (mem_Icc.mp hn).1 (mem_Icc.mp hd').1))
  simp only [sum_add_distrib] at h
  linarith only [hc X, hd X, h, all_hits X, main_term X]

lemma infinitely_many (smooth : H1) (corr : H2) : S.Infinite := by
  obtain ⟨C, hc⟩ := collision_bound smooth corr
  intro hfinite
  obtain ⟨X, hx⟩ := prime_harmonic (C + 4 * (hfinite.toFinset.card : ℝ))
  have hsub : (Icc 2 X).filter (fun n => n ∈ S) ⊆ hfinite.toFinset :=
    fun _ hn => hfinite.mem_toFinset.mpr (mem_filter.mp hn).2
  have hsize := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  linarith only [hc X, hx, hsize]

theorem main : H1 → H2 → OMA.R_oeis_a262700_R1.H1 := by
  intro smooth corr
  exact converse (infinitely_many smooth corr)

end OMA.R_oeis_a262700_R1_H1_R1
