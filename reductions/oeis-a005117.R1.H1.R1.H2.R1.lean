import OMAReductions.R_oeis_a005117_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius ArithmeticFunction
namespace OMA.R_oeis_a005117_R1_H1_R1_H2_R1
-- Credit: @bravehon8690
/- On b = 21t+1 the cubic equals P(t) = 46305t³ + 7938t² + 483t + 11.
Split the von Mangoldt weight by divisor size. The first estimate involves
short periodic sums. The second asks for one-sided cancellation in the tail.
Both are hypotheses. The removal of all higher prime powers is unconditional. -/

def H1 : Prop := ∀ᶠ T : ℕ in atTop,
  let P := fun t : ℕ => 46305*t^3 + 7938*t^2 + 483*t + 11
  (T : ℝ)^5 ≤ 50 * ∑ t ∈ Ico (10*T^5) (11*T^5),
    ∑ d ∈ (P t).divisors with d ≤ T, -((μ d : ℝ) * Real.log d)

def H2 : Prop := ∀ᶠ T : ℕ in atTop,
  let P := fun t : ℕ => 46305*t^3 + 7938*t^2 + 483*t + 11
  show Prop from -((T : ℝ)^5) ≤ 100 * ∑ t ∈ Ico (10*T^5) (11*T^5),
    ∑ d ∈ (P t).divisors with ¬ d ≤ T, -((μ d : ℝ) * Real.log d)

theorem weight (n T : ℕ) :
    (∑ d ∈ n.divisors with d ≤ T, -((μ d : ℝ) * Real.log d)) +
    (∑ d ∈ n.divisors with ¬ d ≤ T, -((μ d : ℝ) * Real.log d)) = Λ n := by
  rw [sum_filter_add_sum_filter_not, sum_neg_distrib]
  simpa only [log_apply, neg_neg] using congrArg Neg.neg (sum_moebius_mul_log_eq (n:=n))

theorem fifth {p k t : ℕ} (hp : p.Prime) (hk : 0 < k)
    (eq : p^k = 46305*t^3 + 7938*t^2 + 483*t + 11)
    (np : ¬ Nat.Prime (46305*t^3 + 7938*t^2 + 483*t + 11)) : 5 ≤ k := by
  have sq (a : ℕ) : a^2 ≠ 46305*t^3 + 7938*t^2 + 483*t + 11 := by
    intro e
    have h : a^2 % 3 = 2 := by omega
    rw [Nat.pow_mod] at h
    have r := Nat.mod_lt a (by decide : 0 < 3)
    interval_cases a%3 <;> norm_num at h
  have cu (a : ℕ) : a^3 ≠ 46305*t^3 + 7938*t^2 + 483*t + 11 := by
    intro e
    have h : a^3 % 7 = 4 := by omega
    rw [Nat.pow_mod] at h
    have r := Nat.mod_lt a (by decide : 0 < 7)
    interval_cases a%7 <;> norm_num at h
  by_contra! h
  interval_cases k
  · simp only [pow_one] at eq
    exact np (eq ▸ hp)
  · exact sq p eq
  · exact cu p eq
  · exact sq (p^2) (by rw [← pow_mul]; exact eq)

theorem bounds {T t : ℕ} (ht : t ∈ Ico (10*T^5) (11*T^5)) (ht0 : 1 ≤ T) :
    46000000*T^15 ≤ 46305*t^3 + 7938*t^2 + 483*t + 11 ∧
    46305*t^3 + 7938*t^2 + 483*t + 11 < 64000000*T^15 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  have h1 : 1 ≤ T^15 := Nat.one_le_pow _ T (by omega)
  have h2 := Nat.pow_le_pow_right ht0 (show 10 ≤ 15 by decide)
  have h3 := Nat.pow_le_pow_right ht0 (show 5 ≤ 15 by decide)
  have a := Nat.pow_le_pow_left hl 3
  have b := Nat.pow_le_pow_left hu.le 3
  have c := Nat.pow_le_pow_left hu.le 2
  ring_nf at a b c
  constructor <;> linarith [Nat.zero_le (t^2), Nat.zero_le t]

theorem power_unique {p i j x y L : ℕ} (hp : 2 ≤ p)
    (a : p^i = x) (b : p^j = y) (lx : 46000000*L ≤ x) (ly : 46000000*L ≤ y)
    (ux : x < 64000000*L) (uy : y < 64000000*L) : x = y := by
  rcases lt_trichotomy i j with h|h|h
  · have v := Nat.pow_le_pow_right (by omega : 0 < p) h
    rw [pow_succ, a, b] at v
    nlinarith
  · subst j; exact a.symm.trans b
  · have v := Nat.pow_le_pow_right (by omega : 0 < p) h
    rw [pow_succ, a, b] at v
    nlinarith

theorem small_weight {T : ℕ} (hT : 1 ≤ T) :
    let P := fun t : ℕ => 46305*t^3 + 7938*t^2 + 483*t + 11
    let I := Ico (10*T^5) (11*T^5)
    (∀ t ∈ I, ¬ (P t).Prime) → (∑ t ∈ I, Λ (P t)) ≤ 40*(T:ℝ)^3 * (43*T) := by
  classical
  intro P I no
  let S := I.filter fun t => IsPrimePow (P t)
  let f := fun t => (P t).minFac
  have data (t : ℕ) (ht : t ∈ S) :
      (f t).Prime ∧ f t ≤ 40*T^3 ∧ ∃ k : ℕ, f t ^ k = P t := by
    obtain ⟨mem,pp⟩ := mem_filter.mp ht
    obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp pp
    have fe : f t = p := by unfold f; rw [← eq, hp.pow_minFac hk.ne']
    rw [fe]
    refine ⟨hp,?_,k,eq⟩
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      p^5 ≤ p^k := Nat.pow_le_pow_right hp.pos (fifth hp hk eq (no t mem))
      _ = P t := eq
      _ ≤ 64000000*T^15 := (bounds mem hT).2.le
      _ ≤ (40*T^3)^5 := by ring_nf; omega
  have card : S.card ≤ 40*T^3 := by
    have inj : Set.InjOn f S := by
      intro i hi j hj hij
      obtain ⟨hp,_,k,hk⟩ := data i hi
      obtain ⟨_,_,l,hl⟩ := data j hj
      rw [← hij] at hl
      obtain ⟨li,ui⟩ := bounds (mem_filter.mp hi).1 hT
      obtain ⟨lj,uj⟩ := bounds (mem_filter.mp hj).1 hT
      have h := power_unique hp.two_le hk hl li lj ui uj
      have mono : StrictMono P := by
        intro a b ab
        dsimp [P]
        gcongr
      exact mono.injective h
    have h := card_le_card_of_injOn (s := S) (t := Icc 1 (40*T^3)) f
      (fun t ht => mem_Icc.mpr ⟨(data t ht).1.pos,(data t ht).2.1⟩) inj
    simpa using h
  have aux : (∑ t ∈ S, Λ (P t)) = ∑ t ∈ I, Λ (P t) := by
    refine sum_subset (filter_subset _ _) ?_
    intro t ht out
    exact vonMangoldt_eq_zero_iff.mpr (fun pp => out (mem_filter.mpr ⟨ht,pp⟩))
  rw [← aux]
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have bound (t : ℕ) (ht : t ∈ S) : Λ (P t) ≤ 43*(T:ℝ) := by
    rw [vonMangoldt_apply, if_pos (mem_filter.mp ht).2]
    have hp := (data t ht).1.pos
    have lim : (f t : ℝ) ≤ 40*(T:ℝ)^3 := by exact_mod_cast (data t ht).2.1
    have pos : (0:ℝ) < T := by linarith
    have h := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < f t) lim
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    change Real.log (f t) ≤ _
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos pos,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40)]
  have h := sum_le_card_nsmul S (fun t => Λ (P t)) (43*(T:ℝ)) bound
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity))

theorem main : H1 → H2 → OMA.R_oeis_a005117_R1_H1_R1.H2 := by
  intro short tail
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨T, h1, h2, h3, h4⟩ := (short.and (tail.and
    ((eventually_ge_atTop (172001 : ℕ)).and (eventually_ge_atTop B)))).exists
  let P := fun t : ℕ => 46305*t^3 + 7938*t^2 + 483*t + 11
  let I := Ico (10*T^5) (11*T^5)
  have lower : (T : ℝ)^5 ≤ 100 * ∑ t ∈ I, Λ (P t) := by
    simp only [← weight _ T, sum_add_distrib]
    dsimp only [I,P]
    dsimp only at h1 h2
    linarith
  have ex : ∃ t ∈ I, (P t).Prime := by
    by_contra! none
    have upper := small_weight (T:=T) (by omega) none
    have big : (172000:ℝ) < T := by exact_mod_cast (show 172000 < T by omega)
    have prod := mul_lt_mul_of_pos_right big (by positivity : 0 < (T:ℝ)^4)
    linarith
  obtain ⟨t,ht,prime⟩ := ex
  have h := (mem_Ico.mp ht).1
  have le : T ≤ T^5 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < T) (show 1 ≤ 5 by decide)
  have eq : 1 + 2 * (21*t+1) + 3 * (21*t+1)^2 + 5 * (21*t+1)^3 = P t := by
    unfold P
    ring
  exact ⟨21*t+1,⟨by omega, by omega, eq.symm ▸ prime⟩,by omega⟩

end OMA.R_oeis_a005117_R1_H1_R1_H2_R1

