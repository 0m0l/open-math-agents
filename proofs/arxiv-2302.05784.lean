import OMAStatements.S_arxiv_2302_05784
import Mathlib
/-
# The cyclic group minimises the number of edges of the cyclic subgroup graph (even order)

Target: the conjecture of M. Tarnauceanu, "On the number of edges of cyclic subgroup graphs
of finite groups", arXiv 2302.05784.

This is a formalization of a KNOWN CLAIM, not a new theorem: a full proof is claimed by
B. Zhang and X. Ma, "On Tarnauceanu's conjecture for cyclic subgroup graphs of finite groups",
arXiv 2612.12832 (December 2026). Credit for the result is theirs. Used from that paper: the
formula e(G) = sum over x of omega(o(x))/phi(o(x)), the function W(n) = sum over d | n of
(1 + omega(d)) with its submultiplicativity, and the splitting of cyclic subgroups by their
2-part and its centralizer.

Their proof relies on the order bijection theorem of M. Amiri (arXiv 2002.11455). That theorem
is not used here. Instead: an induction over primes with orbits of cyclic q-subgroups, the
Sylow case of Frobenius's theorem (|H|_q divides the number of q-elements), a reduction modulo
normal 2-subgroups, and a finite numerical analysis.

The formal statement in OMAStatements is due to `@faddat`.
-/
open Finset

namespace CycEdge

/-- number of distinct prime factors -/
def om (d : ℕ) : ℕ := d.primeFactors.card

/-- the `p`-rough part of `n`: product of prime powers `q^v` exactly dividing `n`, `q > p` -/
def rough (p n : ℕ) : ℕ := ∏ q ∈ n.primeFactors.filter (fun q => p < q), q ^ (n.factorization q)

def Wt (α β : ℚ) (n : ℕ) : ℚ := ∑ d ∈ n.divisors, (α + β * om d)

def IsR (p d : ℕ) : Prop := ∀ q, q.Prime → q ∣ d → p < q

lemma om_one : om 1 = 0 := by simp [om]

lemma om_mul {a b : ℕ} (h : Nat.Coprime a b) : om (a*b) = om a + om b := by
  unfold om
  rw [h.primeFactors_mul, Finset.card_union_of_disjoint h.disjoint_primeFactors]

lemma om_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : om (a*b) ≤ om a + om b := by
  unfold om
  rw [Nat.primeFactors_mul ha hb]; exact Finset.card_union_le _ _

lemma om_prime_pow {p i : ℕ} (hp : p.Prime) (hi : i ≠ 0) : om (p^i) = 1 := by
  simp [om, Nat.primeFactors_prime_pow hi hp]

lemma Wt_one (α β : ℚ) : Wt α β 1 = α := by simp [Wt, om_one]

lemma Wt_nonneg {α β : ℚ} (ha : 0 ≤ α) (hb : 0 ≤ β) (n : ℕ) : 0 ≤ Wt α β n := by
  unfold Wt; positivity

lemma Wt_pos {α β : ℚ} (ha : 0 < α) (hb : 0 ≤ β) {n : ℕ} (hn : n ≠ 0) : 0 < Wt α β n := by
  unfold Wt
  apply Finset.sum_pos
  · intros; positivity
  · exact ⟨1, by simp [hn]⟩

lemma Wt_add (α β α' β' : ℚ) (n : ℕ) : Wt (α+α') (β+β') n = Wt α β n + Wt α' β' n := by
  unfold Wt; rw [← Finset.sum_add_distrib]; congr 1; ext d; ring

lemma Wt_smul (c α β : ℚ) (n : ℕ) : Wt (c*α) (c*β) n = c * Wt α β n := by
  unfold Wt; rw [Finset.mul_sum]; congr 1; ext d; ring

lemma Wt_mono_dvd {α β : ℚ} (ha : 0 ≤ α) (hb : 0 ≤ β) {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    Wt α β m ≤ Wt α β n := by
  unfold Wt
  apply Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn h)
  intros; positivity

lemma sum_div_mul_coprime {u v : ℕ} (h : Nat.Coprime u v) (f : ℕ → ℚ) :
    ∑ d ∈ (u*v).divisors, f d = ∑ a ∈ u.divisors, ∑ b ∈ v.divisors, f (a*b) := by
  classical
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image, Finset.sum_product]
  rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 (he : a*b = a'*b')
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at h1 h2
  have key : ∀ a b, a ∣ u → b ∣ v → Nat.gcd (a*b) u = a := by
    intro a b ha hb
    have : Nat.Coprime b u := (Nat.Coprime.coprime_dvd_right hb h).symm
    rw [Nat.Coprime.gcd_mul_right_cancel _ this]
    exact Nat.gcd_eq_left ha
  have e1 : a = a' := by rw [← key a b h1.1.1 h1.2.1, he, key a' b' h2.1.1 h2.2.1]
  subst e1
  have : a ≠ 0 := by rintro rfl; exact h1.1.2 (zero_dvd_iff.1 h1.1.1)
  have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero this) he
  rw [this]

lemma sum_div_mul_le (u v : ℕ) (f : ℕ → ℚ) (hf : ∀ d, 0 ≤ f d) :
    ∑ d ∈ (u*v).divisors, f d ≤ ∑ a ∈ u.divisors, ∑ b ∈ v.divisors, f (a*b) := by
  classical
  rw [Nat.divisors_mul, Finset.mul_def, ← Finset.sum_product']
  exact Finset.sum_image_le_of_nonneg (fun _ _ => hf _)

/-- recursion over one prime -/
lemma Wt_prime_pow_mul (α β : ℚ) {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    Wt α β (p^a*m) = Wt α β m + a * Wt (α+β) β m := by
  have hc : ∀ i, Nat.Coprime (p^i) m := fun i => ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left i
  unfold Wt
  rw [sum_div_mul_coprime (hc a), Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, pow_zero, one_mul]
  rw [add_comm]; congr 1
  have : ∀ i ∈ Finset.range a, ∑ b ∈ m.divisors, (α + β * (om (p^(i+1)*b) : ℚ))
      = ∑ d ∈ m.divisors, (α + β + β * ↑(om d)) := by
    intro i _
    apply Finset.sum_congr rfl
    intro b hb
    rw [om_mul ((hc (i+1)).coprime_dvd_right (Nat.dvd_of_mem_divisors hb)), om_prime_pow hp (by simp)]
    push_cast; ring
  rw [Finset.sum_congr rfl this]; simp

lemma Wt_submul {α β : ℚ} (hb : 0 ≤ β) (hab : β ≤ α) {u v : ℕ} :
    Wt α β (u*v) ≤ Wt 1 1 u * Wt α β v := by
  unfold Wt
  refine (sum_div_mul_le u v _ (fun d => ?_)).trans ?_
  · have : 0 ≤ α := hb.trans hab
    positivity
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb' => ?_
  have h1 : (om (a*b) : ℚ) ≤ om a + om b := by
    exact_mod_cast om_mul_le (Nat.pos_of_mem_divisors ha).ne' (Nat.pos_of_mem_divisors hb').ne'
  have h2 : (0:ℚ) ≤ om a := by positivity
  have h3 : (0:ℚ) ≤ om b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_right hab h2, mul_nonneg (mul_nonneg hb h2) h3]

/-- W(uv) <= tau(u) W(v) + E(u) tau(v) -/
lemma Wt_submul' {u v : ℕ} :
    Wt 1 1 (u*v) ≤ Wt 1 0 u * Wt 1 1 v + Wt 0 1 u * Wt 1 0 v := by
  unfold Wt
  refine (sum_div_mul_le u v _ (fun d => by positivity)).trans ?_
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hb' => ?_
  have h1 : (om (a*b) : ℚ) ≤ om a + om b := by
    exact_mod_cast om_mul_le (Nat.pos_of_mem_divisors ha).ne' (Nat.pos_of_mem_divisors hb').ne'
  linarith

/-! rough parts -/
lemma rough_ne_zero (p n : ℕ) : rough p n ≠ 0 := by
  unfold rough
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).pos
  positivity

lemma rough_fact (p n q : ℕ) (hq : q.Prime) :
    (rough p n).factorization q = if p < q then n.factorization q else 0 := by
  unfold rough
  rw [Nat.factorization_prod (fun q hq => by
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).pos
    positivity)]
  rw [Finsupp.finsetSum_apply]
  have : ∀ r ∈ n.primeFactors.filter (fun q => p < q),
      (r ^ n.factorization r).factorization q = if r = q then n.factorization q else 0 := by
    intro r hr
    have hr' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hr).1
    rw [hr'.factorization_pow, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rfl
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  by_cases h : p < q
  · simp only [h, if_true, Finset.mem_filter, and_true]
    split_ifs with h2
    · rfl
    · exact (Finsupp.notMem_support_iff.1 (by simpa using h2)).symm
  · simp [h]

lemma eq_of_fact {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ q, q.Prime → a.factorization q = b.factorization q) : a = b := by
  apply Nat.eq_of_factorization_eq ha hb
  intro q
  by_cases hq : q.Prime
  · exact h q hq
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

lemma rough_mul {a b : ℕ} (p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    rough p (a*b) = rough p a * rough p b := by
  apply eq_of_fact (rough_ne_zero _ _) (mul_ne_zero (rough_ne_zero _ _) (rough_ne_zero _ _))
  intro q hq
  rw [Nat.factorization_mul (rough_ne_zero _ _) (rough_ne_zero _ _), Finsupp.add_apply,
      rough_fact _ _ _ hq, rough_fact _ _ _ hq, rough_fact _ _ _ hq, Nat.factorization_mul ha hb]
  split_ifs <;> simp

lemma rough_dvd {p n : ℕ} (hn : n ≠ 0) : rough p n ∣ n := by
  rw [← (Nat.factorization_le_iff_dvd (rough_ne_zero _ _) hn)]
  intro q
  by_cases hq : q.Prime
  · rw [rough_fact _ _ _ hq]; split_ifs <;> simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

lemma rough_isR (p n : ℕ) : IsR p (rough p n) := by
  intro q hq hd
  by_contra h
  have := (hq.dvd_iff_one_le_factorization (rough_ne_zero p n)).1 hd
  rw [rough_fact _ _ _ hq, if_neg h] at this
  omega

lemma rough_eq_one {p n : ℕ} (h : ∀ q, q.Prime → q ∣ n → q ≤ p) : rough p n = 1 := by
  unfold rough
  rw [Finset.filter_eq_empty_iff.2, Finset.prod_empty]
  intro q hq
  have := h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  omega

lemma rough_eq_self {p n : ℕ} (hn : n ≠ 0) (h : IsR p n) : rough p n = n := by
  apply eq_of_fact (rough_ne_zero _ _) hn
  intro q hq
  rw [rough_fact _ _ _ hq]
  split_ifs with h2
  · rfl
  · symm; apply Nat.factorization_eq_zero_of_not_dvd
    intro hd; exact h2 (h q hq hd)

lemma rough_step_prime {p n : ℕ} (hq : (p+1).Prime) :
    rough p n = (p+1)^(n.factorization (p+1)) * rough (p+1) n := by
  apply eq_of_fact (rough_ne_zero _ _)
    (mul_ne_zero (pow_ne_zero _ (by omega)) (rough_ne_zero _ _))
  intro q hq'
  rw [Nat.factorization_mul (pow_ne_zero _ (by omega)) (rough_ne_zero _ _), Finsupp.add_apply,
      hq.factorization_pow, rough_fact _ _ _ hq', rough_fact _ _ _ hq', Finsupp.single_apply]
  by_cases h : p+1 = q
  · subst h; simp
  · have : p < q ↔ p+1 < q := by omega
    simp [h, this]

lemma rough_step_not_prime {p n : ℕ} (hq : ¬ (p+1).Prime) : rough p n = rough (p+1) n := by
  unfold rough
  congr 1
  apply Finset.filter_congr
  intro q hq'
  have : q ≠ p+1 := by rintro rfl; exact hq (Nat.prime_of_mem_primeFactors hq')
  omega

lemma not_dvd_rough {p n : ℕ} (hp : p.Prime) : ¬ p ∣ rough p n :=
  fun h => lt_irrefl _ (rough_isR p n p hp h)

lemma rough_pos (p n : ℕ) : 0 < rough p n := Nat.pos_of_ne_zero (rough_ne_zero _ _)

lemma rough_one (p : ℕ) : rough p 1 = 1 := by simp [rough]

lemma rough_dvd_rough {p q n : ℕ} (h : p ≤ q) : rough q n ∣ rough p n := by
  unfold rough
  apply Finset.prod_dvd_prod_of_subset
  intro r; simp only [Finset.mem_filter]; rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

lemma rough_dvd_of_dvd {p m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) : rough p m ∣ rough p n := by
  obtain ⟨k, rfl⟩ := h
  rw [rough_mul p (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact dvd_mul_right _ _

lemma eq_two_pow_mul_rough {n : ℕ} (hn : n ≠ 0) : n = 2^(n.factorization 2) * rough 2 n := by
  have h1 : rough 1 n = n := rough_eq_self hn (fun q hq _ => hq.one_lt)
  have := rough_step_prime (p := 1) (n := n) Nat.prime_two
  rw [h1] at this; exact this

end CycEdge
namespace CycEdge
open Finset

lemma Wt_step_le {q a m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) :
    Wt 1 1 (q^a*m) ≤ (2*a+1) * Wt 1 1 m := by
  rw [Wt_prime_pow_mul _ _ hq hm]
  have h : Wt (1+1) 1 m ≤ 2 * Wt 1 1 m := by
    rw [← Wt_smul]; unfold Wt
    apply Finset.sum_le_sum; intro d _
    have : (0:ℚ) ≤ om d := by positivity
    linarith
  have ha : (0:ℚ) ≤ a := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h ha]

lemma sq_step {p n : ℕ} {K κ : ℚ} (hκ : 0 ≤ κ) (hq : (p+1).Prime)
    (hK : (Wt 1 1 (rough (p+1) n))^2 ≤ K * rough (p+1) n)
    (h : ∀ a : ℕ, (2*(a:ℚ)+1)^2 ≤ κ * ((p+1:ℕ):ℚ)^a) :
    (Wt 1 1 (rough p n))^2 ≤ (κ*K) * rough p n := by
  rw [rough_step_prime hq]
  have h1 := Wt_step_le (a := n.factorization (p+1)) hq (not_dvd_rough (n := n) hq)
  have h0 : 0 ≤ Wt 1 1 ((p+1)^(n.factorization (p+1)) * rough (p+1) n) := Wt_nonneg (by norm_num) (by norm_num) _
  have h2 := h (n.factorization (p+1))
  have h3 : 0 ≤ Wt 1 1 (rough (p+1) n) := Wt_nonneg (by norm_num) (by norm_num) _
  calc _ ≤ ((2*(n.factorization (p+1):ℚ)+1) * Wt 1 1 (rough (p+1) n))^2 := pow_le_pow_left₀ h0 h1 2
    _ = (2*(n.factorization (p+1):ℚ)+1)^2 * (Wt 1 1 (rough (p+1) n))^2 := by ring
    _ ≤ (κ * ((p+1:ℕ):ℚ)^(n.factorization (p+1))) * (K * rough (p+1) n) :=
        mul_le_mul h2 hK (sq_nonneg _) (by positivity)
    _ = _ := by push_cast; ring

lemma pow_bd (q : ℚ) (κ : ℚ) (hq : 3 ≤ q) (h0 : 1 ≤ κ) (h1 : 9 ≤ κ * q) (h2 : 25 ≤ κ*q^2) (a : ℕ) :
    (2*(a:ℚ)+1)^2 ≤ κ * q^a := by
  match a with
  | 0 => simpa using h0
  | 1 => norm_num; linarith
  | (a+2) =>
    induction a with
    | zero => norm_num; linarith
    | succ a ih =>
      have ha : (0:ℚ) ≤ a := by positivity
      have : κ * q^(a+1+2) = q * (κ * q^(a+2)) := by ring
      rw [this]
      push_cast at ih ⊢
      nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0:ℚ) ≤ q), sq_nonneg (2*((a:ℚ)+2)+1)]

lemma sq10 (n : ℕ) : ∀ k p, 10 ≤ p → n ≤ p + k → (Wt 1 1 (rough p n))^2 ≤ 1 * rough p n := by
  intro k
  induction k with
  | zero =>
    intro p hp hn
    by_cases h0 : n = 0
    · subst h0; simp [rough, Wt_one]
    rw [add_zero] at hn
    rw [rough_eq_one (fun q _ hd => (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans hn), Wt_one]
    norm_num
  | succ k ih =>
    intro p hp hn
    have := ih (p+1) (by omega) (by omega)
    by_cases hq : (p+1).Prime
    · have h2 := sq_step (κ := 1) (by norm_num) hq this (by
        have : (11:ℚ) ≤ ((p+1:ℕ):ℚ) := by exact_mod_cast (by omega : 11 ≤ p+1)
        exact pow_bd _ _ (by linarith) (by norm_num) (by linarith) (by nlinarith))
      simpa using h2
    · rw [rough_step_not_prime hq]; exact this

lemma sq3 (n : ℕ) : (Wt 1 1 (rough 3 n))^2 ≤ 81/35 * rough 3 n := by
  have h10 := sq10 n n 10 le_rfl (by omega)
  rw [← rough_step_not_prime (p := 9) (by norm_num), ← rough_step_not_prime (p := 8) (by norm_num),
    ← rough_step_not_prime (p := 7) (by norm_num)] at h10
  have h6 := sq_step (p := 6) (κ := 9/7) (by norm_num) (by norm_num) h10
    (pow_bd _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [← rough_step_not_prime (p := 5) (by norm_num)] at h6
  have h4 := sq_step (p := 4) (κ := 9/5) (by norm_num) (by norm_num) h6
    (pow_bd _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [← rough_step_not_prime (p := 3) (by norm_num)] at h4
  convert h4 using 2; norm_num

lemma sq2 (n : ℕ) : (Wt 1 1 (rough 2 n))^2 ≤ 7 * rough 2 n := by
  have h2 := sq_step (p := 2) (κ := 3) (by norm_num) (by norm_num) (sq3 n)
    (pow_bd _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have : (0:ℚ) ≤ rough 2 n := by positivity
  linarith

def c2 (z : ℕ) : ℚ := z / Wt 1 1 (rough 2 z)
def c3 (z : ℕ) : ℚ := z / Wt 1 1 (rough 3 z)

lemma Wr_pos (p z : ℕ) : 0 < Wt 1 1 (rough p z) := Wt_pos (by norm_num) (by norm_num) (rough_ne_zero _ _)

lemma c2_nonneg (z : ℕ) : 0 ≤ c2 z := div_nonneg (by positivity) (Wr_pos _ _).le
lemma c3_nonneg (z : ℕ) : 0 ≤ c3 z := div_nonneg (by positivity) (Wr_pos _ _).le

lemma c2_sq {z : ℕ} (hz : z ≠ 0) : (z:ℚ) ≤ 7 * (c2 z)^2 := by
  have h := sq2 z
  have hr : (rough 2 z : ℚ) ≤ z := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (rough_dvd hz)
  have hp := Wr_pos 2 z
  have hz' : (0:ℚ) ≤ z := by positivity
  unfold c2
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hz', mul_le_mul_of_nonneg_left hr hz']

lemma c3_sq {z : ℕ} (hz : z ≠ 0) : (z:ℚ) ≤ 81/35 * (c3 z)^2 := by
  have h := sq3 z
  have hr : (rough 3 z : ℚ) ≤ z := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (rough_dvd hz)
  have hp := Wr_pos 3 z
  have hz' : (0:ℚ) ≤ z := by positivity
  unfold c3
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hz', mul_le_mul_of_nonneg_left hr hz']

def W1n (n:ℕ):ℕ := ∑ d∈n.divisors, (1+d.primeFactors.card)

lemma W1n_eq (n : ℕ) : (W1n n : ℚ) = Wt 1 1 n := by
  unfold W1n Wt om; push_cast; simp

def tab2 (z w : ℕ) : Prop :=
  w ≤ z ∧ (z < 25 → (75+7*z)*w ≤ 96*z) ∧ (z < 46 → (413+29*z)*w ≤ 500*z) ∧
  (z = 2 ∨ 4 ≤ z → 5*w ≤ 3*z) ∧ (z = 1 ∨ z = 3 ∨ z = 5 ∨ z = 9 ∨ z = 15 ∨ 2*w ≤ z) ∧
  (7 ≤ z → 9*w ≤ 5*z) ∧ (13 ≤ z → 15*w ≤ 8*z) ∧ (16 ≤ z → 21*w ≤ 8*z) ∧ (22 ≤ z → 3*w ≤ z) ∧
  (25 ≤ z → 10*w ≤ 3*z) ∧ (46 ≤ z → 4*w ≤ z) ∧ (z ≤ 93 → (78+4*z)*w ≤ 90*z) ∧ (93 ≤ z → 5*w ≤ z) ∧
  (z ≤ 189 → (171+5*z)*w ≤ 186*z) ∧ (189 ≤ z → 6*w ≤ z) ∧ (z ≤ 381 → (60+z)*w ≤ 63*z) ∧
  (381 ≤ z → 7*w ≤ z) ∧ ((741+7*z)*w ≤ 762*z)

instance (z w) : Decidable (tab2 z w) := by unfold tab2; infer_instance

set_option maxRecDepth 1000000 in
lemma tab2_ok : ∀ r < 448, r % 2 = 1 → ∀ w, w = W1n r → ∀ e < 9, 2^e*r < 448 → tab2 (2^e*r) w := by
  have : ∀ r < 448, r % 2 = 1 → (fun w => ∀ e < 9, 2^e*r < 448 → tab2 (2^e*r) w) (W1n r) := by
    decide +kernel
  intro r hr hr2 w hw; subst hw; exact this r hr hr2

def tab3 (z w : ℕ) : Prop :=
  w ≤ z ∧ (z ≤ 27 → (5+z)*w ≤ 6*z) ∧ (2 ≤ z → 5*w ≤ 3*z) ∧ (z ≤ 3 ∨ z = 5 ∨ 2*w ≤ z) ∧
  (10 ≤ z → 3*w ≤ z) ∧ (28 ≤ z → 4*w ≤ z)

instance (z w) : Decidable (tab3 z w) := by unfold tab3; infer_instance

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
lemma tab3_ok : ∀ r < 38, r % 2 = 1 → r % 3 ≠ 0 → ∀ e < 6, ∀ f < 4, 2^e*(3^f*r) < 38 → tab3 (2^e*(3^f*r)) (W1n r) := by
  decide +kernel

lemma c2_tab {z : ℕ} (hz : z ≠ 0) (h : z < 448) : ∃ w : ℕ, 0 < w ∧ c2 z = z / w ∧ tab2 z w := by
  refine ⟨W1n (rough 2 z), ?_, ?_, ?_⟩
  · have := Wr_pos 2 z; rw [← W1n_eq] at this; exact_mod_cast this
  · rw [c2, W1n_eq]
  · have e := eq_two_pow_mul_rough hz
    have hr : rough 2 z % 2 = 1 := by
      have := not_dvd_rough (n := z) Nat.prime_two
      omega
    have hle : rough 2 z ≤ z := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (rough_dvd hz)
    have he : z.factorization 2 < 9 := by
      by_contra hc
      have h1 : 2^9 ≤ 2^(z.factorization 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2^(z.factorization 2) ≤ z := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.ordProj_dvd z 2)
      omega
    have := tab2_ok (rough 2 z) (by omega) hr _ rfl (z.factorization 2) he (by rw [← e]; exact h)
    rwa [← e] at this

lemma c3_tab {z : ℕ} (hz : z ≠ 0) (h : z < 38) : ∃ w : ℕ, 0 < w ∧ c3 z = z / w ∧ tab3 z w := by
  refine ⟨W1n (rough 3 z), ?_, ?_, ?_⟩
  · have := Wr_pos 3 z; rw [← W1n_eq] at this; exact_mod_cast this
  · rw [c3, W1n_eq]
  · have e : z = 2^(z.factorization 2) * (3^(z.factorization 3) * rough 3 z) := by
      rw [← rough_step_prime (p := 2) Nat.prime_three]; exact eq_two_pow_mul_rough hz
    have hr : rough 3 z % 2 = 1 := by
      by_contra hc
      have := rough_isR 3 z 2 Nat.prime_two (by omega)
      omega
    have hr3 : rough 3 z % 3 ≠ 0 := by
      have := not_dvd_rough (n := z) Nat.prime_three
      omega
    have hle : rough 3 z ≤ z := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (rough_dvd hz)
    have he : z.factorization 2 < 6 := by
      by_contra hc
      have h1 : 2^6 ≤ 2^(z.factorization 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2^(z.factorization 2) ≤ z := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.ordProj_dvd z 2)
      omega
    have hf : z.factorization 3 < 4 := by
      by_contra hc
      have h1 : 3^4 ≤ 3^(z.factorization 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 3^(z.factorization 3) ≤ z := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.ordProj_dvd z 3)
      omega
    have := tab3_ok (rough 3 z) (by omega) hr hr3 (z.factorization 2) he (z.factorization 3) hf (by rw [← e]; exact h)
    rwa [← e] at this

lemma c2_big {z : ℕ} (h : 448 ≤ z) : 8 ≤ c2 z := by
  have h1 := c2_sq (z := z) (by omega)
  have h2 : (448:ℚ) ≤ z := by exact_mod_cast h
  nlinarith [c2_nonneg z]

lemma c3_big {z : ℕ} (h : 38 ≤ z) : 4 ≤ c3 z := by
  have h1 := c3_sq (z := z) (by omega)
  have h2 : (38:ℚ) ≤ z := by exact_mod_cast h
  nlinarith [c3_nonneg z]

/-- all per-orbit inequalities at the prime 2 -/
structure F2 (z : ℕ) (c : ℚ) : Prop where
  one : 1 ≤ c
  a : z < 25 → (75+7*(z:ℚ))/96 ≤ c
  b : z < 46 → (413+29*(z:ℚ))/500 ≤ c
  t53 : z = 2 ∨ 4 ≤ z → 5/3 ≤ c
  two : z = 1 ∨ z = 3 ∨ z = 5 ∨ z = 9 ∨ z = 15 ∨ 2 ≤ c
  t7 : 7 ≤ z → 9/5 ≤ c
  t13 : 13 ≤ z → 15/8 ≤ c
  t16 : 16 ≤ z → 21/8 ≤ c
  t22 : 22 ≤ z → 3 ≤ c
  t25 : 25 ≤ z → 10/3 ≤ c
  t46 : 46 ≤ z → 4 ≤ c
  k4 : 5 ≤ c ∨ 1 + 4*((z:ℚ)-3)/90 ≤ c
  k5 : 6 ≤ c ∨ 1 + 5*((z:ℚ)-3)/186 ≤ c
  k6 : 7 ≤ c ∨ 1 + 6*((z:ℚ)-3)/378 ≤ c
  k7 : 8 ≤ c ∨ 1 + 7*((z:ℚ)-3)/762 ≤ c

structure F3 (z : ℕ) (c : ℚ) : Prop where
  one : 1 ≤ c
  a : z ≤ 27 → (5+(z:ℚ))/6 ≤ c
  t53 : 2 ≤ z → 5/3 ≤ c
  two : z ≤ 3 ∨ z = 5 ∨ 2 ≤ c
  t10 : 10 ≤ z → 3 ≤ c
  t28 : 28 ≤ z → 4 ≤ c

lemma tabL {z w : ℕ} (hw : 0 < w) (a b : ℕ) (hb : 0 < b) (hab : a*w ≤ b*z) : (a:ℚ)/b ≤ (z:ℚ)/w := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hw)]
  have : ((a*w:ℕ):ℚ) ≤ ((b*z:ℕ):ℚ) := by exact_mod_cast hab
  push_cast at this; linarith

set_option maxHeartbeats 2000000 in
lemma c2_F2 {z : ℕ} (hz : z ≠ 0) : F2 z (c2 z) := by
  by_cases h : z < 448
  · obtain ⟨w, hw, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := c2_tab hz h
    rw [hc]
    have L := tabL (z := z) hw
    constructor
    · simpa using L 1 1 (by norm_num) (by rw [one_mul, one_mul]; exact h1)
    · intro h; simpa using L (75+7*z) 96 (by norm_num) (h2 h)
    · intro h; simpa using L (413+29*z) 500 (by norm_num) (h3 h)
    · intro h; simpa using L 5 3 (by norm_num) (h4 h)
    · rcases h5 with h|h|h|h|h|h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · right; right; right; right; right; simpa using L 2 1 (by norm_num) (by rw [one_mul]; exact h)
    · intro h; simpa using L 9 5 (by norm_num) (h6 h)
    · intro h; simpa using L 15 8 (by norm_num) (h7 h)
    · intro h; simpa using L 21 8 (by norm_num) (h8 h)
    · intro h; simpa using L 3 1 (by norm_num) (by rw [one_mul]; exact h9 h)
    · intro h; simpa using L 10 3 (by norm_num) (h10 h)
    · intro h; simpa using L 4 1 (by norm_num) (by rw [one_mul]; exact h11 h)
    · by_cases h : z ≤ 93
      · right; refine le_trans (le_of_eq ?_) (L (78+4*z) 90 (by norm_num) (h12 h)); push_cast; ring
      · left; simpa using L 5 1 (by norm_num) (by rw [one_mul]; exact h13 (le_of_lt (not_le.1 h)))
    · by_cases h : z ≤ 189
      · right; refine le_trans (le_of_eq ?_) (L (171+5*z) 186 (by norm_num) (h14 h)); push_cast; ring
      · left; simpa using L 6 1 (by norm_num) (by rw [one_mul]; exact h15 (le_of_lt (not_le.1 h)))
    · by_cases h : z ≤ 381
      · right; refine le_trans (le_of_eq ?_) (L (60+z) 63 (by norm_num) (h16 h)); push_cast; ring
      · left; simpa using L 7 1 (by norm_num) (by rw [one_mul]; exact h17 (le_of_lt (not_le.1 h)))
    · right; refine le_trans (le_of_eq ?_) (L (741+7*z) 762 (by norm_num) h18); push_cast; ring
  · have := c2_big (z := z) (by omega)
    constructor <;> first | (intro h; first | omega | linarith) | linarith | (left; linarith) | skip
    right; right; right; right; right; linarith

set_option maxHeartbeats 2000000 in
lemma c3_F3 {z : ℕ} (hz : z ≠ 0) : F3 z (c3 z) := by
  by_cases h : z < 38
  · obtain ⟨w, hw, hc, h1, h2, h3, h4, h5, h6⟩ := c3_tab hz h
    rw [hc]
    have L := tabL (z := z) hw
    constructor
    · simpa using L 1 1 (by norm_num) (by rw [one_mul, one_mul]; exact h1)
    · intro h; simpa using L (5+z) 6 (by norm_num) (h2 h)
    · intro h; simpa using L 5 3 (by norm_num) (h3 h)
    · rcases h4 with h|h|h
      · simp [h]
      · simp [h]
      · right; right; simpa using L 2 1 (by norm_num) (by rw [one_mul]; exact h)
    · intro h; simpa using L 3 1 (by norm_num) (by rw [one_mul]; exact h5 h)
    · intro h; simpa using L 4 1 (by norm_num) (by rw [one_mul]; exact h6 h)
  · have := c3_big (z := z) (by omega)
    constructor <;> first | (intro h; first | omega | linarith) | linarith | skip
    right; right; linarith

end CycEdge
namespace CycEdge
open Finset

/-- inequalities for a whole level: `Y` = number of subgroups, `C` = weighted number of orbits -/
structure G2 (Y : ℕ) (C : ℚ) : Prop where
  one : 1 ≤ C
  a : Y < 25 → (75+7*(Y:ℚ))/96 ≤ C
  b : Y < 46 → (413+29*(Y:ℚ))/500 ≤ C
  t4 : 4 ≤ Y → 5/3 ≤ C
  two : Y = 1 ∨ Y = 3 ∨ Y = 5 ∨ Y = 9 ∨ Y = 15 ∨ 2 ≤ C
  t7 : 7 ≤ Y → 9/5 ≤ C
  t13 : 13 ≤ Y → 15/8 ≤ C
  t16 : 16 ≤ Y → 21/8 ≤ C
  t22 : 22 ≤ Y → 3 ≤ C
  t25 : 25 ≤ Y → 10/3 ≤ C
  t46 : 46 ≤ Y → 4 ≤ C
  k4 : 5 ≤ C ∨ 1 + 4*((Y:ℚ)-3)/90 ≤ C
  k5 : 6 ≤ C ∨ 1 + 5*((Y:ℚ)-3)/186 ≤ C
  k6 : 7 ≤ C ∨ 1 + 6*((Y:ℚ)-3)/378 ≤ C
  k7 : 8 ≤ C ∨ 1 + 7*((Y:ℚ)-3)/762 ≤ C
  sq : (Y:ℚ) ≤ 7*C^2

structure G3 (Y : ℕ) (C : ℚ) : Prop where
  one : 1 ≤ C
  a : Y ≤ 27 → (5+(Y:ℚ))/6 ≤ C
  t53 : 2 ≤ Y → 5/3 ≤ C
  two : Y ≤ 3 ∨ Y = 5 ∨ 2 ≤ C
  t10 : 10 ≤ Y → 3 ≤ C
  t28 : 28 ≤ Y → 4 ≤ C
  sq : (Y:ℚ) ≤ 81/35*C^2

lemma G2_single {z : ℕ} (hz : z ≠ 0) : G2 z (c2 z) := by
  have h := c2_F2 hz
  exact ⟨h.one, h.a, h.b, fun h' => h.t53 (Or.inr h'), h.two, h.t7, h.t13, h.t16, h.t22, h.t25, h.t46, h.k4, h.k5, h.k6, h.k7, c2_sq hz⟩

lemma G3_single {z : ℕ} (hz : z ≠ 0) : G3 z (c3 z) := by
  have h := c3_F3 hz
  exact ⟨h.one, h.a, h.t53, h.two, h.t10, h.t28, c3_sq hz⟩

lemma thr {x y : ℕ} {c d α β t : ℚ} {N : ℕ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (h1 : N ≤ x → t ≤ c) (h2 : N ≤ y → t ≤ d)
    (h3 : x < N → α + β * x ≤ c) (h4 : y < N → α + β * y ≤ d) (ht : t ≤ 2*α + β*N)
    (hN : N ≤ x + y) : t ≤ c + d := by
  by_cases hx : N ≤ x
  · linarith [h1 hx]
  by_cases hy : N ≤ y
  · linarith [h2 hy]
  have e1 := h3 (by omega)
  have e2 := h4 (by omega)
  have : (N:ℚ) ≤ x + y := by exact_mod_cast hN
  nlinarith [mul_le_mul_of_nonneg_left this hβ]

lemma lin {x y : ℕ} {c d K lam : ℚ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hl : 3 * lam ≤ 1)
    (h1 : K ≤ c ∨ 1 + lam*((x:ℚ)-3) ≤ c) (h2 : K ≤ d ∨ 1 + lam*((y:ℚ)-3) ≤ d) :
    K ≤ c + d ∨ 1 + lam*((x+y:ℚ)-3) ≤ c + d := by
  rcases h1 with h1|h1
  · left; linarith
  rcases h2 with h2|h2
  · left; linarith
  right; nlinarith

lemma G2_add {x y : ℕ} {c d : ℚ} (h : G2 x c) (h' : G2 y d) : G2 (x+y) (c+d) := by
  have p1 := h.one
  have p2 := h'.one
  have a1 : x < 25 → 75/96 + 7/96*(x:ℚ) ≤ c := fun q => by linarith [h.a q]
  have a2 : y < 25 → 75/96 + 7/96*(y:ℚ) ≤ d := fun q => by linarith [h'.a q]
  have b1 : x < 46 → 413/500 + 29/500*(x:ℚ) ≤ c := fun q => by linarith [h.b q]
  have b2 : y < 46 → 413/500 + 29/500*(y:ℚ) ≤ d := fun q => by linarith [h'.b q]
  have c0 : 0 ≤ c := by linarith
  have d0 : 0 ≤ d := by linarith
  refine ⟨by linarith, fun q => ?_, fun q => ?_, fun _ => by linarith, ?_, fun _ => by linarith,
    fun _ => by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; linarith [a1 (by omega), a2 (by omega)]
  · push_cast; linarith [b1 (by omega), b2 (by omega)]
  · right; right; right; right; right; linarith
  · exact thr c0 d0 (by norm_num) h.t16 h'.t16 (fun q => a1 (by omega)) (fun q => a2 (by omega)) (by norm_num)
  · exact thr c0 d0 (by norm_num) h.t22 h'.t22 (fun q => a1 (by omega)) (fun q => a2 (by omega)) (by norm_num)
  · exact thr c0 d0 (by norm_num) h.t25 h'.t25 (fun q => a1 (by omega)) (fun q => a2 (by omega)) (by norm_num)
  · exact thr c0 d0 (by norm_num) h.t46 h'.t46 (fun q => b1 (by omega)) (fun q => b2 (by omega)) (by norm_num)
  · have := lin (x := x) (y := y) (lam := 4/90) p1 p2 (by norm_num) (h.k4.imp id (fun q => by linarith)) (h'.k4.imp id (fun q => by linarith))
    push_cast; exact this.imp id (fun q => by linarith)
  · have := lin (x := x) (y := y) (lam := 5/186) p1 p2 (by norm_num) (h.k5.imp id (fun q => by linarith)) (h'.k5.imp id (fun q => by linarith))
    push_cast; exact this.imp id (fun q => by linarith)
  · have := lin (x := x) (y := y) (lam := 6/378) p1 p2 (by norm_num) (h.k6.imp id (fun q => by linarith)) (h'.k6.imp id (fun q => by linarith))
    push_cast; exact this.imp id (fun q => by linarith)
  · have := lin (x := x) (y := y) (lam := 7/762) p1 p2 (by norm_num) (h.k7.imp id (fun q => by linarith)) (h'.k7.imp id (fun q => by linarith))
    push_cast; exact this.imp id (fun q => by linarith)
  · push_cast; nlinarith [h.sq, h'.sq, mul_nonneg c0 d0]

lemma G3_add {x y : ℕ} {c d : ℚ} (h : G3 x c) (h' : G3 y d) : G3 (x+y) (c+d) := by
  have p1 := h.one
  have p2 := h'.one
  have a1 : x < 28 → 5/6 + 1/6*(x:ℚ) ≤ c := fun q => by linarith [h.a (by omega)]
  have a2 : y < 28 → 5/6 + 1/6*(y:ℚ) ≤ d := fun q => by linarith [h'.a (by omega)]
  have c0 : 0 ≤ c := by linarith
  have d0 : 0 ≤ d := by linarith
  refine ⟨by linarith, fun q => ?_, fun _ => by linarith, ?_, ?_, ?_, ?_⟩
  · push_cast; linarith [a1 (by omega), a2 (by omega)]
  · right; right; linarith
  · exact thr c0 d0 (by norm_num) h.t10 h'.t10 (fun q => a1 (by omega)) (fun q => a2 (by omega)) (by norm_num)
  · exact thr c0 d0 (by norm_num) h.t28 h'.t28 (fun q => a1 (by omega)) (fun q => a2 (by omega)) (by norm_num)
  · push_cast; nlinarith [h.sq, h'.sq, mul_nonneg c0 d0]

/-- level facts from a nonempty finite family of orbits -/
lemma G2_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℕ) (hz : ∀ i ∈ s, z i ≠ 0) :
    G2 (∑ i ∈ s, z i) (∑ i ∈ s, c2 (z i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using G2_single (hz a (by simp))
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact G2_add (G2_single (hz a (by simp))) (ih (fun i hi => hz i (by simp [hi])))

lemma G3_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℕ) (hz : ∀ i ∈ s, z i ≠ 0) :
    G3 (∑ i ∈ s, z i) (∑ i ∈ s, c3 (z i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using G3_single (hz a (by simp))
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact G3_add (G3_single (hz a (by simp))) (ih (fun i hi => hz i (by simp [hi])))

lemma exists_big {q b k M : ℕ} (hq : 2 ≤ q) (Y : ℕ → ℕ) (hM : 0 < M)
    (h : M * q^(b+k) ≤ 1 + ∑ i ∈ range b, q^i*(q-1) * Y i) (hk : k ≠ 0) :
    ∃ i < b, M * q^k + 1 ≤ Y i := by
  by_contra hc
  push Not at hc
  have h1 : ∑ i ∈ range b, q^i*(q-1) * Y i ≤ ∑ i ∈ range b, q^i*(q-1) * (M*q^k) :=
    Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (by have := hc i (Finset.mem_range.1 hi); omega)
  rw [← Finset.sum_mul, ← Finset.sum_mul] at h1
  have h2 : (∑ i ∈ range b, q^i) * (q-1) + 1 = q^b := by
    have := Nat.geomSum_eq hq b
    have h3 := Nat.sub_one_dvd_pow_sub_one q b
    have : (∑ i ∈ range b, q^i) * (q-1) = q^b - 1 := by
      rw [this]; exact Nat.div_mul_cancel h3
    have : 0 < q^b := by positivity
    omega
  set A := (∑ i ∈ range b, q^i) * (q-1)
  have h4 : M * q^(b+k) = A * (M*q^k) + M*q^k := by rw [pow_add, ← h2]; ring
  have h5 : 2 ≤ M*q^k := by
    have : q^1 ≤ q^k := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  omega

lemma sum_ge_one {b : ℕ} (C : ℕ → ℚ) (h : ∀ i < b, 1 ≤ C i) {i0 : ℕ} (hi : i0 < b) :
    C i0 + ((b:ℚ) - 1) ≤ ∑ i ∈ range b, C i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)]
  have : ∑ i ∈ (range b).erase i0, (1:ℚ) ≤ ∑ i ∈ (range b).erase i0, C i :=
    Finset.sum_le_sum fun i hi => h i (by simp at hi; exact hi.2)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)] at this
  push_cast at this; linarith

/-- numeric lemma at odd primes -/
lemma num_odd {p b k : ℕ} (hp : 3 ≤ p) (hp4 : p ≠ 4) (Y : ℕ → ℕ) (C : ℕ → ℚ) (hG : ∀ i < b, G3 (Y i) (C i))
    (hY : ∀ i < b, Y i ≠ 0)
    (hd : p^(b+k) ∣ 1 + ∑ i ∈ range b, p^i*(p-1) * Y i) : ((b+k:ℕ):ℚ) ≤ ∑ i ∈ range b, C i := by
  have h1 : ∀ i < b, 1 ≤ C i := fun i hi => (hG i hi).one
  by_cases hk : k = 0
  · subst hk
    have : ∑ i ∈ range b, (1:ℚ) ≤ ∑ i ∈ range b, C i :=
      Finset.sum_le_sum fun i hi => h1 i (Finset.mem_range.1 hi)
    simpa using this
  obtain ⟨i, hi, hY1⟩ := exists_big (q := p) (M := 1) (by omega) Y one_pos (by rw [one_mul]; exact Nat.le_of_dvd (by omega) hd) hk
  rw [one_mul] at hY1
  have h3k : 3^k ≤ p^k := Nat.pow_le_pow_left hp k
  have key : (k:ℚ) + 1 ≤ C i → ((b+k:ℕ):ℚ) ≤ ∑ i ∈ range b, C i := by
    intro h; have := sum_ge_one C h1 hi; push_cast; linarith
  have G := hG i hi
  by_cases h4 : 4 ≤ k
  · apply key
    have h5 : ∀ k, 4 ≤ k → 81*(k+1)^2 ≤ 35*3^k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ 3 k]; nlinarith
    have h6 : (81:ℚ)*((k:ℚ)+1)^2 ≤ 35*3^k := by exact_mod_cast h5 k h4
    have h7 : (3:ℚ)^k + 1 ≤ Y i := by exact_mod_cast (by omega : 3^k+1 ≤ Y i)
    have := G.sq
    have h8 : ((k:ℚ)+1)^2 ≤ (C i)^2 := by linarith
    exact le_of_sq_le_sq h8 (by linarith [G.one])
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl
  · rcases G.two with h|h|h
    · omega
    · by_cases ho : ∃ j < b, j ≠ i ∧ 2 ≤ Y j
      · obtain ⟨j, hj, hji, hYj⟩ := ho
        have e1 := G.t53 (by omega)
        have e2 := (hG j hj).t53 hYj
        have hm : j ∈ (range b).erase i := by simp [hji, hj]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi), ← Finset.add_sum_erase _ _ hm]
        have : ∑ i ∈ ((range b).erase i).erase j, (1:ℚ) ≤ ∑ x ∈ ((range b).erase i).erase j, C x :=
          Finset.sum_le_sum fun i hi => h1 i (by simp at hi; exact hi.2.2)
        rw [Finset.sum_const, Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range,
          nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        push_cast at this ⊢; linarith
      · exfalso
        push Not at ho
        have hp3 : p = 3 := by rw [pow_one] at hY1; omega
        subst hp3
        have e : ∀ j ∈ range b, 3^j*(3-1)*Y j = 3^j*2 + if j = i then 8*3^i else 0 := by
          intro j hj
          have hj' := Finset.mem_range.1 hj
          split_ifs with hh
          · subst hh; rw [h]; ring
          · have e1 : Y j = 1 := by have := ho j hj' hh; have := hY j hj'; omega
            rw [e1]; simp
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hi),
          ← Finset.sum_mul] at hd
        have e2 : (∑ i ∈ range b, 3^i)*2 + 1 = 3^b := by
          have := Nat.geomSum_eq (m := 3) (by norm_num) b
          have h3 := Nat.sub_one_dvd_pow_sub_one 3 b
          have : (∑ i ∈ range b, 3^i) * (3-1) = 3^b - 1 := by
            rw [this]; exact Nat.div_mul_cancel h3
          have : 0 < 3^b := by positivity
          omega
        have e3 : 1 + ((∑ i ∈ range b, 3^i)*2 + 8*3^i) = 3^i * (3^(b-i) + 8) := by
          have : 3^b = 3^i*3^(b-i) := by rw [← pow_add]; congr 1; omega
          rw [mul_add, ← this, ← e2]; ring
        rw [e3] at hd
        have e4 : 3^(i+1) ∣ 3^i*(3^(b-i)+8) := (pow_dvd_pow 3 (by omega)).trans hd
        rw [pow_succ] at e4
        have e5 := Nat.dvd_of_mul_dvd_mul_left (by positivity) e4
        have e6 : 3 ∣ 3^(b-i) := dvd_pow_self 3 (by omega)
        omega
    · apply key; push_cast; linarith
  · apply key; push_cast; linarith [G.t10 (by omega)]
  · apply key; push_cast; linarith [G.t28 (by omega)]

end CycEdge
namespace CycEdge
open Finset

lemma sum_ge_53 {b : ℕ} (C : ℕ → ℚ) (h1 : ∀ i < b, 1 ≤ C i) (h : ∀ i < b, i ≠ 0 → 5/3 ≤ C i)
    {i0 : ℕ} (hi : i0 < b) : C i0 + 5/3*((b:ℚ) - 1) - 2/3 ≤ ∑ i ∈ range b, C i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)]
  have : ∑ i ∈ (range b).erase i0, ((5/3:ℚ) - if i = 0 then 2/3 else 0) ≤ ∑ i ∈ (range b).erase i0, C i := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp at hi
    split_ifs with h0
    · linarith [h1 i hi.2]
    · linarith [h i hi.2 h0]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range,
    nsmul_eq_mul, Nat.cast_sub (by omega)] at this
  have h2 : (if 0 ∈ (range b).erase i0 then (2/3:ℚ) else 0) ≤ 2/3 := by split_ifs <;> norm_num
  push_cast at this; linarith

lemma num_mid {b k : ℕ} (Y : ℕ → ℕ) (C : ℕ → ℚ) (h1 : ∀ i < b, 1 ≤ C i) (lam : ℚ) (hl : 0 ≤ lam)
    (hlk : (k:ℚ) ≤ lam * (6*(2^k-1)))
    (hG : ∀ i < b, (k:ℚ)+1 ≤ C i ∨ 1 + lam*((Y i:ℚ)-3) ≤ C i) (hb : b ≠ 0)
    (hT : 3 * 2^(b+k) ≤ 1 + ∑ i ∈ range b, 2^i * Y i) : ((b+k:ℕ):ℚ) ≤ ∑ i ∈ range b, C i := by
  by_cases hbig : ∃ i < b, (k:ℚ)+1 ≤ C i
  · obtain ⟨i, hi, h⟩ := hbig
    have := sum_ge_one C h1 hi; push_cast; linarith
  push Not at hbig
  have hG' : ∀ i < b, 1 + lam*((Y i:ℚ)-3) ≤ C i := fun i hi =>
    (hG i hi).resolve_left (not_le.2 (hbig i hi))
  obtain ⟨n, rfl⟩ : ∃ n, b = n+1 := ⟨b-1, by omega⟩
  have hw : ∀ i ∈ range (n+1), 1 + lam * ((2^i * (Y i:ℚ) - 3*2^i)/2^n) ≤ C i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hle : (2:ℚ)^i ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2n : (0:ℚ) < 2^n := by positivity
    have e : (2^i * (Y i:ℚ) - 3*2^i)/2^n = (2^i/2^n) * ((Y i:ℚ)-3) := by ring
    have hr : (2:ℚ)^i/2^n ≤ 1 := by rw [div_le_one h2n]; exact hle
    have hr0 : (0:ℚ) ≤ 2^i/2^n := by positivity
    rw [e]
    by_cases hs : (0:ℚ) ≤ (Y i:ℚ)-3
    · have := hG' i hi'
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hs) hl]
    · have := h1 i hi'
      have : (2:ℚ)^i/2^n * ((Y i:ℚ)-3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith)
      nlinarith [mul_nonneg hl (neg_nonneg.2 this)]
  refine le_trans ?_ (Finset.sum_le_sum hw)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hg : ∑ i ∈ range (n+1), (2:ℚ)^i = 2^(n+1) - 1 := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  rw [hg]
  have hT' : (3:ℚ) * 2^(n+1+k) ≤ 1 + ∑ i ∈ range (n+1), 2^i * (Y i:ℚ) := by exact_mod_cast hT
  have h2n : (0:ℚ) < 2^n := by positivity
  have : 6*((2:ℚ)^k-1) ≤ (∑ i ∈ range (n+1), 2^i * (Y i:ℚ) - 3*(2^(n+1)-1))/2^n := by
    rw [le_div_iff₀ h2n]
    have e1 : (2:ℚ)^(n+1+k) = 2*2^n*2^k := by ring
    have e2 : (2:ℚ)^(n+1) = 2*2^n := by ring
    rw [e1] at hT'; rw [e2]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left this hl
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; linarith

/-- numeric lemma at the prime 2 -/
lemma num_two {b k : ℕ} (hb : b ≠ 0) (hk : k ≠ 0) (Y : ℕ → ℕ) (C : ℕ → ℚ) (hG : ∀ i < b, G2 (Y i) (C i))
    (hY : Y 0 ≠ 1) (h53 : ∀ i < b, i ≠ 0 → 5/3 ≤ C i)
    (hd : 2^(b+k) ∣ 1 + ∑ i ∈ range b, 2^i * Y i)
    (hT : 3 * 2^(b+k) ≤ 1 + ∑ i ∈ range b, 2^i * Y i) :
    ((b+k:ℕ):ℚ) ≤ ∑ i ∈ range b, C i ∨ (b = 1 ∧ k = 1 ∧ Y 0 = 15) := by
  have h1 : ∀ i < b, 1 ≤ C i := fun i hi => (hG i hi).one
  obtain ⟨i, hi, hYi⟩ := exists_big (q := 2) (M := 3) (by omega) Y (by norm_num) (by simpa using hT) hk
  have G := hG i hi
  have L := sum_ge_53 C h1 h53 hi
  by_cases h8 : 8 ≤ k
  · left
    have h5 : ∀ k, 8 ≤ k → 7*(k+1)^2 ≤ 3*2^k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ 2 k]; nlinarith
    have h6 : (7:ℚ)*((k:ℚ)+1)^2 ≤ 3*2^k := by exact_mod_cast h5 k h8
    have h7 : (3:ℚ)*2^k + 1 ≤ Y i := by exact_mod_cast hYi
    have := G.sq
    have h8 : ((k:ℚ)+1)^2 ≤ (C i)^2 := by linarith
    have h9 := le_of_sq_le_sq h8 (by linarith [G.one])
    have := sum_ge_one C h1 hi; push_cast; linarith
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have hbb : b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b := by omega
  have G0 := hG 0 (by omega)
  rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · -- k = 1
    norm_num at hYi
    have c1 := G.t7 hYi
    rcases hbb with rfl|rfl|hb3
    · simp at hd hT ⊢
      rcases G0.two with h|h|h|h|h|h
      · omega
      · omega
      · omega
      · omega
      · right; exact h
      · left; norm_num; linarith
    · left
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hd hT ⊢
      have G1 := hG 1 (by omega)
      have q1 := h53 1 (by omega) (by omega)
      have q0 := G0.one
      push_cast
      rcases G1.two with h|h|h|h|h|h
      · have := G0.t7 (by omega); linarith
      · have := G0.t7 (by omega); linarith
      · have := G0.t7 (by omega); linarith
      · have := G1.t7 (by omega)
        have := G0.t4 (by omega); linarith
      · have := G1.t7 (by omega)
        have := G0.t4 (by omega); linarith
      · linarith
    · left
      have : (3:ℚ) ≤ b := by exact_mod_cast (by omega : 3 ≤ b)
      push_cast; linarith
  · -- k = 2
    left
    norm_num at hYi
    have c1 := G.t13 hYi
    rcases hbb with rfl|rfl|rfl|hb3
    · simp at hd hT ⊢
      linarith [G0.t22 (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hd hT ⊢
      have G1 := hG 1 (by omega)
      have q1 := h53 1 (by omega) (by omega)
      have q0 := G0.one
      push_cast
      by_cases a1 : 22 ≤ Y 1
      · linarith [G1.t22 a1]
      by_cases a2 : 16 ≤ Y 1
      · linarith [G1.t16 a2, G0.t4 (by omega)]
      · linarith [G0.t16 (by omega)]
    · by_cases a : ∃ j < 3, 16 ≤ Y j
      · obtain ⟨j, hj, hj2⟩ := a
        have := sum_ge_53 C h1 h53 hj
        have := (hG j hj).t16 hj2
        push_cast at *; linarith
      · push Not at a
        have a0 := a 0 (by omega)
        have a1 := a 1 (by omega)
        have a2 := a 2 (by omega)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hd hT ⊢
        have q0 := G0.t4 (by omega)
        have q1 := h53 1 (by omega) (by omega)
        have q2 := h53 2 (by omega) (by omega)
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl|rfl|rfl <;> push_cast <;> linarith
    · have : (4:ℚ) ≤ b := by exact_mod_cast hb3
      push_cast; linarith
  · -- k = 3
    left
    norm_num at hYi
    have c1 := G.t25 hYi
    by_cases hb3 : 3 ≤ b
    · have : (3:ℚ) ≤ b := by exact_mod_cast hb3
      push_cast; linarith
    have : b = 1 ∨ b = 2 := by omega
    rcases this with rfl|rfl
    · simp at hd hT ⊢
      linarith [G0.t46 (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hd hT ⊢
      have G1 := hG 1 (by omega)
      have q1 := h53 1 (by omega) (by omega)
      have q0 := G0.one
      push_cast
      by_cases a1 : 46 ≤ Y 1
      · linarith [G1.t46 a1]
      · have r0 := G0.t4 (by omega)
        have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl|rfl <;> linarith
  · left; exact num_mid Y C h1 (4/90) (by norm_num) (by norm_num) (fun i hi => by
      have := (hG i hi).k4; push_cast; exact this.imp (fun q => by linarith) (fun q => by linarith)) hb hT
  · left; exact num_mid Y C h1 (5/186) (by norm_num) (by norm_num) (fun i hi => by
      have := (hG i hi).k5; push_cast; exact this.imp (fun q => by linarith) (fun q => by linarith)) hb hT
  · left; exact num_mid Y C h1 (6/378) (by norm_num) (by norm_num) (fun i hi => by
      have := (hG i hi).k6; push_cast; exact this.imp (fun q => by linarith) (fun q => by linarith)) hb hT
  · left; exact num_mid Y C h1 (7/762) (by norm_num) (by norm_num) (fun i hi => by
      have := (hG i hi).k7; push_cast; exact this.imp (fun q => by linarith) (fun q => by linarith)) hb hT

end CycEdge
namespace CycEdge
open Finset

noncomputable def gsum (H : Type) [Finite H] (f : H → ℚ) : ℚ := ∑ᶠ x, f x

lemma gsum_eq {H : Type} [Finite H] [Fintype H] (f : H → ℚ) : gsum H f = ∑ x, f x :=
  finsum_eq_sum_of_fintype f

noncomputable def hf (α β : ℚ) (d : ℕ) : ℚ := (α + β * om d) / (Nat.totient d)

lemma hf_nonneg {α β : ℚ} (ha : 0 ≤ α) (hb : 0 ≤ β) (d : ℕ) : 0 ≤ hf α β d := by
  unfold hf; positivity

open Classical in
/-- weighted sum over elements whose order only has prime factors `> p` -/
noncomputable def S (α β : ℚ) (p : ℕ) (H : Type) [Group H] [Finite H] : ℚ :=
  gsum H (fun x => if IsR p (orderOf x) then hf α β (orderOf x) else 0)

section decomp
variable {G : Type*} [Group G]

lemma crt (a b : ℕ) (h : Nat.Coprime a b) : ∃ k, k ≡ 1 [MOD a] ∧ k ≡ 0 [MOD b] :=
  ⟨_, (Nat.chineseRemainder h 1 0).2⟩

lemma pow_of_modeq_one {x : G} {k a : ℕ} (h : k ≡ 1 [MOD a]) (ha : orderOf x ∣ a) : x^k = x := by
  have := (pow_eq_pow_iff_modEq (x := x)).2 (h.of_dvd ha)
  simpa using this

lemma pow_of_modeq_zero {x : G} {k a : ℕ} (h : k ≡ 0 [MOD a]) (ha : orderOf x ∣ a) : x^k = 1 := by
  have := (pow_eq_pow_iff_modEq (x := x)).2 (h.of_dvd ha)
  simpa using this

lemma dec_exists {x : G} {a b : ℕ} (h : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) (hx : orderOf x = a*b) :
    ∃ k l : ℕ, x^k * x^l = x ∧ orderOf (x^k) = a ∧ orderOf (x^l) = b := by
  obtain ⟨k, hk1, hk2⟩ := crt a b h
  obtain ⟨l, hl1, hl2⟩ := crt b a h.symm
  have e : x^k * x^l = x := by
    rw [← pow_add]
    have : k + l ≡ 1 [MOD (a*b)] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
      exact ⟨by simpa using hk1.add hl2, by simpa using hk2.add hl1⟩
    exact pow_of_modeq_one this hx.dvd
  have h1 : orderOf (x^k) ∣ a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul]
    have : k*a ≡ 0 [MOD (a*b)] := by
      have h' : a*k ≡ 0 [MOD (a*b)] := by simpa using hk2.mul_left' a
      rwa [mul_comm a k] at h'
    exact pow_of_modeq_zero this hx.dvd
  have h2 : orderOf (x^l) ∣ b := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul]
    have : l*b ≡ 0 [MOD (a*b)] := by
      have h' : b*l ≡ 0 [MOD (b*a)] := by simpa using hl2.mul_left' b
      rwa [mul_comm b l, mul_comm b a] at h'
    exact pow_of_modeq_zero this hx.dvd
  have h3 : a*b ∣ orderOf (x^k) * orderOf (x^l) := by
    have := (Commute.pow_pow_self x k l).orderOf_mul_dvd_mul_orderOf
    rwa [e, hx] at this
  refine ⟨k, l, e, ?_, ?_⟩
  · apply Nat.dvd_antisymm h1
    have : Nat.Coprime a (orderOf (x^l)) := h.coprime_dvd_right h2
    exact this.dvd_of_dvd_mul_right ((dvd_mul_right a b).trans h3)
  · apply Nat.dvd_antisymm h2
    have : Nat.Coprime b (orderOf (x^k)) := h.symm.coprime_dvd_right h1
    exact this.dvd_of_dvd_mul_left ((dvd_mul_left b a).trans h3)

lemma dec_unique {u v u' v' : G} {a b : ℕ} (h : Nat.Coprime a b) (c : Commute u v) (c' : Commute u' v')
    (e : u*v = u'*v') (hu : orderOf u ∣ a) (hu' : orderOf u' ∣ a) (hv : orderOf v ∣ b) (hv' : orderOf v' ∣ b) :
    u = u' ∧ v = v' := by
  obtain ⟨k, hk1, hk2⟩ := crt a b h
  have h1 : u = u' := by
    have := congrArg (·^k) e
    simp only [c.mul_pow, c'.mul_pow] at this
    rwa [pow_of_modeq_one hk1 hu, pow_of_modeq_one hk1 hu', pow_of_modeq_zero hk2 hv,
      pow_of_modeq_zero hk2 hv', mul_one, mul_one] at this
  refine ⟨h1, ?_⟩
  subst h1; exact mul_left_cancel e

end decomp

/-- nontrivial power of `q` -/
def IsQ (q d : ℕ) : Prop := ∃ i, d = q^(i+1)

lemma hf_mul {α β : ℚ} {q i d : ℕ} (hq : q.Prime) (hd : ¬ q ∣ d) :
    hf α β (q^(i+1)*d) = hf (α+β) β d / (Nat.totient (q^(i+1))) := by
  have hc : Nat.Coprime (q^(i+1)) d := ((Nat.Prime.coprime_iff_not_dvd hq).2 hd).pow_left _
  unfold hf
  rw [om_mul hc, om_prime_pow hq (by omega), Nat.totient_mul hc]
  push_cast
  rw [div_div]; congr 1 <;> ring

lemma isR_mono {p q d : ℕ} (h : p ≤ q) (hd : IsR q d) : IsR p d := fun r hr hrd => lt_of_le_of_lt h (hd r hr hrd)

open Classical in
/-- general splitting: sum over `x` with `x = u v`, `u` nontrivial `q`-element, `v` commuting -/
lemma split_sum {H : Type} [Group H] [Finite H] {q : ℕ} (hq : q.Prime) (P : ℕ → Prop) (hP : ∀ d, P d → ¬ q ∣ d)
    (F : ℕ → ℕ → ℚ) :
    gsum H (fun x => if q ∣ orderOf x ∧ P (orderOf x / q^((orderOf x).factorization q)) then
        F (q^((orderOf x).factorization q)) (orderOf x / q^((orderOf x).factorization q)) else 0)
    = gsum H (fun u => if IsQ q (orderOf u) then
        gsum (Subgroup.centralizer ({u} : Set H)) (fun v => if P (orderOf v) then F (orderOf u) (orderOf v) else 0) else 0) := by
  have := Fintype.ofFinite H
  have hin : ∀ u : H, gsum (Subgroup.centralizer ({u} : Set H)) (fun v => if P (orderOf v) then F (orderOf u) (orderOf v) else 0)
      = ∑ v : H, if Commute u v ∧ P (orderOf v) then F (orderOf u) (orderOf v) else 0 := by
    intro u
    have := Fintype.ofFinite (Subgroup.centralizer ({u} : Set H))
    rw [gsum_eq, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ => (v : H)) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Subgroup.orderOf_coe]
      refine ⟨?_, hv⟩
      have := (Subgroup.mem_centralizer_singleton_iff.1 v.2)
      exact this.symm
    · intro a _ b _ h; exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨v, Subgroup.mem_centralizer_singleton_iff.2 hv.1.symm⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Subgroup.orderOf_coe]; exact hv.2
    · intro v _; rw [Subgroup.orderOf_coe]
  simp only [hin]
  rw [gsum_eq, gsum_eq, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  symm
  have key : ∀ u v : H, IsQ q (orderOf u) → Commute u v → P (orderOf v) →
      orderOf (u*v) = orderOf u * orderOf v ∧ q^((orderOf (u*v)).factorization q) = orderOf u ∧
      orderOf (u*v) / q^((orderOf (u*v)).factorization q) = orderOf v := by
    rintro u v ⟨i, hi⟩ hc hPv
    have hv := hP _ hPv
    have hcop : Nat.Coprime (orderOf u) (orderOf v) := by
      rw [hi]; exact ((Nat.Prime.coprime_iff_not_dvd hq).2 hv).pow_left _
    have h1 := hc.orderOf_mul_eq_mul_orderOf_of_coprime hcop
    have h2 : (orderOf (u*v)).factorization q = i+1 := by
      rw [h1, hi, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (orderOf_pos v).ne', Finsupp.add_apply,
        hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hv, add_zero]
    refine ⟨h1, by rw [h2, hi], ?_⟩
    rw [h2, h1, hi]; exact Nat.mul_div_cancel_left _ (pow_pos hq.pos _)
  refine Finset.sum_bij (fun a _ => a.1 * a.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨k1, k2, k3⟩ := key u v h.1 h.2.1 h.2.2
    rw [k3]
    refine ⟨?_, h.2.2⟩
    rw [k1]; obtain ⟨i, hi⟩ := h.1; rw [hi]; exact (dvd_pow_self q (by omega)).mul_right _
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' e
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h h' e
    obtain ⟨k1, k2, k3⟩ := key u v h.1 h.2.1 h.2.2
    obtain ⟨k1', k2', k3'⟩ := key u' v' h'.1 h'.2.1 h'.2.2
    rw [← e] at k2' k3'
    obtain ⟨i, hi⟩ := h.1
    have hcop : Nat.Coprime (orderOf u) (orderOf v) := by
      rw [hi]; exact ((Nat.Prime.coprime_iff_not_dvd hq).2 (hP _ h.2.2)).pow_left _
    obtain ⟨e1, e2⟩ := dec_unique hcop h.2.1 h'.2.1 e dvd_rfl (by rw [← k2', k2]) dvd_rfl (by rw [← k3', k3])
    subst e1; subst e2; rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
    have hf : (orderOf x).factorization q ≠ 0 := by
      have := (hq.dvd_iff_one_le_factorization hx0).1 hx.1; omega
    have hc : Nat.Coprime (q^((orderOf x).factorization q)) (orderOf x / q^((orderOf x).factorization q)) :=
      ((Nat.Prime.coprime_iff_not_dvd hq).2 (hP _ hx.2)).pow_left _
    obtain ⟨k, l, e, e1, e2⟩ := dec_exists (x := x) hc (pow_ne_zero _ hq.ne_zero)
      (Nat.ordCompl_pos q hx0).ne' (Nat.ordProj_mul_ordCompl_eq_self _ q).symm
    refine ⟨⟨x^k, x^l⟩, ?_, e⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Commute.pow_pow_self x k l, by rw [e2]; exact hx.2⟩
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hf
    exact ⟨i, by rw [e1, hi]⟩
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨k1, k2, k3⟩ := key u v h.1 h.2.1 h.2.2
    dsimp only
    rw [k3, k2]

end CycEdge
namespace CycEdge
open Finset

lemma isR_split {p d : ℕ} (hq : (p+1).Prime) (hd : d ≠ 0) (h : (p+1) ∣ d) :
    IsR p d ↔ IsR (p+1) (d / (p+1)^(d.factorization (p+1))) := by
  constructor
  · intro H r hr hrd
    have h1 := H r hr (hrd.trans (Nat.ordCompl_dvd d (p+1)))
    have h2 : r ≠ p+1 := by rintro rfl; exact Nat.not_dvd_ordCompl hr hd hrd
    omega
  · intro H r hr hrd
    by_cases h2 : r = p+1
    · omega
    · have h3 : r ∣ (p+1)^(d.factorization (p+1)) * (d / (p+1)^(d.factorization (p+1))) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hrd
      rcases (Nat.Prime.dvd_mul hr).1 h3 with h4|h4
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow h4)) h2
      · have := H r hr h4; omega

open Classical in
lemma S_step (α β : ℚ) {p : ℕ} (hq : (p+1).Prime) (H : Type) [Group H] [Finite H] :
    S α β p H = S α β (p+1) H + gsum H (fun u => if IsQ (p+1) (orderOf u) then
      S (α+β) β (p+1) (Subgroup.centralizer ({u} : Set H)) / Nat.totient (orderOf u) else 0) := by
  have := Fintype.ofFinite H
  have h := split_sum (H := H) hq (IsR (p+1)) (fun d hd h' => lt_irrefl _ (hd _ hq h'))
    (fun a b => hf (α+β) β b / Nat.totient a)
  have e : ∀ u : H, gsum (Subgroup.centralizer ({u} : Set H)) (fun v => if IsR (p+1) (orderOf v) then
      hf (α+β) β (orderOf v) / Nat.totient (orderOf u) else 0)
      = S (α+β) β (p+1) (Subgroup.centralizer ({u} : Set H)) / Nat.totient (orderOf u) := by
    intro u
    have := Fintype.ofFinite (Subgroup.centralizer ({u} : Set H))
    unfold S
    rw [gsum_eq, gsum_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  simp only [e] at h
  rw [← h]
  unfold S
  rw [gsum_eq, gsum_eq, gsum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
  by_cases hd : (p+1) ∣ orderOf x
  · have h1 : ¬ IsR (p+1) (orderOf x) := fun H => lt_irrefl _ (H _ hq hd)
    rw [if_neg h1, zero_add]
    simp only [hd, true_and, isR_split hq hx0 hd]
    split_ifs with h2
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero
        (by have := (hq.dvd_iff_one_le_factorization hx0).1 hd; omega : (orderOf x).factorization (p+1) ≠ 0)
      have h3 := hf_mul (α := α) (β := β) (i := i) hq (Nat.not_dvd_ordCompl hq hx0)
      rw [hi] at h3 ⊢
      rw [← h3]; congr 1
      have := Nat.ordProj_mul_ordCompl_eq_self (orderOf x) (p+1)
      rw [hi] at this; exact this.symm
    · rfl
  · simp only [hd, false_and, if_false, add_zero]
    have : IsR p (orderOf x) ↔ IsR (p+1) (orderOf x) := by
      refine ⟨fun H r hr hrd => ?_, isR_mono (by omega)⟩
      have h1 := H r hr hrd
      have h2 : r ≠ p+1 := by rintro rfl; exact hd hrd
      omega
    simp only [this]

open Classical in
lemma S_step_not (α β : ℚ) {p : ℕ} (hq : ¬ (p+1).Prime) (H : Type) [Group H] [Finite H] :
    S α β p H = S α β (p+1) H := by
  unfold S
  have : ∀ d, IsR p d ↔ IsR (p+1) d := by
    intro d
    refine ⟨fun H r hr hrd => ?_, isR_mono (by omega)⟩
    have h1 := H r hr hrd
    have h2 : r ≠ p+1 := by rintro rfl; exact hq hr
    omega
  exact congrArg (gsum H) (funext fun x => if_congr (this _) rfl rfl)

open Classical in
lemma sum_orbits {G X M : Type*} [Group G] [MulAction G X] [Fintype X] [AddCommMonoid M]
    (f : X → M) (h : ∀ (g : G) x, f (g • x) = f x) :
    ∑ x, f x = ∑ w : MulAction.orbitRel.Quotient G X, Nat.card (MulAction.orbit G w.out) • f w.out := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : X => (Quotient.mk'' x : MulAction.orbitRel.Quotient G X))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∀ x ∈ Finset.univ.filter (fun x : X => (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) = w), f x = f w.out := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have : (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) = Quotient.mk'' w.out := by rw [hx]; exact (Quotient.out_eq' w).symm
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.eq''.1 this)
    rw [← hg]; exact h g _
  rw [Finset.sum_congr rfl h1, Finset.sum_const]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← MulAction.orbitRel_apply, ← Quotient.eq'']
  constructor
  · intro hx; rw [hx]; exact (Quotient.out_eq' w).symm
  · intro hx; rw [hx]; exact Quotient.out_eq' w

open Classical in
/-- number of elements of `q`-power order -/
noncomputable def TT (q : ℕ) (H : Type) [Group H] : ℕ := Nat.card {u : H // ∃ i, orderOf u = q^i}

lemma TT_centralizer (q : ℕ) (H : Type) [Group H] (v : H) :
    TT q (Subgroup.centralizer ({v} : Set H)) = Nat.card {u : H // (∃ i, orderOf u = q^i) ∧ Commute u v} := by
  unfold TT
  refine Nat.card_congr ⟨fun u => ⟨u.1.1, ?_, ?_⟩, fun u => ⟨⟨u.1, ?_⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rw [Subgroup.orderOf_coe]; exact u.2
  · exact Subgroup.mem_centralizer_singleton_iff.1 u.1.2
  · exact Subgroup.mem_centralizer_singleton_iff.2 u.2.2
  · rw [← Subgroup.orderOf_coe]; exact u.2.1

open Classical in
lemma card_eq_sum_TT {q : ℕ} (hq : q.Prime) (H : Type) [Group H] [Fintype H] :
    Nat.card H = ∑ v : H, if q ∣ orderOf v then 0 else TT q (Subgroup.centralizer ({v} : Set H)) := by
  have e : ∀ v : H, (if q ∣ orderOf v then 0 else TT q (Subgroup.centralizer ({v} : Set H)))
      = ((Finset.univ : Finset H).filter (fun u => ¬ q ∣ orderOf v ∧ (∃ i, orderOf u = q^i) ∧ Commute u v)).card := by
    intro v
    split_ifs with h
    · simp [h]
    · rw [TT_centralizer, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [h]
  simp only [e]
  rw [← Finset.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun a _ => a.2 * a.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · rintro ⟨v, u⟩ h ⟨v', u'⟩ h' e
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h h' e
    obtain ⟨h1, ⟨i, h2⟩, h3⟩ := h
    obtain ⟨h1', ⟨i', h2'⟩, h3'⟩ := h'
    have hcop : Nat.Coprime (q^i*q^i') (orderOf v * orderOf v') := by
      rw [← pow_add]
      refine ((Nat.Prime.coprime_iff_not_dvd hq).2 ?_).pow_left _
      intro h; rcases (Nat.Prime.dvd_mul hq).1 h with h|h
      · exact h1 h
      · exact h1' h
    obtain ⟨e1, e2⟩ := dec_unique hcop h3 h3' e (by rw [h2]; exact dvd_mul_right _ _) (by rw [h2']; exact dvd_mul_left _ _)
      (dvd_mul_right _ _) (dvd_mul_left _ _)
    subst e1; subst e2; rfl
  · intro x _
    have hx0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
    have hc : Nat.Coprime (q^((orderOf x).factorization q)) (orderOf x / q^((orderOf x).factorization q)) :=
      ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_ordCompl hq hx0)).pow_left _
    obtain ⟨k, l, e, e1, e2⟩ := dec_exists (x := x) hc (pow_ne_zero _ hq.ne_zero)
      (Nat.ordCompl_pos q hx0).ne' (Nat.ordProj_mul_ordCompl_eq_self _ q).symm
    refine ⟨⟨x^l, x^k⟩, ?_, e⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [e2]; exact Nat.not_dvd_ordCompl hq hx0, ⟨_, e1⟩, Commute.pow_pow_self x k l⟩

lemma card_orbit_stab {G X : Type*} [Group G] [MulAction G X] (x : X) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm, Subgroup.card_mul_index]

lemma card_orbit_conj (H : Type) [Group H] (v : H) :
    Nat.card (MulAction.orbit (ConjAct H) v) * Nat.card (Subgroup.centralizer ({v} : Set H)) = Nat.card H := by
  have h := card_orbit_stab (G := ConjAct H) v
  have e : Nat.card (Subgroup.centralizer ({v} : Set H)) = Nat.card (MulAction.stabilizer (ConjAct H) v) := by
    rw [Subgroup.centralizer_eq_comap_stabilizer]
    exact Nat.card_congr ⟨fun g => ⟨ConjAct.toConjAct g.1, g.2⟩, fun g => ⟨ConjAct.ofConjAct g.1, g.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e, h]; rfl

lemma TT_conj (q : ℕ) (H : Type) [Group H] (g : ConjAct H) (v : H) :
    TT q (Subgroup.centralizer ({g • v} : Set H)) = TT q (Subgroup.centralizer ({v} : Set H)) := by
  rw [TT_centralizer, TT_centralizer]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj (ConjAct.ofConjAct g)).toEquiv ?_)
  intro u
  have h1 : orderOf (MulAut.conj (ConjAct.ofConjAct g) u) = orderOf u := MulEquiv.orderOf_eq _ u
  have h2 : g • v = MulAut.conj (ConjAct.ofConjAct g) v := ConjAct.smul_eq_mulAut_conj g v
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [h1, h2]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, b.map _⟩
  · rintro ⟨a, b⟩
    refine ⟨a, ?_⟩
    have h := b.eq
    rw [← map_mul, ← map_mul] at h
    exact (MulAut.conj (ConjAct.ofConjAct g)).injective h

lemma orderOf_smul_conj (H : Type) [Group H] (g : ConjAct H) (v : H) : orderOf (g • v) = orderOf v := by
  rw [ConjAct.smul_eq_mulAut_conj]; exact MulEquiv.orderOf_eq _ v

/-- central elements of order prime to `q` -/
def Zq (q : ℕ) (hq : q.Prime) (H : Type) [Group H] : Subgroup H where
  carrier := {v | v ∈ Subgroup.center H ∧ ¬ q ∣ orderOf v}
  one_mem' := ⟨one_mem _, by simpa using hq.one_lt.ne'⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun h => ?_⟩
    have hc : Commute a b := (Subgroup.mem_center_iff.1 ha b).symm
    have := h.trans (hc.orderOf_mul_dvd_mul_orderOf)
    rcases (Nat.Prime.dvd_mul hq).1 this with h|h
    · exact ha' h
    · exact hb' h
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨inv_mem ha, by rwa [orderOf_inv]⟩

lemma Zq_card {q : ℕ} (hq : q.Prime) (H : Type) [Group H] [Finite H] : ¬ q ∣ Nat.card (Zq q hq H) := by
  intro h
  have := Fact.mk hq
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q h
  apply x.2.2
  rw [Subgroup.orderOf_coe, hx]

open Classical in
/-- the prime power (Sylow) case of Frobenius's theorem -/
lemma frob {q : ℕ} (hq : q.Prime) : ∀ n, ∀ (H : Type) [Group H] [Finite H], Nat.card H = n →
    q^((Nat.card H).factorization q) ∣ TT q H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ hn
  have := Fintype.ofFinite H
  set N := q^((Nat.card H).factorization q) with hN
  have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have h1 := card_eq_sum_TT hq H
  set f : H → ℕ := fun v => if q ∣ orderOf v then 0 else TT q (Subgroup.centralizer ({v} : Set H)) with hf
  have h2 : ∑ v, f v = ∑ v, (if v ∈ Subgroup.center H then f v else 0) + ∑ v, (if v ∈ Subgroup.center H then 0 else f v) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> simp
  have h3 : N ∣ ∑ v, (if v ∈ Subgroup.center H then 0 else f v) := by
    rw [sum_orbits (G := ConjAct H)]
    · refine Finset.dvd_sum fun w _ => ?_
      split_ifs with hc
      · simp
      · simp only [hf]
        split_ifs with hd
        · simp
        · set v := w.out
          have hlt : Nat.card (Subgroup.centralizer ({v} : Set H)) < n := by
            rw [← hn]
            refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)) fun he => hc ?_
            have := Subgroup.eq_top_of_card_eq _ he
            rw [Subgroup.mem_center_iff]
            intro g
            have : g ∈ Subgroup.centralizer ({v} : Set H) := by rw [this]; trivial
            exact Subgroup.mem_centralizer_singleton_iff.1 this
          have i1 := ih _ hlt (Subgroup.centralizer ({v} : Set H)) rfl
          have i2 := card_orbit_conj H v
          have hc0 : Nat.card (Subgroup.centralizer ({v} : Set H)) ≠ 0 := Nat.card_pos.ne'
          have ho0 : Nat.card (MulAction.orbit (ConjAct H) v) ≠ 0 := by intro h; rw [h, zero_mul] at i2; exact hH0 i2.symm
          rw [smul_eq_mul, hN, ← i2, Nat.factorization_mul ho0 hc0, Finsupp.add_apply, pow_add]
          exact mul_dvd_mul (Nat.ordProj_dvd _ _) i1
    · intro g v
      have : g • v ∈ Subgroup.center H ↔ v ∈ Subgroup.center H := by
        rw [ConjAct.smul_eq_mulAut_conj]
        constructor
        · intro h
          have := (inferInstance : (Subgroup.center H).Normal).conj_mem _ h (ConjAct.ofConjAct g)⁻¹
          simpa [mul_assoc] using this
        · intro h
          exact (inferInstance : (Subgroup.center H).Normal).conj_mem _ h _
      simp only [hf, this, orderOf_smul_conj, TT_conj]
  have h4 : ∑ v, (if v ∈ Subgroup.center H then f v else 0) = Nat.card (Zq q hq H) * TT q H := by
    have : ∀ v ∈ Finset.univ, (if v ∈ Subgroup.center H then f v else 0) = if v ∈ Zq q hq H then TT q H else 0 := by
      intro v _
      have e : v ∈ Zq q hq H ↔ v ∈ Subgroup.center H ∧ ¬ q ∣ orderOf v := Iff.rfl
      by_cases hc : v ∈ Subgroup.center H
      · simp only [hf, e, hc, true_and, if_true]
        split_ifs with hd
        · rfl
        · rw [TT_centralizer]; unfold TT
          refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
          simp only [and_iff_left_iff_imp]
          intro _; exact Subgroup.mem_center_iff.1 hc u
      · simp [e, hc]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h5 : N ∣ Nat.card H := Nat.ordProj_dvd _ _
  rw [h1, h2, h4] at h5
  have h6 := (Nat.dvd_add_left h3).1 h5
  exact (((Nat.Prime.coprime_iff_not_dvd hq).2 (Zq_card hq H)).pow_left _).dvd_of_dvd_mul_left h6

end CycEdge
namespace CycEdge
open Finset
open scoped Pointwise

lemma gens_card {H : Type} [Group H] [Fintype H] [DecidableEq (Subgroup H)] (U : Subgroup H) (hU : IsCyclic U) :
    ((Finset.univ : Finset H).filter (fun u => Subgroup.zpowers u = U)).card = Nat.totient (Nat.card U) := by
  classical
  have := Fintype.ofFinite U
  have h := IsCyclic.card_orderOf_eq_totient (α := U) (d := Nat.card U) (by rw [Nat.card_eq_fintype_card])
  rw [← h]
  symm
  refine Finset.card_bij (fun u _ => (u : H)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]; exact u.2
    · rw [Nat.card_zpowers, Subgroup.orderOf_coe, hu]
  · intro a _ b _ h; exact Subtype.ext h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨⟨u, by rw [← hu]; exact Subgroup.mem_zpowers u⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Subgroup.orderOf_coe]; change orderOf u = _
    rw [← Nat.card_zpowers, hu]

open Classical in
/-- cyclic subgroups of order `d` -/
def Cy (H : Type) [Group H] (d : ℕ) (U : Subgroup H) : Prop := IsCyclic U ∧ Nat.card U = d

open Classical in
lemma gen_sum {H : Type} [Group H] [Fintype H] {M : Type*} [CommSemiring M] (d : ℕ) (g : Subgroup H → M) :
    ∑ u : H, (if orderOf u = d then g (Subgroup.zpowers u) else 0) =
      (Nat.totient d : M) * ∑ U : Subgroup H, if Cy H d U then g U else 0 := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun u : H => Subgroup.zpowers u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have h1 : ∀ u ∈ Finset.univ.filter (fun u : H => Subgroup.zpowers u = U),
      (if orderOf u = d then g (Subgroup.zpowers u) else 0) = if Cy H d U then g U else 0 := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    subst hu
    have : Cy H d (Subgroup.zpowers u) ↔ orderOf u = d := by
      unfold Cy; rw [Nat.card_zpowers]; simp; intro _; infer_instance
    simp only [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_const]
  split_ifs with h
  · rw [gens_card U h.1, h.2, nsmul_eq_mul]
  · simp

lemma orbit_centralizer {q : ℕ} (hq : q.Prime) {H : Type} [Group H] [Finite H] {i : ℕ} (U : Subgroup H)
    (hU : Cy H (q^(i+1)) U) :
    rough q (Nat.card (MulAction.orbit (ConjAct H) U)) * rough q (Nat.card (Subgroup.centralizer (U : Set H)))
      = rough q (Nat.card H) := by
  have h1 := card_orbit_stab (G := ConjAct H) U
  have h2 : Nat.card (MulAction.stabilizer (ConjAct H) U) = Nat.card (Subgroup.normalizer (U : Set H)) := by
    refine Nat.card_congr (Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv fun g => ?_)
    rw [MulAction.mem_stabilizer_iff]
    change _ ↔ ConjAct.ofConjAct g ∈ Subgroup.normalizer (U : Set H)
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro h x
      have := Subgroup.smul_mem_pointwise_smul_iff (a := g) (S := U) (x := x)
      rw [h, ConjAct.smul_def] at this
      exact this.symm
    · intro h
      ext x
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, h, ConjAct.smul_def]
      simp [mul_assoc]
  have := hU.1
  have h3 : Nat.card (Subgroup.normalizer (U : Set H)) = Nat.card (Subgroup.centralizer (U : Set H)) * Nat.card U.normalizerMonoidHom.range := by
    rw [← Subgroup.index_ker, ← Subgroup.card_mul_index U.normalizerMonoidHom.ker, Subgroup.normalizerMonoidHom_ker]
    congr 1
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer _)).toEquiv)
  have h4 : Nat.card U.normalizerMonoidHom.range ∣ q^i*(q-1) := by
    have := Subgroup.card_subgroup_dvd_card U.normalizerMonoidHom.range
    rwa [IsCyclic.card_mulAut, hU.2, Nat.totient_prime_pow_succ hq] at this
  have h5 : rough q (Nat.card U.normalizerMonoidHom.range) = 1 := by
    apply rough_eq_one
    intro r hr hrd
    rcases (Nat.Prime.dvd_mul hr).1 (hrd.trans h4) with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow h)).le
    · have := hq.two_le
      exact (Nat.le_of_dvd (by omega) h).trans (by omega)
  have hH0 : Nat.card (ConjAct H) ≠ 0 := by change Nat.card H ≠ 0; exact Nat.card_pos.ne'
  have e : Nat.card (ConjAct H) = Nat.card H := rfl
  rw [← e, ← h1, rough_mul q (left_ne_zero_of_mul (h1 ▸ hH0)) (right_ne_zero_of_mul (h1 ▸ hH0)), h2, h3,
    rough_mul q Nat.card_pos.ne' Nat.card_pos.ne', h5, mul_one]

abbrev Orb (H : Type) [Group H] := MulAction.orbitRel.Quotient (ConjAct H) (Subgroup H)

/-- orbit size -/
noncomputable def oz {H : Type} [Group H] (w : Orb H) : ℕ := Nat.card (MulAction.orbit (ConjAct H) w.out)

lemma oz_ne_zero {H : Type} [Group H] [Finite H] (w : Orb H) : oz w ≠ 0 := by
  unfold oz
  have : Nonempty (MulAction.orbit (ConjAct H) w.out) := ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
  exact Nat.card_pos.ne'

lemma Cy_smul {H : Type} [Group H] (d : ℕ) (g : ConjAct H) (U : Subgroup H) : Cy H d (g • U) ↔ Cy H d U := by
  unfold Cy
  have e := (Subgroup.equivSMul g U)
  rw [← Nat.card_congr e.toEquiv]
  have : IsCyclic U ↔ IsCyclic (g • U : Subgroup H) := e.isCyclic
  rw [this]

lemma cent_smul {H : Type} [Group H] (g : ConjAct H) (U : Subgroup H) :
    Nat.card (Subgroup.centralizer ((g • U : Subgroup H) : Set H)) = Nat.card (Subgroup.centralizer (U : Set H)) := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj (ConjAct.ofConjAct g)).toEquiv ?_)
  intro x
  rw [Subgroup.mem_centralizer_iff]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [← ConjAct.smul_eq_mulAut_conj, Subgroup.mem_centralizer_iff]
  constructor
  · intro h y hy
    have h1 := h (g⁻¹ • y) (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.1 hy)
    have := congrArg (g • ·) h1
    simpa [smul_mul'] using this
  · intro h y hy
    have h1 := h (g • y) (Subgroup.smul_mem_pointwise_smul_iff.2 hy)
    rw [← smul_mul', ← smul_mul'] at h1
    exact smul_left_cancel g h1

open Classical in
/-- the orbits of cyclic subgroups of order `d` -/
noncomputable def orbs (H : Type) [Group H] [Finite H] (d : ℕ) : Finset (Orb H) :=
  haveI := Fintype.ofFinite (Orb H)
  Finset.univ.filter (fun w => Cy H d w.out)

open Classical in
lemma sum_Cy {H : Type} [Group H] [Fintype H] {M : Type*} [CommSemiring M] (d : ℕ) (g : ℕ → M) :
    ∑ U : Subgroup H, (if Cy H d U then g (Nat.card (Subgroup.centralizer (U : Set H))) else 0) =
      ∑ w ∈ orbs H d, (oz w : M) * g (Nat.card (Subgroup.centralizer ((w.out : Subgroup H) : Set H))) := by
  rw [sum_orbits (G := ConjAct H)]
  · unfold orbs
    rw [Finset.sum_filter]
    refine Finset.sum_congr (by ext; simp) fun w _ => ?_
    split_ifs
    · rw [nsmul_eq_mul]; rfl
    · simp
  · intro c U
    simp only [Cy_smul, cent_smul]

open Classical in
lemma level_sum {H : Type} [Group H] [Fintype H] {M : Type*} [CommSemiring M] (d : ℕ) (g : ℕ → M) :
    ∑ u : H, (if orderOf u = d then g (Nat.card (Subgroup.centralizer ({u} : Set H))) else 0) =
      (Nat.totient d : M) * ∑ w ∈ orbs H d, (oz w : M) * g (Nat.card (Subgroup.centralizer ((w.out : Subgroup H) : Set H))) := by
  rw [← sum_Cy]
  refine Eq.trans ?_ (gen_sum d (fun U : Subgroup H => g (Nat.card (Subgroup.centralizer (U : Set H)))))
  refine Finset.sum_congr rfl fun u _ => ?_
  have : Subgroup.centralizer ((Subgroup.zpowers u : Subgroup H) : Set H) = Subgroup.centralizer ({u} : Set H) := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  rw [this]

open Classical in
lemma level_card {H : Type} [Group H] [Fintype H] (d : ℕ) :
    ((Finset.univ : Finset H).filter (fun u => orderOf u = d)).card = Nat.totient d * ∑ w ∈ orbs H d, oz w := by
  have := level_sum (H := H) (M := ℕ) d (fun _ => 1)
  simp only [mul_one, Nat.cast_id] at this
  rw [← this, Finset.card_filter]

lemma orbs_nonempty {H : Type} [Group H] [Finite H] {d : ℕ} (u : H) (hu : orderOf u = d) : (orbs H d).Nonempty := by
  classical
  have := Fintype.ofFinite H
  have h := level_card (H := H) d
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  rw [hc, Finset.sum_empty, mul_zero, Finset.card_eq_zero] at h
  have : u ∈ (Finset.univ : Finset H).filter (fun u => orderOf u = d) := by simp [hu]
  rw [h] at this; simp at this

lemma orbs_Cy {H : Type} [Group H] [Finite H] {d : ℕ} {w : Orb H} (hw : w ∈ orbs H d) : Cy H d w.out := by
  classical
  unfold orbs at hw
  exact (Finset.mem_filter.1 hw).2

/-- existence of the top level -/
lemma top_level {q : ℕ} (hq : q.Prime) (H : Type) [Group H] [Finite H] :
    ∃ b k, (Nat.card H).factorization q = b + k ∧ (∃ g : H, orderOf g = q^b) ∧
      ∀ (u : H) (i : ℕ), orderOf u = q^i → i ≤ b := by
  have := Fact.mk hq
  obtain ⟨g, hg⟩ := Nat.Prime.exists_orderOf_eq_pow_factorization_exponent H hq
  have he : Monoid.exponent H ≠ 0 := Monoid.exponent_ne_zero_of_finite
  refine ⟨(Monoid.exponent H).factorization q, (Nat.card H).factorization q - (Monoid.exponent H).factorization q, ?_, ⟨g, hg⟩, ?_⟩
  · have : (Monoid.exponent H).factorization q ≤ (Nat.card H).factorization q :=
      (Nat.factorization_le_iff_dvd he Nat.card_pos.ne').2 Group.exponent_dvd_nat_card q
    omega
  · intro u i hu
    have : q^i ∣ Monoid.exponent H := hu ▸ Monoid.order_dvd_exponent u
    exact (hq.pow_dvd_iff_le_factorization he).1 this

lemma level_exists {q : ℕ} {H : Type} [Group H] {g : H} {b j : ℕ} (hq : q.Prime)
    (hg : orderOf g = q^b) (hj : j ≤ b) : ∃ u : H, orderOf u = q^j := by
  refine ⟨g^(q^(b-j)), ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hq.ne_zero) (by rw [hg]; exact pow_dvd_pow _ (by omega)), hg,
    Nat.pow_div (by omega) hq.pos]
  congr 1; omega

lemma isQ_sum {q : ℕ} (hq : q.Prime) {H : Type} [Group H] [Fintype H] {b : ℕ} {M : Type*} [AddCommMonoid M]
    (hb : ∀ (u : H) (i : ℕ), orderOf u = q^i → i ≤ b) (f : H → M) [DecidablePred (IsQ q)] :
    ∑ u : H, (if IsQ q (orderOf u) then f u else 0) = ∑ i ∈ range b, ∑ u : H, if orderOf u = q^(i+1) then f u else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have h1 := hb u _ hi
    rw [Finset.sum_eq_single_of_mem i (by simp; omega)]
    · rw [if_pos hi]
    · intro j _ hj
      rw [if_neg]
      intro h2; rw [hi] at h2
      exact hj (by have := Nat.pow_right_injective hq.two_le h2; omega)
  · symm; apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]; intro h2; exact h ⟨i, h2⟩

lemma TT_eq {q : ℕ} (hq : q.Prime) {H : Type} [Group H] [Finite H] {b : ℕ}
    (hb : ∀ (u : H) (i : ℕ), orderOf u = q^i → i ≤ b) :
    TT q H = 1 + ∑ i ∈ range b, q^i*(q-1) * ∑ w ∈ orbs H (q^(i+1)), oz w := by
  classical
  have := Fintype.ofFinite H
  have h1 : TT q H = ∑ u : H, ((if u = 1 then 1 else 0) + if IsQ q (orderOf u) then 1 else 0) := by
    unfold TT
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u = 1
    · subst h
      have : ¬ IsQ q (orderOf (1:H)) := by
        rintro ⟨i, hi⟩; rw [orderOf_one] at hi
        have := Nat.one_lt_pow (n := i+1) (by omega) hq.one_lt
        omega
      simp only [this, if_true, if_false]
      rw [if_pos ⟨0, by simp⟩]
    · rw [if_neg h, zero_add]
      have : (∃ i, orderOf u = q^i) ↔ IsQ q (orderOf u) := by
        constructor
        · rintro ⟨i, hi⟩
          cases i with
          | zero => exact absurd (orderOf_eq_one_iff.1 (by simpa using hi)) h
          | succ i => exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
      simp only [this]
  rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), isQ_sum hq hb]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.totient_prime_pow_succ hq, ← level_card, Finset.card_filter]

/-- main orbit estimate -/
lemma local_est {q : ℕ} (hq : q.Prime) {H : Type} [Group H] [Finite H] {b : ℕ}
    (hb : ∀ (u : H) (i : ℕ), orderOf u = q^i → i ≤ b) {α β : ℚ} (hβ : 0 ≤ β) (hab : β ≤ α)
    [DecidablePred (IsQ q)] :
    Wt α β (rough q (Nat.card H)) * ∑ i ∈ range b, ∑ w ∈ orbs H (q^(i+1)), (oz w : ℚ) / Wt 1 1 (rough q (oz w)) ≤
    gsum H (fun u => if IsQ q (orderOf u) then
      Wt α β (rough q (Nat.card (Subgroup.centralizer ({u} : Set H)))) / Nat.totient (orderOf u) else 0) := by
  classical
  have := Fintype.ofFinite H
  rw [gsum_eq, isQ_sum hq hb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ∀ u : H, (if orderOf u = q^(i+1) then Wt α β (rough q (Nat.card (Subgroup.centralizer ({u} : Set H)))) / (Nat.totient (orderOf u) : ℚ) else 0)
      = (if orderOf u = q^(i+1) then (fun n => Wt α β (rough q n) / (Nat.totient (q^(i+1)) : ℚ)) (Nat.card (Subgroup.centralizer ({u} : Set H))) else 0) := by
    intro u; split_ifs with h
    · rw [h]
    · rfl
  rw [(Finset.sum_congr rfl fun u _ => (h1 u).trans (if_congr Iff.rfl rfl rfl)).trans
    (level_sum (H := H) (M := ℚ) (q^(i+1)) (fun n => Wt α β (rough q n) / (Nat.totient (q^(i+1)) : ℚ))), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  have h2 := orbit_centralizer hq _ (orbs_Cy hw)
  have h3 : rough q (Nat.card H) = rough q (oz w) * rough q (Nat.card (Subgroup.centralizer ((w.out : Subgroup H) : Set H))) := h2.symm
  have hφ : (0:ℚ) < Nat.totient (q^(i+1)) := by exact_mod_cast Nat.totient_pos.2 (pow_pos hq.pos _)
  have hW := Wr_pos q (oz w)
  have hs := Wt_submul hβ hab (u := rough q (oz w)) (v := rough q (Nat.card (Subgroup.centralizer ((w.out : Subgroup H) : Set H))))
  rw [← h3] at hs
  have hz : (0:ℚ) ≤ oz w := by positivity
  have e : (Nat.totient (q^(i+1)) : ℚ) * ((oz w:ℚ) * (Wt α β (rough q (Nat.card (Subgroup.centralizer ((w.out : Subgroup H) : Set H)))) / Nat.totient (q^(i+1))))
      = (oz w:ℚ) * Wt α β (rough q (Nat.card (Subgroup.centralizer ((w.out : Subgroup H) : Set H)))) := by
    field_simp
  rw [e, mul_div_assoc', div_le_iff₀ hW]
  nlinarith [mul_le_mul_of_nonneg_left hs hz]

lemma local_odd {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) {H : Type} [Group H] [Finite H] {α β : ℚ} (hβ : 0 ≤ β) (hab : β ≤ α)
    [DecidablePred (IsQ q)] :
    ((Nat.card H).factorization q : ℚ) * Wt α β (rough q (Nat.card H)) ≤
    gsum H (fun u => if IsQ q (orderOf u) then
      Wt α β (rough q (Nat.card (Subgroup.centralizer ({u} : Set H)))) / Nat.totient (orderOf u) else 0) := by
  obtain ⟨b, k, hbk, ⟨g, hg⟩, hb⟩ := top_level hq H
  refine le_trans ?_ (local_est hq hb hβ hab)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Wt_nonneg (hβ.trans hab) hβ _)
  have hne : ∀ i < b, (orbs H (q^(i+1))).Nonempty := fun i hi => by
    obtain ⟨u, hu⟩ := level_exists (j := i+1) hq hg hi
    exact orbs_nonempty u hu
  have h1 := num_odd (p := q) (b := b) (k := k) hq3 (by rintro rfl; revert hq; decide) (fun i => ∑ w ∈ orbs H (q^(i+1)), oz w)
    (fun i => ∑ w ∈ orbs H (q^(i+1)), c3 (oz w)) (fun i hi => G3_sum _ (hne i hi) _ (fun w _ => oz_ne_zero w))
    (fun i hi => by
      obtain ⟨w, hw⟩ := hne i hi
      have h2 := Finset.single_le_sum (f := fun w => oz w) (fun _ _ => Nat.zero_le _) hw
      have := oz_ne_zero w
      omega)
    (by rw [← TT_eq hq hb, ← hbk]; exact frob hq _ H rfl)
  rw [hbk]
  refine h1.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ => ?_)
  unfold c3
  refine div_le_div_of_nonneg_left (by positivity) (Wr_pos _ _) ?_
  exact Wt_mono_dvd (by norm_num) (by norm_num) (rough_ne_zero _ _) (rough_dvd_rough hq3)

/-- the odd lemma: lower bound by the cyclic group for the part of `H` with primes `> p`, `p ≥ 2` -/
lemma S_ge (N : ℕ) : ∀ k p, 2 ≤ p → N ≤ p + k → ∀ (H : Type) [Group H] [Finite H], Nat.card H ≤ N →
    ∀ α β : ℚ, 0 ≤ α → 0 ≤ β → Wt α β (rough p (Nat.card H)) ≤ S α β p H := by
  intro k
  induction k with
  | zero =>
    intro p hp hN H _ _ hH α β hα hβ
    classical
    have := Fintype.ofFinite H
    rw [rough_eq_one (fun q _ hq => (Nat.le_of_dvd Nat.card_pos hq).trans (by omega)), Wt_one]
    unfold S
    rw [gsum_eq]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun x _ => ?_) (Finset.mem_univ (1:H)))
    · have : IsR p (orderOf (1:H)) := by
        intro q hq hd; rw [orderOf_one] at hd; exact absurd (Nat.dvd_one.1 hd) hq.one_lt.ne'
      rw [if_pos this]; simp [hf, om]
    · split_ifs
      · exact hf_nonneg hα hβ _
      · exact le_rfl
  | succ k ih =>
    intro p hp hN H _ _ hH α β hα hβ
    have h0 := ih (p+1) (by omega) (by omega) H hH α β hα hβ
    by_cases hq : (p+1).Prime
    · classical
      rw [S_step α β hq, rough_step_prime hq, Wt_prime_pow_mul _ _ hq (not_dvd_rough hq)]
      refine add_le_add h0 ((local_odd hq (by omega) hβ (by linarith)).trans ?_)
      have := Fintype.ofFinite H
      rw [gsum_eq, gsum_eq]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h : IsQ (p+1) (orderOf u)
      · rw [if_pos h, if_pos h]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact ih (p+1) (by omega) (by omega) _
          ((Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)).trans hH) _ _ (by linarith) hβ
      · rw [if_neg h, if_neg h]
    · rw [S_step_not α β hq, rough_step_not_prime hq]; exact h0

lemma S_ge' {p : ℕ} (hp : 2 ≤ p) (H : Type) [Group H] [Finite H] {α β : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Wt α β (rough p (Nat.card H)) ≤ S α β p H :=
  S_ge (Nat.card H) (Nat.card H) p hp (by omega) H le_rfl α β hα hβ

end CycEdge
namespace CycEdge
open Finset
open scoped Pointwise

/-- no nontrivial normal 2-subgroup -/
def H0 (G : Type) [Group G] : Prop := ∀ D : Subgroup G, D.Normal → IsPGroup 2 D → D = ⊥

lemma lemX {G : Type} [Group G] [Finite G] (h0 : H0 G) (K V : Subgroup G) [hK : K.Normal]
    (hV : V ≤ K) (hKV : K ≤ Subgroup.normalizer (V : Set G)) (hp : IsPGroup 2 V) : V = ⊥ := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  set Q : Subgroup G → Prop := fun M => M ≤ K ∧ K ≤ Subgroup.normalizer (M : Set G) ∧ IsPGroup 2 M with hQ
  have q0 : Q ⊥ := ⟨bot_le, fun k _ => by
    rw [Subgroup.mem_normalizer_iff]; intro h; simp [Subgroup.mem_bot, conj_eq_one_iff], IsPGroup.of_bot⟩
  have qs : ∀ M N, Q M → Q N → Q (M ⊔ N) := by
    rintro M N ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨sup_le a1 b1, ?_, a3.to_sup_of_normal_right' b3 (a1.trans b2)⟩
    intro k hk
    have e1 := Subgroup.mem_normalizer_iff_map_conj_eq.1 (a2 hk)
    have e2 := Subgroup.mem_normalizer_iff_map_conj_eq.1 (b2 hk)
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_sup, e1, e2]
  set D := (Finset.univ.filter Q).sup id with hD
  have qD : Q D := Finset.sup_induction (p := Q) q0 (fun a ha b hb => qs a b ha hb)
    (fun M hM => (Finset.mem_filter.1 hM).2)
  have hle : ∀ M, Q M → M ≤ D := fun M hM => Finset.le_sup (f := id) (by simp [hM])
  have hn : D.Normal := by
    constructor
    intro x hx g
    have : Q (D.map (MulAut.conj g).toMonoidHom) := by
      obtain ⟨a1, a2, a3⟩ := qD
      refine ⟨?_, ?_, a3.map _⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hK.conj_mem _ (a1 hy) g
      · intro k hk
        have hk' : g⁻¹ * k * g ∈ K := by simpa using hK.conj_mem _ hk g⁻¹
        have h1 := Subgroup.mem_normalizer_iff_map_conj_eq.1 (a2 hk')
        rw [Subgroup.mem_normalizer_iff_map_conj_eq]
        conv_rhs => rw [← h1]
        rw [Subgroup.map_map, Subgroup.map_map]
        congr 1
        ext y; simp [mul_assoc]
    exact hle _ this ⟨x, hx, rfl⟩
  have := h0 D hn qD.2.2
  rw [eq_bot_iff, ← this]
  exact hle V ⟨hV, hKV, hp⟩

lemma oz_ne_one {G : Type} [Group G] [Finite G] (h0 : H0 G) {i : ℕ} {w : Orb G} (hw : w ∈ orbs G (2^(i+1))) :
    oz w ≠ 1 := by
  intro h
  have hC := orbs_Cy hw
  set U := w.out
  have hstab : ∀ g : ConjAct G, g • U = U := by
    intro g
    have : Subsingleton (MulAction.orbit (ConjAct G) U) := (Nat.card_eq_one_iff_unique.1 h).1
    have := Subsingleton.elim (⟨g • U, MulAction.mem_orbit _ g⟩ : MulAction.orbit (ConjAct G) U) ⟨U, MulAction.mem_orbit_self _⟩
    exact congrArg Subtype.val this
  have hn : U.Normal := by
    constructor
    intro x hx g
    have := Subgroup.smul_mem_pointwise_smul (m := x) (ConjAct.toConjAct g) U hx
    rwa [hstab, ConjAct.smul_def] at this
  have := h0 U hn (IsPGroup.of_card hC.2)
  have h2 := hC.2
  rw [this, Subgroup.card_bot] at h2
  have := Nat.one_lt_pow (n := i+1) (by omega) Nat.one_lt_two
  omega

lemma perm3 {X : Type*} (h : Nat.card X = 3) (σ : Equiv.Perm X) (x : X) (hx : σ x = x) : σ^2 = 1 := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have e := Finite.equivFinOfCardEq h
  have key : ∀ (τ : Equiv.Perm (Fin 3)) (a : Fin 3), τ a = a → τ * τ = 1 := by decide
  have h1 := key (e.permCongr σ) (e x) (by simp [Equiv.permCongr_apply, hx])
  ext y
  have := congrArg (fun τ => τ (e y)) h1
  simpa [Equiv.permCongr_apply, sq] using this

lemma oz_ne_three {G : Type} [Group G] [Finite G] (h0 : H0 G) {i : ℕ} (hi : i ≠ 0) {w : Orb G}
    (hw : w ∈ orbs G (2^(i+1))) : oz w ≠ 3 := by
  intro h
  have hC := orbs_Cy hw
  set U := w.out
  obtain ⟨⟨u, hu⟩, hgen⟩ := hC.1.exists_generator
  have hgen' : ∀ x ∈ U, ∃ n : ℤ, u^n = x := by
    intro x hx
    obtain ⟨n, hn⟩ := hgen ⟨x, hx⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  let φ : ConjAct G →* Equiv.Perm (MulAction.orbit (ConjAct G) U) := MulAction.toPermHom _ _
  let K' := φ.ker.comap (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom
  have hK : K'.Normal := inferInstance
  have hmem : ∀ k, k ∈ K' ↔ φ (ConjAct.toConjAct k) = 1 := fun k => Iff.rfl
  have hfix : ∀ k ∈ K', ConjAct.toConjAct k • U = U := by
    intro k hk
    have := congrArg (fun σ => (σ ⟨U, MulAction.mem_orbit_self _⟩ : MulAction.orbit (ConjAct G) U).1) ((hmem k).1 hk)
    simpa [φ] using this
  have huU : ConjAct.toConjAct u • U = U := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
    simp only [ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    constructor
    · intro hx
      have := U.mul_mem (U.mul_mem hu hx) (U.inv_mem hu)
      simpa [mul_assoc] using this
    · intro hx; exact U.mul_mem (U.mul_mem (U.inv_mem hu) hx) hu
  have h2 : u^2 ∈ K' := by
    rw [hmem, map_pow, map_pow]
    apply perm3 h _ ⟨U, MulAction.mem_orbit_self _⟩
    apply Subtype.ext
    simpa [φ] using huU
  have hV := lemX h0 K' (Subgroup.zpowers (u^2)) (by rwa [Subgroup.zpowers_le]) (by
      intro k hk
      rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
      have hkU := hfix k hk
      have h3 : k * u * k⁻¹ ∈ U := by
        have := Subgroup.smul_mem_pointwise_smul (m := u) (ConjAct.toConjAct k) U hu
        rwa [hkU, ConjAct.smul_def] at this
      obtain ⟨n, hn⟩ := hgen' _ h3
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le]
        refine ⟨n, ?_⟩
        change (u^2)^n = (MulAut.conj k) (u^2)
        rw [map_pow]
        change _ = (k*u*k⁻¹)^2
        rw [← hn, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      · rw [Nat.card_zpowers, Nat.card_zpowers]
        exact (MulEquiv.orderOf_eq (MulAut.conj k) (u^2)).ge)
    ((IsPGroup.of_card hC.2).to_le (by rw [Subgroup.zpowers_le]; exact U.pow_mem hu 2))
  rw [Subgroup.zpowers_eq_bot] at hV
  have h4 : orderOf u = 2^(i+1) := by
    rw [← hC.2, ← Nat.card_zpowers]
    congr 1
    have : Subgroup.zpowers u = U := by
      apply le_antisymm
      · rwa [Subgroup.zpowers_le]
      · intro x hx; exact hgen' x hx
    rw [this]
  have h5 := orderOf_dvd_of_pow_eq_one hV
  rw [h4] at h5
  have h6 := Nat.le_of_dvd (by norm_num) h5
  have : 2^2 ≤ 2^(i+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end CycEdge
namespace CycEdge
open Finset
open scoped Pointwise

lemma isPow_iff {G : Type} [Group G] (P : Subgroup G) (hP : IsPGroup 2 P) {x : G} (hx : x ∈ P) :
    ∃ i, orderOf x = 2^i := by
  have := Fact.mk Nat.prime_two
  obtain ⟨i, hi⟩ := (IsPGroup.iff_orderOf.1 hP) ⟨x, hx⟩
  exact ⟨i, by rwa [← Subgroup.orderOf_coe] at hi⟩

/-- if `D` is a 2-subgroup normalized by all 2-elements, then it is trivial -/
lemma lemY {G : Type} [Group G] [Finite G] (h0 : H0 G) (D : Subgroup G) (hD : IsPGroup 2 D)
    (h : ∀ x : G, (∃ i, orderOf x = 2^i) → x ∈ Subgroup.normalizer (D : Set G)) : D = ⊥ := by
  have : (Subgroup.closure {x : G | ∃ i, orderOf x = 2^i}).Normal := by
    constructor
    intro x hx g
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      apply Subgroup.subset_closure
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, by rw [← hi]; exact MulEquiv.orderOf_eq (MulAut.conj g) x⟩
    | one => simp
    | mul x y _ _ hx hy =>
      have := mul_mem hx hy
      simpa [mul_assoc] using this
    | inv x _ hx =>
      have := inv_mem hx
      simpa [mul_assoc] using this
  exact lemX h0 (Subgroup.closure {x : G | ∃ i, orderOf x = 2^i}) D
    (fun x hx => Subgroup.subset_closure (isPow_iff D hD hx))
    ((Subgroup.closure_le _).2 h) hD

open Classical in
/-- with no normal 2-subgroup there are at least three times as many 2-elements as in a Sylow subgroup -/
lemma TT_ge {G : Type} [Group G] [Finite G] (h0 : H0 G) (ha : 2 ≤ (Nat.card G).factorization 2) :
    3 * 2^((Nat.card G).factorization 2) ≤ TT 2 G := by
  have := Fact.mk Nat.prime_two
  have := Fintype.ofFinite G
  set a := (Nat.card G).factorization 2 with hadef
  set T : Finset G := Finset.univ.filter (fun u => ∃ i, orderOf u = 2^i) with hT
  have hTT : TT 2 G = T.card := by
    unfold TT; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hSc : ∀ P : Sylow 2 G, Nat.card P = 2^a := fun P => P.card_eq_multiplicity
  let F : Subgroup G → Finset G := fun P => Finset.univ.filter (fun x => x ∈ P)
  have hFc : ∀ P : Subgroup G, (F P).card = Nat.card P := fun P => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hFT : ∀ P : Sylow 2 G, F P ⊆ T := by
    intro P x hx
    simp only [F, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact isPow_iff _ P.isPGroup' hx
  have h2a : 0 < 2^a := by positivity
  have h4a : 2^a = 4 * 2^(a-2) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have hne : ∀ P : Sylow 2 G, ∀ D : Subgroup G, 2 ≤ Nat.card D → D ≠ ⊥ := by
    rintro P D hD rfl; rw [Subgroup.card_bot] at hD; omega
  rw [hTT]
  have hdvd : 2^a ∣ T.card := by rw [← hTT]; exact frob Nat.prime_two _ G rfl
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  -- P is not the set of all 2-elements
  have hnt : ∀ Q : Sylow 2 G, ∃ x ∈ T, x ∉ F Q := by
    intro Q
    by_contra hc
    push Not at hc
    refine hne Q Q (by rw [hSc Q]; omega) (lemY h0 Q Q.isPGroup' fun x hx => ?_)
    have : x ∈ F Q := hc x (by simp [hT, hx])
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Subgroup.le_normalizer this
  have hin : ∀ x ∈ T, ∃ Q : Sylow 2 G, x ∈ F Q := by
    intro x hx
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (p := 2) (n := i) (by rw [Nat.card_zpowers, hi]) : IsPGroup 2 (Subgroup.zpowers x)).exists_le_sylow
    exact ⟨Q, by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hQ (Subgroup.mem_zpowers x)⟩
  -- intersections of distinct Sylow subgroups are small
  have hint : ∀ Q R : Sylow 2 G, T.card ≤ 2*2^a → (∃ x ∈ F R, x ∉ F Q) → 4 * (F Q ∩ F R).card ≤ 2^a := by
    intro Q R hTc ⟨x, hxR, hxQ⟩
    set D : Subgroup G := (Q : Subgroup G) ⊓ R with hD
    have e : F Q ∩ F R = F D := by ext y; simp [F, hD]
    rw [e, hFc]
    have hDp : IsPGroup 2 D := Q.isPGroup'.to_inf_left
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hDp
    have hDQ : Nat.card D ∣ 2^a := by rw [← hSc Q]; exact Subgroup.card_dvd_of_le inf_le_left
    rw [hn] at hDQ ⊢
    have hna : n ≤ a := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hDQ
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hxR hxQ
    by_contra hc
    have hn1 : a ≤ n + 1 := by
      by_contra h
      apply hc
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hna' : n ≠ a := by
      intro h
      have h1 : D = R := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hn, h]; exact (hSc R).le)
      apply hxQ
      have : x ∈ D := by rw [h1]; exact hxR
      exact this.1
    have hn2 : a = n+1 := by omega
    have idx : ∀ S : Sylow 2 G, D ≤ S → (S : Subgroup G) ≤ Subgroup.normalizer (D : Set G) := by
      intro S hS
      have h1 : (D.subgroupOf S).index = 2 := by
        have h2 := Subgroup.card_mul_index (D.subgroupOf (S : Subgroup G))
        have h3 : Nat.card (D.subgroupOf (S : Subgroup G)) = 2^n := by
          rw [← hn]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS).toEquiv
        have h4 : Nat.card (S : Subgroup G) = 2^n*2 := by rw [← pow_succ, ← hn2]; exact hSc S
        rw [h3, h4] at h2
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
      have := Subgroup.normal_of_index_eq_two h1
      exact (Subgroup.normal_subgroupOf_iff_le_normalizer hS).1 this
    have nQ := idx Q inf_le_left
    have nR := idx R inf_le_right
    set M := Subgroup.normalizer (D : Set G) with hM
    -- all 2-elements lie in M
    have hTM : TT 2 M = (T.filter (fun x => x ∈ M)).card := by
      unfold TT
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun x _ => (x : G)) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro y hy
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [Subgroup.orderOf_coe]; exact ⟨hy, y.2⟩
      · intro y hy
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Subgroup.orderOf_coe]; exact hy.1
    have hdM : 2^a ∣ (T.filter (fun x => x ∈ M)).card := by
      rw [← hTM]
      refine (pow_dvd_pow 2 ?_).trans (frob Nat.prime_two _ M rfl)
      have : 2^a ∣ Nat.card M := by rw [← hSc Q]; exact Subgroup.card_dvd_of_le nQ
      exact (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 this
    have hgt : 2^a < (T.filter (fun x => x ∈ M)).card := by
      rw [← hSc Q, ← hFc]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, ?_, by simp [F, hxQ]⟩
        rw [Finset.mem_filter]
        exact ⟨hFT R (by simp [F, hxR]), nR hxR⟩
      · intro y hy
        rw [Finset.mem_filter]
        exact ⟨hFT Q hy, nQ (by simpa [F] using hy)⟩
    have hall : T.filter (fun x => x ∈ M) = T := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      obtain ⟨c, hc⟩ := hdM
      rw [hc] at hgt ⊢
      have : 2 ≤ c := by
        by_contra h
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl|rfl <;> omega
      calc T.card ≤ 2*2^a := hTc
        _ = 2^a*2 := by ring
        _ ≤ 2^a*c := Nat.mul_le_mul_left _ this
    refine hne Q D (by rw [hn]; exact Nat.le_self_pow (by omega) 2) (lemY h0 D hDp fun y hy => ?_)
    have : y ∈ T := by simp [hT, hy]
    rw [← hall, Finset.mem_filter] at this
    exact this.2
  by_contra hlt
  push Not at hlt
  have hTc : T.card ≤ 2*2^a := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc] at hlt ⊢
    have : c < 3 := by
      by_contra h
      have := Nat.mul_le_mul_left (2^a) (by omega : 3 ≤ c)
      omega
    have := Nat.mul_le_mul_left (2^a) (by omega : c ≤ 2)
    omega
  obtain ⟨x, hx, hxP⟩ := hnt P
  obtain ⟨Q, hQ⟩ := hin x hx
  have i1 := hint P Q hTc ⟨x, hQ, hxP⟩
  have cP : (F P).card = 2^a := by rw [hFc]; exact hSc P
  have cQ : (F Q).card = 2^a := by rw [hFc]; exact hSc Q
  have u1 := Finset.card_union_add_card_inter (F P) (F Q)
  have pos : 0 < (F P ∩ F Q).card := Finset.card_pos.2 ⟨1, by simp [F]⟩
  obtain ⟨y, hy, hyU⟩ : ∃ y ∈ T, y ∉ F P ∪ F Q := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (show T ⊆ F P ∪ F Q from hc)
    have h3 : (F P ∪ F Q) ⊆ T := Finset.union_subset (hFT P) (hFT Q)
    have h4 := Finset.Subset.antisymm hc h3
    have h5 : 2^a ∣ (F P ∪ F Q).card := by rw [← h4]; exact hdvd
    obtain ⟨c, hc'⟩ := h5
    have hc1 : c = 0 ∨ c = 1 ∨ 2 ≤ c := by omega
    rcases hc1 with rfl|rfl|hc1
    · omega
    · omega
    · have := Nat.mul_le_mul_left (2^a) hc1
      omega
  obtain ⟨R, hR⟩ := hin y hy
  rw [Finset.mem_union, not_or] at hyU
  have i2 := hint P R hTc ⟨y, hR, hyU.1⟩
  have i3 := hint Q R hTc ⟨y, hR, hyU.2⟩
  have cR : (F R).card = 2^a := by rw [hFc]; exact hSc R
  have u2 := Finset.card_union_add_card_inter (F P ∪ F Q) (F R)
  have u3 : ((F P ∪ F Q) ∩ F R).card ≤ (F P ∩ F R).card + (F Q ∩ F R).card := by
    rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
  have u4 := Finset.card_le_card (Finset.union_subset (Finset.union_subset (hFT P) (hFT Q)) (hFT R))
  omega

end CycEdge
namespace CycEdge
open Finset
open scoped Pointwise

noncomputable def kap (C : Type) [Group C] [Finite C] : ℚ := gsum C (fun u => 1 / (Nat.totient (orderOf u) : ℚ))

lemma kap_ge : ∀ (j : ℕ) (C : Type) [Group C] [Finite C], Nat.card C = 2^j → (j:ℚ) + 1 ≤ kap C := by
  classical
  intro j
  induction j with
  | zero =>
    intro C _ _ hC
    have := Fintype.ofFinite C
    unfold kap; rw [gsum_eq]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun x _ => by positivity) (Finset.mem_univ (1:C)))
    simp
  | succ j ih =>
    intro C _ _ hC
    have := Fintype.ofFinite C
    have := Fact.mk Nat.prime_two
    obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := C) 2 (n := j) (by rw [hC]; exact pow_dvd_pow _ (by omega))
    have i1 := ih M hM
    unfold kap at i1 ⊢
    have := Fintype.ofFinite M
    rw [gsum_eq] at i1 ⊢
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : C => u ∈ M)]
    have e : ∑ u ∈ Finset.univ.filter (fun u : C => u ∈ M), 1 / (Nat.totient (orderOf u) : ℚ) = ∑ x : M, 1 / (Nat.totient (orderOf x) : ℚ) := by
      symm
      refine Finset.sum_bij (fun x _ => (x : C)) (fun x _ => by simp) (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro b hb; exact ⟨⟨b, by simpa using hb⟩, Finset.mem_univ _, rfl⟩
      · intro x _; rw [Subgroup.orderOf_coe]
    rw [e]
    obtain ⟨x, hx⟩ : ∃ x : C, x ∉ M := by
      by_contra hc; push Not at hc
      have : M = ⊤ := by ext y; simp [hc y]
      rw [this, Subgroup.card_top, hC] at hM
      have := Nat.pow_right_injective (le_refl 2) hM
      omega
    have h1 := gens_card (Subgroup.zpowers x) inferInstance
    rw [Nat.card_zpowers] at h1
    have hφ : (0:ℚ) < Nat.totient (orderOf x) := by exact_mod_cast Nat.totient_pos.2 (orderOf_pos x)
    have h2 : ∑ u ∈ Finset.univ.filter (fun u : C => Subgroup.zpowers u = Subgroup.zpowers x), 1 / (Nat.totient (orderOf u) : ℚ) = 1 := by
      rw [Finset.sum_congr rfl (g := fun _ => 1 / (Nat.totient (orderOf x) : ℚ))]
      · rw [Finset.sum_const, h1, nsmul_eq_mul]; field_simp
      · intro u hu
        rw [← Nat.card_zpowers u, (Finset.mem_filter.1 hu).2, Nat.card_zpowers]
    have h3 : ∑ u ∈ Finset.univ.filter (fun u : C => Subgroup.zpowers u = Subgroup.zpowers x), 1 / (Nat.totient (orderOf u) : ℚ)
        ≤ ∑ u ∈ Finset.univ.filter (fun u : C => u ∉ M), 1 / (Nat.totient (orderOf u) : ℚ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro huM; apply hx
      have : Subgroup.zpowers u ≤ M := by rwa [Subgroup.zpowers_le]
      rw [hu] at this; exact this (Subgroup.mem_zpowers x)
    push_cast; linarith

section red
variable {G : Type} [Group G] [Finite G] (D : Subgroup G)

/-- centralizer of `x` in `D` -/
def Cn (x : G) : Subgroup G := D ⊓ Subgroup.centralizer ({x} : Set G)

omit [Finite G] in
lemma mem_Cn {x u : G} : u ∈ Cn D x ↔ u ∈ D ∧ Commute u x := by
  unfold Cn; rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]; rfl

/-- `D` acting by conjugation -/
def Dc : Subgroup (ConjAct G) := D.map (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom

omit [Finite G] in
lemma mem_Dc {g : ConjAct G} : g ∈ Dc D ↔ ConjAct.ofConjAct g ∈ D := by
  unfold Dc
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro h; exact ⟨_, h, rfl⟩

omit [Finite G] in
lemma orb_Cn (x : G) : Nat.card (MulAction.orbit (Dc D) x) * Nat.card (Cn D x) = Nat.card D := by
  have h := card_orbit_stab (G := Dc D) x
  have e1 : Nat.card (Dc D) = Nat.card D :=
    Nat.card_congr ⟨fun g => ⟨ConjAct.ofConjAct g.1, (mem_Dc D).1 g.2⟩, fun g => ⟨ConjAct.toConjAct g.1, (mem_Dc D).2 g.2⟩, fun _ => rfl, fun _ => rfl⟩
  have key : ∀ g : Dc D, g • x = x ↔ Commute (ConjAct.ofConjAct g.1) x := by
    intro g
    change g.1 • x = x ↔ _
    rw [ConjAct.smul_def, mul_inv_eq_iff_eq_mul]; rfl
  have e2 : Nat.card (MulAction.stabilizer (Dc D) x) = Nat.card (Cn D x) :=
    Nat.card_congr ⟨fun g => ⟨ConjAct.ofConjAct g.1.1, (mem_Cn D).2 ⟨(mem_Dc D).1 g.1.2, (key g.1).1 g.2⟩⟩,
      fun g => ⟨⟨ConjAct.toConjAct g.1, (mem_Dc D).2 ((mem_Cn D).1 g.2).1⟩, (key _).2 ((mem_Cn D).1 g.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← e1, ← h, e2]

variable [hDn : D.Normal]

open Classical in
lemma fib_odd {d : ℕ} (hD : Nat.card D = 2^d) (y0 : G) (h : ¬ 2 ∣ orderOf y0) (K : ℚ)
    (hK : ∀ x : G, Nat.card (Cn D x) = Nat.card (Cn D y0) → K ≤ kap (Cn D x)) :
    (Nat.card (MulAction.orbit (Dc D) y0) : ℚ) * (hf 1 1 (orderOf y0) * K - 1 / Nat.totient (orderOf y0)) ≤
      gsum G (fun y => if (y : G ⧸ D) = (y0 : G ⧸ D) then hf 0 1 (orderOf y) else 0) := by
  have := Fintype.ofFinite G
  have := Fact.mk Nat.prime_two
  set v := orderOf y0 with hv
  have hDp : IsPGroup 2 D := IsPGroup.of_card hD
  set O : Finset G := Finset.univ.filter (fun x => x ∈ MulAction.orbit (Dc D) y0) with hO
  have hOc : O.card = Nat.card (MulAction.orbit (Dc D) y0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hOp : ∀ x ∈ O, orderOf x = v ∧ (x : G ⧸ D) = (y0 : G ⧸ D) ∧ Nat.card (Cn D x) = Nat.card (Cn D y0) := by
    intro x hx
    have hx' : x ∈ MulAction.orbit (Dc D) y0 := by simpa [hO] using hx
    have e := MulAction.orbit_eq_iff.2 hx'
    have c1 := orb_Cn D x
    have c2' := orb_Cn D y0
    rw [e, ← c2'] at c1
    have hpos : 0 < Nat.card (MulAction.orbit (Dc D) y0) := by
      apply Nat.pos_of_ne_zero; intro h0; rw [h0, zero_mul] at c2'
      exact Nat.card_pos.ne' c2'.symm
    refine ⟨?_, ?_, Nat.eq_of_mul_eq_mul_left hpos c1⟩
    · obtain ⟨g, hg⟩ := hx'
      rw [← hg]; exact orderOf_smul_conj G g.1 y0
    · obtain ⟨g, hg⟩ := hx'
      have hgD := (mem_Dc D).1 g.2
      have hg' : ConjAct.ofConjAct g.1 * y0 * (ConjAct.ofConjAct g.1)⁻¹ = x := hg
      rw [← hg']
      have q1 : ((ConjAct.ofConjAct g.1 : G) : G ⧸ D) = 1 := (QuotientGroup.eq_one_iff _).2 hgD
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, q1]; simp
  have hcop : ∀ u ∈ D, Nat.Coprime (orderOf u) v := by
    intro u hu
    obtain ⟨i, hi⟩ := isPow_iff D hDp hu
    rw [hi]; exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h).pow_left _
  have hv0 : (0:ℚ) < Nat.totient v := by exact_mod_cast Nat.totient_pos.2 (orderOf_pos y0)
  -- inner sums
  have hinner : ∀ x ∈ O, hf 1 1 v * K - 1 / Nat.totient v ≤
      ∑ u ∈ Finset.univ.filter (fun u => u ∈ Cn D x), hf 0 1 (orderOf (u * x)) := by
    intro x hx
    obtain ⟨o1, o2, o3⟩ := hOp x hx
    have k1 := hK x o3
    unfold kap at k1
    have := Fintype.ofFinite (Cn D x)
    rw [gsum_eq] at k1
    have e : ∑ u ∈ Finset.univ.filter (fun u => u ∈ Cn D x), hf 0 1 (orderOf (u * x)) =
        ∑ u : Cn D x, (hf 1 1 v * (1 / (Nat.totient (orderOf u) : ℚ)) - if u = 1 then 1 / (Nat.totient v : ℚ) else 0) := by
      symm
      refine Finset.sum_bij (fun x _ => (x : G)) (fun x _ => by simp) (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro b hb; exact ⟨⟨b, by simpa using hb⟩, Finset.mem_univ _, rfl⟩
      · intro u _
        obtain ⟨uD, uc⟩ := (mem_Cn D).1 u.2
        have hh := uc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [o1]; exact hcop _ uD)
        rw [hh, o1, Subgroup.orderOf_coe]
        by_cases hu : u = 1
        · subst hu
          simp only [orderOf_one, one_mul, Nat.totient_one, if_true]
          unfold hf; field_simp; push_cast; ring
        · rw [if_neg hu, sub_zero]
          obtain ⟨i, hi⟩ := isPow_iff D hDp uD
          rw [Subgroup.orderOf_coe] at hi
          cases i with
          | zero => exact absurd (orderOf_eq_one_iff.1 (by simpa using hi)) hu
          | succ i =>
            rw [hi, hf_mul Nat.prime_two h]
            norm_num; rw [div_eq_mul_inv]
    rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have : 0 ≤ hf 1 1 v := hf_nonneg (by norm_num) (by norm_num) _
    nlinarith [mul_le_mul_of_nonneg_left k1 this]
  rw [gsum_eq, ← hOc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_sigma']
  have hinj : Set.InjOn (fun a : (_ : G) × G => a.2 * a.1) (O.sigma fun x => Finset.univ.filter (fun u => u ∈ Cn D x) : Finset ((_ : G) × G)) := by
    rintro ⟨x, u⟩ h1 ⟨x', u'⟩ h1' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h1' e
    obtain ⟨a1, a2⟩ := (mem_Cn D).1 h1.2
    obtain ⟨b1, b2⟩ := (mem_Cn D).1 h1'.2
    have hco : Nat.Coprime (orderOf u * orderOf u') v := Nat.Coprime.mul_left (hcop u a1) (hcop u' b1)
    obtain ⟨e1, e2⟩ := dec_unique hco a2 b2 e (dvd_mul_right _ _) (dvd_mul_left _ _)
      (hOp x h1.1).1.dvd (hOp x' h1'.1).1.dvd
    subst e1; subst e2; rfl
  have hs := Finset.sum_image (f := fun y => hf 0 1 (orderOf y)) hinj
  refine (le_of_eq hs.symm).trans ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf_nonneg le_rfl (by norm_num) _)
  intro y hy
  obtain ⟨⟨x, u⟩, h1, rfl⟩ := Finset.mem_image.1 hy
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 ((mem_Cn D).1 h1.2).1, one_mul]
  exact (hOp x h1.1).2.1

lemma hf_two_pow {n : ℕ} (hn : 2 ∣ n) (hn0 : n ≠ 0) (j : ℕ) : hf 0 1 (2^j*n) = hf 0 1 n / 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : om (2^(j+1)*n) = om (2^j*n) := by
      unfold om
      rw [pow_succ, mul_comm (2^j) 2, mul_assoc, Nat.primeFactors_mul (by norm_num) (by positivity)]
      congr 1
      rw [Finset.union_eq_right]
      intro p hp
      rw [Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hp
      subst hp
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, hn.mul_left _, by positivity⟩
    have h2 : Nat.totient (2^(j+1)*n) = 2 * Nat.totient (2^j*n) := by
      rw [pow_succ, mul_comm (2^j) 2, mul_assoc]
      exact Nat.totient_mul_of_prime_of_dvd Nat.prime_two (hn.mul_left _)
    have : hf 0 1 (2^(j+1)*n) = hf 0 1 (2^j*n) / 2 := by
      unfold hf; rw [h1, h2]; push_cast; rw [div_div, mul_comm (2:ℚ)]
    rw [this, ih, div_div, pow_succ]

omit [Finite G] in
lemma fiber_card (x : G ⧸ D) [Fintype G] [DecidableEq (G ⧸ D)] :
    (Finset.univ.filter (fun y : G => (y : G ⧸ D) = x)).card = Nat.card D := by
  classical
  obtain ⟨y0, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun u _ => y0 * u) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 hu, mul_one]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y0⁻¹ * y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact QuotientGroup.eq.1 hy.symm

open Classical in
lemma fib_even {d : ℕ} (hD : Nat.card D = 2^d) (x : G ⧸ D) (h : 2 ∣ orderOf x) :
    hf 0 1 (orderOf x) ≤ gsum G (fun y => if (y : G ⧸ D) = x then hf 0 1 (orderOf y) else 0) := by
  have := Fintype.ofFinite G
  rw [gsum_eq, ← Finset.sum_filter]
  have h1 : ∀ y ∈ Finset.univ.filter (fun y : G => (y : G ⧸ D) = x), hf 0 1 (orderOf x) / 2^d ≤ hf 0 1 (orderOf y) := by
    intro y hy
    have hy := (Finset.mem_filter.1 hy).2
    have a1 : orderOf x ∣ orderOf y := by rw [← hy]; exact orderOf_map_dvd (QuotientGroup.mk' D) y
    have a2 : orderOf y ∣ orderOf x * 2^d := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, ← hD]
      have : y^(orderOf x) ∈ D := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hy, pow_orderOf_eq_one]
      have h9 : (y^(orderOf x))^(Nat.card D) = 1 := orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard D this)
      exact h9
    obtain ⟨c, hc⟩ := a1
    rw [hc] at a2
    obtain ⟨j, hj, hj2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.dvd_of_mul_dvd_mul_left (orderOf_pos x) a2)
    rw [hc, hj2, mul_comm, hf_two_pow h (orderOf_pos x).ne']
    have : (2:ℚ)^j ≤ 2^d := pow_le_pow_right₀ (by norm_num) hj
    exact div_le_div_of_nonneg_left (hf_nonneg le_rfl (by norm_num) _) (by positivity) this
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  rw [fiber_card, hD, nsmul_eq_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  push_cast; field_simp

lemma odd_lift (hD : IsPGroup 2 D) (x : G ⧸ D) (h : ¬ 2 ∣ orderOf x) :
    ∃ y : G, (y : G ⧸ D) = x ∧ orderOf y = orderOf x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  have := Fact.mk Nat.prime_two
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hD
  set v := orderOf (y : G ⧸ D) with hv
  obtain ⟨k, hk1, hk2⟩ := crt v (2^n) (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h).pow_left _).symm
  have e : ((y^k : G) : G ⧸ D) = y := by
    rw [QuotientGroup.mk_pow]; exact pow_of_modeq_one hk1 dvd_rfl
  refine ⟨y^k, e, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    have h1 : y^v ∈ D := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hv, pow_orderOf_eq_one]
    obtain ⟨c, hc⟩ := (Nat.modEq_zero_iff_dvd).1 hk2
    have h3 : (y^v)^(Nat.card D) = 1 := orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard D h1)
    rw [← pow_mul, mul_comm, pow_mul, hc, pow_mul, ← hn, h3, one_pow]
  · rw [hv, ← e]; exact orderOf_map_dvd (QuotientGroup.mk' D) (y^k)

end red
end CycEdge
namespace CycEdge
open Finset

lemma card_zpowers_pow_prime {G : Type} [Group G] [Finite G] (g : G) {p : ℕ} (hd : p ∣ orderOf g)
    (hp : p.Prime) : Nat.card (Subgroup.zpowers (g^p)) = orderOf g / p := by
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero hd]

lemma covers_card {G : Type} [Group G] [Finite G] (U : Subgroup G) (hU : IsCyclic U) :
    Set.ncard {H : Subgroup G | IsCyclic H ∧ H < U ∧ ¬ ∃ K : Subgroup G, IsCyclic K ∧ H < K ∧ K < U}
      = om (Nat.card U) := by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top U).1 hU
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hlt : ∀ p : ℕ, p.Prime → p ∣ orderOf g → Subgroup.zpowers (g^p) < Subgroup.zpowers g := by
    intro p hp hd
    refine lt_of_le_of_ne (Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) p)) ?_
    intro h
    have h1 := card_zpowers_pow_prime g hd hp
    rw [h, Nat.card_zpowers] at h1
    exact absurd h1.symm (Nat.div_lt_self (orderOf_pos g) hp.one_lt).ne
  rw [Nat.card_zpowers, om, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun p _ => Subgroup.zpowers (g^p)) ?_ ?_ ?_
  · intro p hp
    have hp := Finset.mem_coe.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨inferInstance, hlt p hpp hd, ?_⟩
    rintro ⟨K, -, h1, h2⟩
    have c1 := card_zpowers_pow_prime g hd hpp
    obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le h1.le
    obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le h2.le
    rw [Nat.card_zpowers] at hb
    obtain ⟨m, hm⟩ := hd
    rw [c1, hm, Nat.mul_div_cancel_left _ hpp.pos] at ha
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by rw [hm, mul_zero]))
    have hab : p = a * b := by
      apply Nat.eq_of_mul_eq_mul_left hm0
      rw [← mul_assoc, ← ha, ← hb, hm, mul_comm]
    rcases (Nat.prime_mul_iff.1 (hab ▸ hpp)) with ⟨-, h⟩ | ⟨-, h⟩
    · refine h2.ne (Subgroup.eq_of_le_of_card_ge h2.le ?_)
      rw [Nat.card_zpowers, hb, h, mul_one]
    · refine h1.ne (Subgroup.eq_of_le_of_card_ge h1.le ?_)
      rw [ha, h, mul_one, c1, hm, Nat.mul_div_cancel_left _ hpp.pos]
  · intro p q hp hq h
    have hp := Finset.mem_coe.1 hp
    have hq := Finset.mem_coe.1 hq
    have h1 := card_zpowers_pow_prime g (Nat.dvd_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hp)
    have h2 := card_zpowers_pow_prime g (Nat.dvd_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hq)
    rw [h, h2] at h1
    exact ((Nat.div_eq_iff_eq_of_dvd_dvd hn (Nat.dvd_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hp)).1 h1).symm
  · rintro H ⟨hH, hHU, hK⟩
    obtain ⟨h, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).1 hH
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1
      (mem_powers_iff_mem_zpowers.2 (hHU.le (Subgroup.mem_zpowers h)))
    have hc : ¬ Nat.Coprime (orderOf g) k := by
      intro hc
      refine hHU.ne (Subgroup.eq_of_le_of_card_ge hHU.le ?_)
      rw [Nat.card_zpowers, Nat.card_zpowers, ← hk, hc.orderOf_pow]
    obtain ⟨p, hp, hpn, l, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    refine ⟨p, Finset.mem_coe.2 (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩), ?_⟩
    have hle : Subgroup.zpowers h ≤ Subgroup.zpowers (g^p) := by
      rw [Subgroup.zpowers_le, ← hk, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) l
    by_contra hne
    exact hK ⟨_, inferInstance, lt_of_le_of_ne hle (Ne.symm hne), hlt p hp hpn⟩

lemma S_zero_eq (G : Type) [Group G] [Fintype G] :
    S 0 1 1 G = ∑ x : G, hf 0 1 (orderOf x) := by
  unfold S
  rw [gsum_eq]
  exact Finset.sum_congr rfl fun x _ => if_pos fun q hq _ => hq.one_lt

theorem bridge (G : Type) [Group G] [Finite G] :
    (OMA.S_arxiv_2302_05784.edgeCount G : ℚ) = S 0 1 1 G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Subgroup G)
  have e : OMA.S_arxiv_2302_05784.edgeCount G
      = ∑ U : Subgroup G, if IsCyclic U then om (Nat.card U) else 0 := by
    unfold OMA.S_arxiv_2302_05784.edgeCount
    rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs with hU
    · rw [← covers_card U hU, Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨A, B⟩ h
        simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
        obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
        exact ⟨h1, h3, h4⟩
      · rintro ⟨A, B⟩ h ⟨A', B'⟩ h' hh
        simp only [Finset.mem_filter] at h h' hh
        rw [Prod.mk.injEq]; exact ⟨hh, h.2.trans h'.2.symm⟩
      · intro A h
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at h
        refine ⟨(A, U), ?_, rfl⟩
        simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq, and_true]
        exact ⟨h.1, hU, h.2⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨A, B⟩ h rfl
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at h
      exact hU h.2.1
  rw [e, S_zero_eq, ← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : G => Subgroup.zpowers x)]
  push_cast
  refine Finset.sum_congr rfl fun U _ => ?_
  have h1 : ∀ x ∈ Finset.univ.filter (fun x : G => Subgroup.zpowers x = U),
      hf 0 1 (orderOf x) = hf 0 1 (Nat.card U) := by
    intro x hx
    rw [← (Finset.mem_filter.1 hx).2, Nat.card_zpowers]
  rw [Finset.sum_congr rfl h1, Finset.sum_const]
  split_ifs with hU
  · rw [gens_card U hU, nsmul_eq_mul, hf]
    have : (Nat.totient (Nat.card U) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.totient_pos.2 Nat.card_pos).ne'
    field_simp
    ring
  · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty, zero_smul]
    rintro x - rfl
    exact hU inferInstance

theorem bridge_cyc (n : ℕ) (hn : n ≠ 0) :
    (OMA.S_arxiv_2302_05784.edgeCount (Multiplicative (ZMod n)) : ℚ) = Wt 0 1 n := by
  classical
  have : NeZero n := ⟨hn⟩
  have hc : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  rw [bridge, S_zero_eq, Wt, ← Finset.sum_fiberwise_of_maps_to (t := n.divisors)
    (g := fun x : Multiplicative (ZMod n) => orderOf x)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    rw [Finset.sum_congr rfl (g := fun _ => hf 0 1 d)
      (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
      IsCyclic.card_orderOf_eq_totient (by rw [hc]; exact hd'), nsmul_eq_mul, hf]
    have : (Nat.totient d : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_mem_divisors hd)).ne'
    field_simp
  · intro x _
    refine Nat.mem_divisors.2 ⟨?_, hn⟩
    have := orderOf_dvd_card (x := x)
    rwa [hc] at this
end CycEdge
namespace CycEdge
open Finset
lemma invol_of_fpf {G : Type} [Group G] [Finite G] (D : Subgroup G) [D.Normal] (hD : Nat.card D = 4)
    (y : G) (hy : ∀ u ∈ D, Commute u y → u = 1) : ∀ u ∈ D, u * u = 1 := by
  intro u hu
  by_contra hne
  have h4 : u ^ 4 = 1 := by
    have := pow_card_eq_one' (G := D) (x := ⟨u, hu⟩)
    rw [hD] at this
    simpa using congrArg (Subtype.val) this
  have ho : orderOf u = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := u) (by simpa [pow_two] using hne) (by simpa using h4)
    simpa using this
  have hz : Subgroup.zpowers u = D := by
    apply Subgroup.eq_of_le_of_card_ge (by simpa using hu)
    rw [Nat.card_zpowers, ho, hD]
  have hc : y * u * y⁻¹ ∈ Subgroup.zpowers u := by
    rw [hz]; exact Subgroup.Normal.conj_mem inferInstance u hu y
  obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.2 hc
  have hk : u ^ k = y * u * y⁻¹ := hk
  have h2 : y * (u * u) * y⁻¹ = (u * u) ^ k := by
    rw [(Commute.refl u).mul_pow, hk]; group
  have h22 : (u * u) ^ 2 = 1 := by rw [← h4, ← pow_two, ← pow_mul]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [pow_mul, h22, one_pow] at h2
    exact hne (by simpa using h2)
  · rw [pow_succ, pow_mul, h22, one_pow, one_mul] at h2
    exact hne (hy _ (D.mul_mem hu hu) (mul_inv_eq_iff_eq_mul.1 h2).symm)

lemma sum_invol (C : Type) [Group C] [Finite C] (hC : Nat.card C = 4) (h : ∀ u : C, u * u = 1) :
    gsum C (fun u => 1 / (Nat.totient (orderOf u) : ℚ)) = 4 := by
  have := Fintype.ofFinite C
  have h1 : ∀ u : C, 1 / (Nat.totient (orderOf u) : ℚ) = 1 := by
    intro u
    have : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, h])
    rcases (Nat.dvd_prime Nat.prime_two).1 this with e | e <;> simp [e]
  rw [gsum_eq]
  simp only [h1]
  rw [Nat.card_eq_fintype_card] at hC
  simp [hC]

/-- automorphisms act on the nonidentity elements -/
def autPerm (D : Type*) [Group D] : MulAut D →* Equiv.Perm {x : D // x ≠ 1} where
  toFun f := f.toEquiv.subtypeEquiv (fun a => by simp)
  map_one' := by ext x; rfl
  map_mul' f g := by ext x; rfl

lemma autPerm_inj (D : Type*) [Group D] : Function.Injective (autPerm D) := by
  intro f g h
  ext x
  by_cases hx : x = 1
  · simp [hx]
  · exact congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)

/-- the centralizer has index dividing `|Aut(V4)| = 6` -/
lemma index_cent {G : Type} [Group G] [Finite G] (D : Subgroup G) [D.Normal] (hD : Nat.card D = 4) :
    (Subgroup.centralizer (D : Set G)).index ∣ 6 := by
  classical
  have := Fintype.ofFinite D
  have hk : ((autPerm D).comp (MulAut.conjNormal (H := D))).ker = Subgroup.centralizer (D : Set G) := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← map_one (autPerm D), (autPerm_inj D).eq_iff,
      Subgroup.mem_centralizer_iff]
    constructor
    · intro h x hx
      have := congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩)
      rw [MulAut.conjNormal_apply] at this
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
    · intro h
      ext x
      rw [MulAut.conjNormal_apply]
      exact mul_inv_eq_iff_eq_mul.2 (h x x.2).symm
  rw [← hk, Subgroup.index_ker]
  refine (Subgroup.card_subgroup_dvd_card _).trans ?_
  rw [Nat.card_eq_fintype_card] at hD
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype_compl, hD]
  simp [Nat.factorial]

lemma hf60 : ∀ d ∈ Nat.divisors 60, (3/16 : ℚ) + (if d = 2 then 13/16 else 0) - (if d = 1 then 3/16 else 0)
    ≤ (0 + 1 * om d) / (Nat.totient d) := by
  unfold om
  decide +kernel

lemma Wt60 : Wt 0 1 60 = 20 := by
  unfold Wt om
  decide +kernel

open Classical in
lemma order60 (G : Type) [Group G] [Fintype G] (hG : Nat.card G = 60)
    (h : 15 ≤ ((Finset.univ : Finset G).filter (fun u => orderOf u = 2)).card) :
    Wt 0 1 60 ≤ S 0 1 1 G := by
  have h1 : ∀ x : G, (3/16 : ℚ) + (if orderOf x = 2 then 13/16 else 0) - (if x = 1 then 3/16 else 0)
      ≤ if IsR 1 (orderOf x) then hf 0 1 (orderOf x) else 0 := by
    intro x
    have hR : IsR 1 (orderOf x) := fun q hq _ => hq.one_lt
    rw [if_pos hR]
    have := hf60 (orderOf x) (Nat.mem_divisors.2 ⟨hG ▸ orderOf_dvd_natCard x, by norm_num⟩)
    simp only [orderOf_eq_one_iff] at this
    exact this
  have h2 := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset G)) => h1 x)
  rw [Wt60, S, gsum_eq]
  refine le_trans ?_ h2
  rw [Nat.card_eq_fintype_card] at hG
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, hG, Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
  have h' : (15 : ℚ) ≤ (((Finset.univ : Finset G).filter (fun u => orderOf u = 2)).card : ℚ) := by exact_mod_cast h
  push_cast
  linarith
end CycEdge
namespace CycEdge
open Finset
open scoped Pointwise

lemma isR_one (d : ℕ) : IsR 1 d := fun _ hq _ => hq.one_lt

lemma isR_two {d : ℕ} : IsR 2 d ↔ ¬ 2 ∣ d := by
  constructor
  · intro h h2; exact lt_irrefl _ (h 2 Nat.prime_two h2)
  · intro h q hq hqd
    rcases hq.two_le.lt_or_eq with h1|h1
    · exact h1
    · subst h1; exact absurd hqd h

lemma S1_eq (H : Type) [Group H] [Finite H] : S 0 1 1 H = gsum H (fun x => hf 0 1 (orderOf x)) := by
  unfold S; exact congrArg (gsum H) (funext fun x => if_pos (isR_one _))

lemma Wsplit {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    Wt 0 1 (2^d*n) = Wt 0 1 n + d * Wt 1 1 (rough 2 n) := by
  have h := eq_two_pow_mul_rough hn
  have h2 := not_dvd_rough (n := n) Nat.prime_two
  have e1 : Wt 0 1 n = Wt 0 1 (rough 2 n) + (n.factorization 2 : ℚ) * Wt 1 1 (rough 2 n) := by
    conv_lhs => rw [h]
    rw [Wt_prime_pow_mul _ _ Nat.prime_two h2, zero_add]
  have e2 : 2^d*n = 2^(d + n.factorization 2) * rough 2 n := by
    conv_lhs => rw [h]
    rw [pow_add, mul_assoc]
  rw [e2, Wt_prime_pow_mul _ _ Nat.prime_two h2, e1, zero_add]; push_cast; ring

lemma Wt11 (n : ℕ) : Wt 1 1 n = Wt 0 1 n + Wt 1 0 n := by
  rw [← Wt_add]; norm_num

lemma E_ge {n : ℕ} (hn : n ≠ 0) (h1 : n ≠ 1) : Wt 1 0 n ≤ 2 * Wt 0 1 n := by
  have m1 : 1 ∈ n.divisors := by simp [hn]
  have h : Wt 1 0 n ≤ Wt 0 1 n + 1 := by
    unfold Wt
    rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m1]
    have : ∑ d ∈ n.divisors.erase 1, ((1:ℚ) + 0 * om d) ≤ ∑ d ∈ n.divisors.erase 1, ((0:ℚ) + 1 * om d) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 := Finset.ne_of_mem_erase hd
      have hd0 := (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
      have : 1 ≤ om d := Finset.card_pos.2 (Nat.nonempty_primeFactors.2 (by omega))
      have : (1:ℚ) ≤ om d := by exact_mod_cast this
      linarith
    have : (om 1 : ℚ) = 0 := by rw [om_one]; simp
    linarith
  have h2 : 2 ≤ Wt 1 0 n := by
    unfold Wt
    have : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl <;> simp [hn]
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (1:ℚ) + 0 * om d) this (fun _ _ _ => by simp)
    rw [Finset.sum_pair (Ne.symm h1)] at h3
    linarith
  linarith

lemma Wt10_mul (u v : ℕ) : Wt 1 0 (u*v) ≤ Wt 1 0 u * Wt 1 0 v := by
  unfold Wt
  refine (sum_div_mul_le u v _ (fun d => by simp)).trans ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  simp

lemma nR (ω j x : ℕ) (h : x = 0 ∨ 1 ≤ j ∨ (3 ≤ x ∧ 1 ≤ ω)) :
    ω + (j+x)*(1+ω) + 2^x ≤ 2^x * ((1+ω)*(j+1)) := by
  rcases h with rfl|h|⟨h, h'⟩
  · nlinarith
  · have : x + 1 ≤ 2^x := Nat.lt_two_pow_self
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le this
    rw [ht]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (t*s), Nat.zero_le (t*ω), Nat.zero_le (t*s*ω), Nat.zero_le (x*s), Nat.zero_le (x*s*ω), Nat.zero_le (x*ω)]
  · have : 2*x + 1 ≤ 2^x := by
      clear h'
      induction x, h using Nat.le_induction with
      | base => norm_num
      | succ x hx ih => rw [pow_succ]; omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le this
    rw [ht]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h'
    nlinarith [Nat.zero_le (t*s), Nat.zero_le (x*s), Nat.zero_le (j*x), Nat.zero_le (j*x*s), Nat.zero_le (j*t), Nat.zero_le (j*t*s), Nat.zero_le (j*s)]

section red
variable {G : Type} [Group G] [Finite G] (D : Subgroup G) [hDn : D.Normal]

omit hDn in
open Classical in
lemma fib_total : S 0 1 1 G = gsum (G ⧸ D) (fun x => gsum G (fun y => if (y : G ⧸ D) = x then hf 0 1 (orderOf y) else 0)) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (G ⧸ D)
  rw [S1_eq, gsum_eq, gsum_eq]
  simp only [gsum_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]; simp

open Classical in
/-- generic odd fibre bound -/
lemma fib_gen {d : ℕ} (hD : Nat.card D = 2^d) (y0 : G) (h : ¬ 2 ∣ orderOf y0) :
    ∃ j x : ℕ, d = j + x ∧ Nat.card (Cn D y0) = 2^j ∧
     (2:ℚ)^x * ((1 + om (orderOf y0)) * (j+1) - 1) / Nat.totient (orderOf y0) ≤
      gsum G (fun y => if (y : G ⧸ D) = (y0 : G ⧸ D) then hf 0 1 (orderOf y) else 0) := by
  have h1 : Nat.card (Cn D y0) ∣ 2^d := by rw [← hD]; exact Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨j, hj, hj2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  have h2 := orb_Cn D y0
  have h3 : Nat.card (MulAction.orbit (Dc D) y0) = 2^(d-j) := by
    rw [hj2, hD] at h2
    have : 2^d = 2^(d-j) * 2^j := by rw [← pow_add]; congr 1; omega
    rw [this] at h2; exact Nat.eq_of_mul_eq_mul_right (by positivity) h2
  refine ⟨j, d-j, by omega, hj2, ?_⟩
  have := fib_odd D hD y0 h (j+1) (fun x hx => kap_ge j _ (by rw [hx, hj2]))
  refine le_trans (le_of_eq ?_) this
  rw [h3]; unfold hf; push_cast; ring

/-- reduction when every odd element behaves well -/
lemma red_good {d : ℕ} (hD : Nat.card D = 2^d)
    (hg : ∀ y0 : G, ¬ 2 ∣ orderOf y0 → Nat.card (Cn D y0) = 1 → 3 ≤ d ∨ d = 0)
    (IH : Wt 0 1 (Nat.card (G ⧸ D)) ≤ S 0 1 1 (G ⧸ D)) : Wt 0 1 (Nat.card G) ≤ S 0 1 1 G := by
  classical
  have hDp : IsPGroup 2 D := IsPGroup.of_card hD
  have hcard : Nat.card G = 2^d * Nat.card (G ⧸ D) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup D, hD, mul_comm]
  rw [hcard, Wsplit Nat.card_pos.ne', fib_total D]
  have h2 := S_ge' (p := 2) le_rfl (G ⧸ D) (α := 1) (β := 1) (by norm_num) (by norm_num)
  have : S 0 1 1 (G ⧸ D) + d * S 1 1 2 (G ⧸ D) ≤ gsum (G ⧸ D) (fun x => gsum G (fun y => if (y : G ⧸ D) = x then hf 0 1 (orderOf y) else 0)) := by
    have := Fintype.ofFinite (G ⧸ D)
    rw [S1_eq]; unfold S
    rw [gsum_eq, gsum_eq, gsum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : 2 ∣ orderOf x
    · rw [if_neg (by rw [isR_two]; exact not_not.2 hx), mul_zero, add_zero]
      exact fib_even D hD x hx
    · rw [if_pos (isR_two.2 hx)]
      obtain ⟨y0, rfl, hy2⟩ := odd_lift D hDp x hx
      rw [← hy2] at hx ⊢
      obtain ⟨j, t, hjt, hc, hb⟩ := fib_gen D hD y0 hx
      refine le_trans ?_ hb
      have hφ : (0:ℚ) < Nat.totient (orderOf y0) := by exact_mod_cast Nat.totient_pos.2 (orderOf_pos y0)
      have hn := nR (om (orderOf y0)) j t (by
        by_cases hj : j = 0
        · subst hj
          rcases hg y0 hx (by rw [hc]; rfl) with h3|h3
          · right; right
            refine ⟨by omega, ?_⟩
            have : orderOf y0 ≠ 1 := by
              intro h1
              rw [orderOf_eq_one_iff] at h1
              subst h1
              have : Cn D 1 = D := by ext u; rw [mem_Cn]; simp
              rw [this, hD] at hc
              have := Nat.pow_right_injective (le_refl 2) hc
              omega
            unfold om
            exact Finset.card_pos.2 (Nat.nonempty_primeFactors.2 (by have := orderOf_pos y0; omega))
          · left; omega
        · right; left; omega)
      have hn' : ((om (orderOf y0) + (j+t)*(1+om (orderOf y0)) + 2^t : ℕ):ℚ) ≤ ((2^t*((1+om (orderOf y0))*(j+1)) : ℕ):ℚ) := by exact_mod_cast hn
      push_cast at hn'
      unfold hf
      rw [mul_div_assoc', ← add_div]
      refine div_le_div_of_nonneg_right ?_ hφ.le
      rw [hjt]; push_cast; linarith
  have hd0 : (0:ℚ) ≤ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hd0]
end red
end CycEdge
namespace CycEdge
open Finset
open scoped Pointwise

section red
variable {G : Type} [Group G] [Finite G] (D : Subgroup G) [hDn : D.Normal]

/-- reduction for a normal four-group moved by an odd element -/
lemma red_V4 (hD : Nat.card D = 4) (y0 : G) (hy : ¬ 2 ∣ orderOf y0) (hc : Nat.card (Cn D y0) = 1)
    (IH : Wt 0 1 (Nat.card (G ⧸ D)) ≤ S 0 1 1 (G ⧸ D)) : Wt 0 1 (Nat.card G) ≤ S 0 1 1 G := by
  classical
  have hD2 : Nat.card D = 2^2 := by rw [hD]; norm_num
  have hDp : IsPGroup 2 D := IsPGroup.of_card hD2
  have hcard : Nat.card G = 2^2 * Nat.card (G ⧸ D) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup D, hD2, mul_comm]
  have hbot : Cn D y0 = ⊥ := Subgroup.card_eq_one.1 hc
  have hinv := invol_of_fpf D hD y0 (fun u hu huc => by
    have : u ∈ Cn D y0 := (mem_Cn D).2 ⟨hu, huc⟩
    rw [hbot] at this; exact Subgroup.mem_bot.1 this)
  have hkap : kap D = 4 := sum_invol D hD (fun u => Subtype.ext (hinv u u.2))
  set C := Subgroup.centralizer (D : Set G) with hC
  set m := rough 2 (Nat.card (G ⧸ D)) with hm
  have hmG : rough 2 (Nat.card G) = m := by
    rw [hcard, rough_mul 2 (by norm_num) Nat.card_pos.ne', rough_eq_one (n := 2^2), one_mul]
    intro q hq hd; exact Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow hd)
  have hm1 : m ≠ 1 := by
    intro h1
    have h2 : orderOf y0 ∣ rough 2 (Nat.card G) := by
      rw [← rough_eq_self (orderOf_pos y0).ne' (isR_two.2 hy)]
      exact rough_dvd_of_dvd Nat.card_pos.ne' (orderOf_dvd_natCard y0)
    rw [hmG, h1, Nat.dvd_one, orderOf_eq_one_iff] at h2
    subst h2
    have : Cn D 1 = D := by ext u; rw [mem_Cn]; simp
    rw [this, hD] at hc; omega
  have hr : Wt 1 0 m ≤ 2 * Wt 1 0 (rough 2 (Nat.card C)) := by
    have h1 := Subgroup.card_mul_index C
    have h0 : C.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rw [← hmG, ← h1, rough_mul 2 Nat.card_pos.ne' h0, mul_comm (rough 2 (Nat.card C))]
    refine (Wt10_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (Wt_nonneg (by norm_num) le_rfl _))
    have h2 : rough 2 C.index ∣ rough 2 6 := rough_dvd_of_dvd (by norm_num) (index_cent D hD)
    have h3 : rough 2 6 = 3 := by
      rw [show 6 = 2*3 by norm_num, rough_mul 2 (by norm_num) (by norm_num), rough_eq_one (n := 2), one_mul]
      · exact rough_eq_self (by norm_num) (fun q hq hd => by
          rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 hd]; norm_num)
      · intro q _ hd; exact Nat.le_of_dvd (by norm_num) hd
    rw [h3] at h2
    refine (Wt_mono_dvd (by norm_num) le_rfl (by norm_num) h2).trans (le_of_eq ?_)
    unfold Wt; rw [Nat.Prime.divisors Nat.prime_three, Finset.sum_pair (by norm_num)]; norm_num
  have hE := E_ge (rough_ne_zero 2 _) hm1
  have s1 := S_ge' (p := 2) le_rfl (G ⧸ D) (α := 0) (β := 1) (by norm_num) (by norm_num)
  have s2 := S_ge' (p := 2) le_rfl C (α := 1) (β := 0) (by norm_num) (by norm_num)
  have h11 := Wt11 m
  rw [hcard, Wsplit Nat.card_pos.ne', ← hm, h11]
  suffices S 0 1 1 (G ⧸ D) + 3 * S 0 1 2 (G ⧸ D) + 3 * S 1 0 2 C ≤ S 0 1 1 G by push_cast; linarith
  rw [fib_total D]
  have := Fintype.ofFinite (G ⧸ D)
  have := Fintype.ofFinite C
  set good : G ⧸ D → Prop := fun x => ∃ y : C, ((y:G) : G ⧸ D) = x ∧ ¬ 2 ∣ orderOf y with hgood
  have hord : ∀ y : C, ¬ 2 ∣ orderOf y → orderOf (((y:G) : G ⧸ D)) = orderOf y := by
    intro y hy
    rw [← Subgroup.orderOf_coe] at hy ⊢
    refine Nat.dvd_antisymm (orderOf_map_dvd (QuotientGroup.mk' D) (y:G)) ?_
    set v := orderOf (((y:G) : G ⧸ D)) with hv
    have h1 : (y:G)^v ∈ D := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hv, pow_orderOf_eq_one]
    have h2 : (y:G)^(v*4) = 1 := by
      rw [pow_mul, ← hD]; exact orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard D h1)
    have h3 := orderOf_dvd_of_pow_eq_one h2
    have : Nat.Coprime (orderOf (y:G)) 4 := by
      have := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hy).pow_left 2
      exact this.symm
    exact this.dvd_of_dvd_mul_right h3
  have hgs : S 1 0 2 C ≤ ∑ x : G ⧸ D, if good x then 1 / (Nat.totient (orderOf x) : ℚ) else 0 := by
    unfold S
    rw [gsum_eq, ← Finset.sum_filter, ← Finset.sum_filter]
    have hinj : Set.InjOn (fun y : C => ((y:G) : G ⧸ D)) (Finset.univ.filter (fun y : C => IsR 2 (orderOf y)) : Finset C) := by
      intro y hy y' hy' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
      rw [isR_two, ← Subgroup.orderOf_coe] at hy hy'
      have h1 : (y:G)⁻¹ * y' ∈ D := QuotientGroup.eq.1 e
      have hcom : Commute ((y:G)⁻¹ * y') (y:G) := Subgroup.mem_centralizer_iff.1 y.2 _ h1
      obtain ⟨i, hi⟩ := isPow_iff D hDp h1
      have hco : Nat.Coprime (2^i) (orderOf (y:G) * orderOf (y':G)) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (fun h => by
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h|h
          · exact hy h
          · exact hy' h)).pow_left _
      have e3 : ((y:G)⁻¹ * y') * y = 1 * y' := by rw [hcom.eq]; group
      exact Subtype.ext (dec_unique hco hcom (Commute.one_left _) e3 hi.dvd (by simp) (dvd_mul_right _ _) (dvd_mul_left _ _)).2
    rw [Finset.sum_congr rfl (g := fun y : C => (fun x : G ⧸ D => 1 / (Nat.totient (orderOf x) : ℚ)) ((y:G) : G ⧸ D))]
    · refine (Finset.sum_image (f := fun x : G ⧸ D => 1 / (Nat.totient (orderOf x) : ℚ)) hinj).symm.le.trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have hy := isR_two.1 (Finset.mem_filter.1 hy).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, rfl, hy⟩
    · intro y hy
      have hy := isR_two.1 (Finset.mem_filter.1 hy).2
      simp only [hord y hy]; unfold hf; simp
  have key : S 0 1 1 (G ⧸ D) + 3 * S 0 1 2 (G ⧸ D) + 3 * ∑ x : G ⧸ D, (if good x then 1 / (Nat.totient (orderOf x) : ℚ) else 0)
      ≤ gsum (G ⧸ D) (fun x => gsum G (fun y => if (y : G ⧸ D) = x then hf 0 1 (orderOf y) else 0)) := by
    rw [S1_eq]; unfold S
    rw [gsum_eq, gsum_eq, gsum_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : 2 ∣ orderOf x
    · have hng : ¬ good x := by
        rintro ⟨y, rfl, hy⟩; rw [hord y hy] at hx; exact hy hx
      rw [if_neg (by rw [isR_two]; exact not_not.2 hx), if_neg hng, mul_zero, add_zero, add_zero]
      exact fib_even D hD2 x hx
    · rw [if_pos (isR_two.2 hx)]
      by_cases hgx : good x
      · rw [if_pos hgx]
        obtain ⟨y, rfl, hy⟩ := hgx
        have hCn : Cn D (y:G) = D := by
          ext u; rw [mem_Cn]
          exact ⟨fun h => h.1, fun h => ⟨h, Subgroup.mem_centralizer_iff.1 y.2 u h⟩⟩
        have hy' : ¬ 2 ∣ orderOf (y:G) := by rwa [Subgroup.orderOf_coe]
        have f1 := fib_odd D hD2 (y:G) hy' 4 (fun z hz => by
          have : Cn D z = D := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hz, hCn])
          rw [this, hkap])
        have o1 := orb_Cn D (y:G)
        rw [hCn] at o1
        have o2 : Nat.card (MulAction.orbit (Dc D) (y:G)) = 1 := by rw [hD] at o1; omega
        rw [o2] at f1
        refine le_trans (le_of_eq ?_) f1
        rw [hord y hy, ← Subgroup.orderOf_coe]
        unfold hf; push_cast; ring
      · rw [if_neg hgx, mul_zero, add_zero]
        obtain ⟨y1, rfl, hy2⟩ := odd_lift D hDp x hx
        rw [← hy2] at hx ⊢
        obtain ⟨j, t, hjt, hc, hb⟩ := fib_gen D hD2 y1 hx
        refine le_trans ?_ hb
        have hj2 : j ≠ 2 := by
          rintro rfl
          apply hgx
          have : Cn D y1 = D := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hc, hD2])
          refine ⟨⟨y1, ?_⟩, rfl, by rwa [← Subgroup.orderOf_coe]⟩
          rw [hC, Subgroup.mem_centralizer_iff]
          intro u hu
          have hu' : u ∈ Cn D y1 := by rw [this]; exact hu
          exact ((mem_Cn D).1 hu').2
        have hφ : (0:ℚ) < Nat.totient (orderOf y1) := by exact_mod_cast Nat.totient_pos.2 (orderOf_pos y1)
        unfold hf
        rw [mul_div_assoc', ← add_div]
        refine div_le_div_of_nonneg_right ?_ hφ.le
        have : (j = 0 ∧ t = 2) ∨ (j = 1 ∧ t = 1) := by omega
        rcases this with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> push_cast <;> linarith
  linarith

/-- reduction modulo any normal 2-subgroup -/
lemma red_all {d : ℕ} (hD : Nat.card D = 2^d)
    (IH : Wt 0 1 (Nat.card (G ⧸ D)) ≤ S 0 1 1 (G ⧸ D)) : Wt 0 1 (Nat.card G) ≤ S 0 1 1 G := by
  by_cases hg : ∀ y0 : G, ¬ 2 ∣ orderOf y0 → Nat.card (Cn D y0) = 1 → 3 ≤ d ∨ d = 0
  · exact red_good D hD hg IH
  · push Not at hg
    obtain ⟨y0, h1, h2, h3, h4⟩ := hg
    have : d = 1 ∨ d = 2 := by omega
    rcases this with rfl|rfl
    · exfalso
      rw [pow_one] at hD
      have hbot : Cn D y0 = ⊥ := Subgroup.card_eq_one.1 h2
      -- the two elements of `D` are `1` and `u`
      obtain ⟨u, hu, huniq⟩ : ∃ u : D, u ≠ 1 ∧ ∀ w : D, w ≠ 1 → w = u := by
        obtain ⟨b, hb, hb'⟩ := (Nat.card_eq_two_iff' (1 : D)).1 hD
        exact ⟨b, hb, hb'⟩
      have h5 : (⟨y0 * u * y0⁻¹, hDn.conj_mem _ u.2 y0⟩ : D) = u := by
        apply huniq; intro h
        have := congrArg Subtype.val h
        simp only [Subgroup.coe_one, conj_eq_one_iff] at this
        exact hu (Subtype.ext this)
      have h6 : y0 * u * y0⁻¹ = u := congrArg Subtype.val h5
      have : (u:G) ∈ Cn D y0 := (mem_Cn D).2 ⟨u.2, (mul_inv_eq_iff_eq_mul.1 h6).symm⟩
      rw [hbot] at this
      exact hu (Subtype.ext (Subgroup.mem_bot.1 this))
    · exact red_V4 D (by rw [hD]; norm_num) y0 h1 h2 IH

end red
end CycEdge
namespace CycEdge
open Finset
open scoped Pointwise

/-- exact orbit formula for the sum over nontrivial `q`-elements -/
lemma local_eq {q : ℕ} (hq : q.Prime) {H : Type} [Group H] [Finite H] {b : ℕ}
    (hb : ∀ (u : H) (i : ℕ), orderOf u = q^i → i ≤ b) {α β : ℚ}
    [DecidablePred (IsQ q)] :
    gsum H (fun u => if IsQ q (orderOf u) then
      Wt α β (rough q (Nat.card (Subgroup.centralizer ({u} : Set H)))) / Nat.totient (orderOf u) else 0) =
    ∑ i ∈ range b, ∑ w ∈ orbs H (q^(i+1)), (oz w : ℚ) *
      Wt α β (rough q (Nat.card (Subgroup.centralizer ((w.out : Subgroup H) : Set H)))) := by
  classical
  have := Fintype.ofFinite H
  rw [gsum_eq, isQ_sum hq hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ u : H, (if orderOf u = q^(i+1) then Wt α β (rough q (Nat.card (Subgroup.centralizer ({u} : Set H)))) / (Nat.totient (orderOf u) : ℚ) else 0)
      = (if orderOf u = q^(i+1) then (fun n => Wt α β (rough q n) / (Nat.totient (q^(i+1)) : ℚ)) (Nat.card (Subgroup.centralizer ({u} : Set H))) else 0) := by
    intro u; split_ifs with h
    · rw [h]
    · rfl
  rw [(Finset.sum_congr rfl fun u _ => (h1 u).trans (if_congr Iff.rfl rfl rfl)).trans
    (level_sum (H := H) (M := ℚ) (q^(i+1)) (fun n => Wt α β (rough q n) / (Nat.totient (q^(i+1)) : ℚ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hφ : (0:ℚ) < Nat.totient (q^(i+1)) := by exact_mod_cast Nat.totient_pos.2 (pow_pos hq.pos _)
  field_simp

/-- the case without normal 2-subgroups -/
lemma main_H0 (G : Type) [Group G] [Finite G] (h0 : H0 G) : Wt 0 1 (Nat.card G) ≤ S 0 1 1 G := by
  classical
  have := Fintype.ofFinite G
  have hq := Nat.prime_two
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  set m := rough 2 (Nat.card G) with hm
  set a := (Nat.card G).factorization 2 with ha
  have hn : Nat.card G = 2^a * m := eq_two_pow_mul_rough hG0
  have hW : Wt 0 1 (Nat.card G) = Wt 0 1 m + a * Wt 1 1 m := by
    rw [hn, Wt_prime_pow_mul _ _ hq (not_dvd_rough hq), zero_add]
  have s1 := S_ge' (p := 2) le_rfl G (α := 0) (β := 1) (by norm_num) (by norm_num)
  have hstep := S_step 0 1 (p := 1) hq G
  norm_num at hstep
  have hcomp : gsum G (fun u => if IsQ 2 (orderOf u) then
      Wt 1 1 (rough 2 (Nat.card (Subgroup.centralizer ({u} : Set G)))) / Nat.totient (orderOf u) else 0) ≤
      gsum G (fun u => if IsQ 2 (orderOf u) then
      S 1 1 2 (Subgroup.centralizer ({u} : Set G)) / Nat.totient (orderOf u) else 0) := by
    rw [gsum_eq, gsum_eq]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs
    · exact div_le_div_of_nonneg_right (S_ge' le_rfl _ (by norm_num) (by norm_num)) (by positivity)
    · exact le_rfl
  obtain ⟨b, k, hbk, ⟨g, hg⟩, hb⟩ := top_level hq G
  rw [← ha] at hbk
  by_cases hfin : (a:ℚ) * Wt 1 1 m ≤ gsum G (fun u => if IsQ 2 (orderOf u) then
      Wt 1 1 (rough 2 (Nat.card (Subgroup.centralizer ({u} : Set G)))) / Nat.totient (orderOf u) else 0)
  · rw [hW, hstep]; linarith
  have est := local_est hq hb (α := 1) (β := 1) (by norm_num) le_rfl
  have hne : ∀ i < b, (orbs G (2^(i+1))).Nonempty := fun i hi => by
    obtain ⟨u, hu⟩ := level_exists (j := i+1) hq hg hi
    exact orbs_nonempty u hu
  set Y : ℕ → ℕ := fun i => ∑ w ∈ orbs G (2^(i+1)), oz w with hY
  set C : ℕ → ℚ := fun i => ∑ w ∈ orbs G (2^(i+1)), c2 (oz w) with hC
  have hG2 : ∀ i < b, G2 (Y i) (C i) := fun i hi => G2_sum _ (hne i hi) _ (fun w _ => oz_ne_zero w)
  have hWm : 0 ≤ Wt 1 1 m := Wt_nonneg (by norm_num) (by norm_num) _
  have hlt : ∑ i ∈ range b, C i < a := by
    by_contra hc
    push Not at hc
    apply hfin
    refine le_trans ?_ est
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hc hWm
  have hone : ∀ i < b, 1 ≤ C i := fun i hi => (hG2 i hi).one
  have hbC : (b:ℚ) ≤ ∑ i ∈ range b, C i := by
    have : ∑ i ∈ range b, (1:ℚ) ≤ ∑ i ∈ range b, C i :=
      Finset.sum_le_sum fun i hi => hone i (Finset.mem_range.1 hi)
    simpa using this
  have hk : k ≠ 0 := by
    rintro rfl
    rw [hbk] at hlt; simp only [add_zero] at hlt; linarith
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h2 : 2 ∣ Nat.card G := by
      rw [hn]; exact (dvd_pow_self 2 (by omega)).mul_right _
    have := Fact.mk hq
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have := hb u 1 (by rw [hu, pow_one])
    omega
  have hTe : TT 2 G = 1 + ∑ i ∈ range b, 2^i * Y i := by
    rw [TT_eq hq hb]; simp [hY]
  have hd : 2^(b+k) ∣ 1 + ∑ i ∈ range b, 2^i * Y i := by
    rw [← hTe, ← hbk]; exact frob hq _ G rfl
  have hT : 3 * 2^(b+k) ≤ 1 + ∑ i ∈ range b, 2^i * Y i := by
    rw [← hTe, ← hbk]; exact TT_ge h0 (by omega)
  have hY0 : Y 0 ≠ 1 := by
    intro h
    obtain ⟨w, hw⟩ := hne 0 (by omega)
    have h1 : oz w ≤ Y 0 := Finset.single_le_sum (f := fun w => oz w) (fun _ _ => Nat.zero_le _) hw
    have h2 := oz_ne_zero w
    have h3 := oz_ne_one h0 hw
    omega
  have h53 : ∀ i < b, i ≠ 0 → 5/3 ≤ C i := by
    intro i hi hi0
    obtain ⟨w, hw⟩ := hne i hi
    have h1 : c2 (oz w) ≤ C i := Finset.single_le_sum (f := fun w => c2 (oz w)) (fun _ _ => c2_nonneg _) hw
    have h2 := oz_ne_zero w
    have h3 := oz_ne_one h0 hw
    have h4 := oz_ne_three h0 hi0 hw
    exact ((c2_F2 h2).t53 (by omega)).trans h1
  rcases num_two hb0 hk Y C hG2 hY0 h53 hd hT with h|⟨rfl, rfl, h15⟩
  · rw [← hbk] at h; exact absurd h (not_le.2 hlt)
  -- exceptional case: `|P| = 4`, fifteen involutions
  have ha2 : a = 2 := by omega
  have hsub : ∃ w, orbs G (2^(0+1)) = {w} := by
    rw [← Finset.card_eq_one]
    have h1 := Finset.card_pos.2 (hne 0 (by omega))
    by_contra hc
    have h2 : 2 ≤ (orbs G (2^(0+1))).card := by omega
    have h3 : ((orbs G (2^(0+1))).card : ℚ) ≤ C 0 := by
      have := Finset.card_nsmul_le_sum (orbs G (2^(0+1))) (fun w => c2 (oz w)) 1 (fun w _ => (c2_F2 (oz_ne_zero w)).one)
      rw [nsmul_eq_mul, mul_one] at this; exact this
    have h4 : (2:ℚ) ≤ (orbs G (2^(0+1))).card := by exact_mod_cast h2
    rw [Finset.sum_range_one, ha2] at hlt
    push_cast at hlt; linarith
  obtain ⟨w, hw⟩ := hsub
  have hzw : oz w = 15 := by rw [← h15]; simp only [hY, hw, Finset.sum_singleton]
  have hwm : w ∈ orbs G (2^(0+1)) := by rw [hw]; simp
  have ho : rough 2 (oz w) * _ = rough 2 (Nat.card G) := orbit_centralizer hq _ (orbs_Cy hwm)
  set c := rough 2 (Nat.card (Subgroup.centralizer ((w.out : Subgroup G) : Set G))) with hc
  have h15r : rough 2 15 = 15 := rough_eq_self (by norm_num) (isR_two.2 (by norm_num))
  rw [hzw, h15r, ← hm] at ho
  by_cases hc1 : c = 1
  · have h60 : Nat.card G = 60 := by rw [hn, ha2, ← ho, hc1]; norm_num
    rw [h60]
    apply order60 G h60
    have h1 := level_card (H := G) (2^(0+1))
    rw [hw, Finset.sum_singleton, hzw] at h1
    norm_num at h1
    convert h1.ge
  · exfalso; apply hfin
    rw [local_eq hq hb, Finset.sum_range_one, hw, Finset.sum_singleton, hzw, ha2, ← hc, ← ho]
    have e1 := E_ge (rough_ne_zero 2 _) hc1
    have e2 := Wt_submul' (u := 15) (v := c)
    have e3 := Wt11 c
    have d15 : Nat.divisors 15 = {1, 3, 5, 15} := by decide +kernel
    have o3 : om 3 = 1 := by rw [om, Nat.Prime.primeFactors Nat.prime_three]; rfl
    have o5 : om 5 = 1 := by rw [om, Nat.Prime.primeFactors Nat.prime_five]; rfl
    have o15 : om 15 = 2 := by rw [show 15 = 3*5 by norm_num, om_mul (by norm_num), o3, o5]
    have t1 : Wt 1 0 15 = 4 := by unfold Wt; rw [d15]; norm_num
    have t2 : Wt 0 1 15 = 4 := by
      unfold Wt; rw [d15]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, om_one, o3, o5, o15]; norm_num
    rw [t1, t2] at e2
    rw [← hc] at e1
    have e4 : 0 ≤ Wt 1 1 c := Wt_nonneg (by norm_num) (by norm_num) _
    push_cast; linarith

/-- For every finite group, the cyclic group of the same order minimises the edge sum. -/
theorem main_all : ∀ n, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → Wt 0 1 (Nat.card G) ≤ S 0 1 1 G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn
  by_cases h0 : H0 G
  · exact main_H0 G h0
  · unfold H0 at h0
    push Not at h0
    obtain ⟨D, hDn, hDp, hD⟩ := h0
    have := Fact.mk Nat.prime_two
    obtain ⟨d, hd⟩ := IsPGroup.iff_card.1 hDp
    refine red_all D hd (ih (Nat.card (G ⧸ D)) ?_ (G ⧸ D) rfl)
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup D]
    have h1 : 1 < Nat.card D := by
      have h2 : Nat.card D ≠ 1 := fun h => hD (Subgroup.card_eq_one.1 h)
      have : 0 < Nat.card D := Nat.card_pos
      omega
    have h2 : 0 < Nat.card (G ⧸ D) := Nat.card_pos
    nlinarith

end CycEdge

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05784.main := by
  intro G _ _ _
  have h1 := CycEdge.main_all _ G rfl
  rw [← CycEdge.bridge, ← CycEdge.bridge_cyc _ Nat.card_pos.ne'] at h1
  exact_mod_cast h1
