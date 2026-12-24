import OMAReductions.R_OeisA34693_exists_k_R2
import Mathlib

-- Credit: @para1lel

/-!
# A median criterion for A034693

The parent step of @perturbedmuffin asks for more than floor(√n)
prime powers 1+nk with 1 ≤ k < n whenever n ≥ 841. We give a
sufficient criterion using just primes. The new input still needed
is a pointwise comparison to the median, stated as H2 below.

For any finite set s of primes choose one forbidden class for each.
Let A be the size of the remaining subset of [0,L). We count over
the full finite space of systems of forbidden classes.

* moments proves E[A]=μ=L∏(1−1/p) and Var[A] ≤ μ. For a pair of
  positions x,y, the number of allowed choices at p is
  (p−2)+[x≡y mod p]. Expand using nonnegative coefficients.
  For fixed x, at most L/d other positions share its residues on
  any subcollection with product d. This gives the independent
  upper bound for the total off-diagonal contribution.
* For n ≥ 841, L=n−1, and any subset of the primes below n,
  mean_bound gives μ ≥ 1.9 floor(√n). Group possible primes by
  blocks of six after 300. The cube of the inverse density has
  linear growth, starting at an exact finite product.
* typical_sieves proves H1. A strict majority of all systems leave
  more than 1.5 floor(√n) positions. upper_test also gives a
  sufficient numerical test for a comparison with the median.
* In H2 take all primes p < n not dividing n. The distinguished
  system forbids −1−1/n modulo p. It exists by banned. H2 asks
  whether this system leaves at least two thirds of the lower
  median count. Then the variable k=x+1 gives enough survivors.
  Each n*k+1 lies strictly below n², so every survivor is prime.
-/

namespace OMA.R_OeisA34693_exists_k_R2_H1_R1
open Finset
open scoped BigOperators
noncomputable section

lemma joint {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {x y : ℕ}
    (h : ∀ p ∈ s, x % p = y % p) :
    x % (∏ p ∈ s, p) = y % (∏ p ∈ s, p) := by
  suffices hd : ∀ z : ℕ, (∀ p ∈ s, p ∣ z) → (∏ p ∈ s, p) ∣ z by
    rcases le_total x y with hxy | hyx
    · apply (Nat.modEq_iff_dvd' hxy).mpr
      exact hd _ fun p hp => (Nat.modEq_iff_dvd' hxy).mp (h p hp)
    · symm
      apply (Nat.modEq_iff_dvd' hyx).mpr
      exact hd _ fun p hp => (Nat.modEq_iff_dvd' hyx).mp (h p hp).symm
  clear h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro z hz
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply (Nat.coprime_primes (hs p (mem_insert_self ..)) (hs' q hq)).mpr
      rintro rfl
      contradiction
    rw [prod_insert hp]
    exact hc.mul_dvd_of_dvd_of_dvd (hz p (mem_insert_self ..))
      (ih hs' z fun q hq => hz q (mem_insert_of_mem hq))

/-- For x in a length-L interval and distinct prime moduli, at most
L divided by their product other entries match x simultaneously. -/
lemma bucket {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {L x : ℕ} (hx : x ∈ range L) :
    ∑ y ∈ (range L).erase x, (∏ p ∈ s, if x % p = y % p then (1 : ℝ) else 0)
    ≤ (L : ℝ) * ∏ p ∈ s, (1 / (p : ℝ)) := by
  classical
  let M := ∏ p ∈ s, p
  have hM : 0 < M := prod_pos (fun p hp => (hs p hp).pos)
  let t := (range L).filter (fun y => ∀ p ∈ s, x % p = y % p)
  have hc : t.card ≤ L / M + 1 := by
    rw [← card_range (L / M + 1)]
    apply card_le_card_of_injOn (fun y => y / M)
    · intro y hy
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hy).1).le))
    · intro u hu v hv he
      have hmu : x % M = u % M := joint hs (mem_filter.mp hu).2
      have hmv : x % M = v % M := joint hs (mem_filter.mp hv).2
      change u / M = v / M at he
      have hu' := Nat.mod_add_div u M
      rw [he, ← hmu, hmv, Nat.mod_add_div] at hu'
      exact hu'.symm
  have hxt : x ∈ t := mem_filter.mpr ⟨hx, by simp⟩
  have hle : (t.erase x).card ≤ L / M := by
    rw [card_erase_of_mem hxt]
    exact Nat.sub_le_iff_le_add.mpr hc
  have hprod (y : ℕ) :
      (∏ p ∈ s, if x % p = y % p then (1 : ℝ) else 0) =
      if ∀ p ∈ s, x % p = y % p then 1 else 0 := by
    split
    · next h => exact prod_eq_one fun p hp => if_pos (h p hp)
    · next h =>
        push Not at h
        obtain ⟨p, hp, hn⟩ := h
        exact prod_eq_zero hp (if_neg hn)
  simp_rw [hprod]
  rw [sum_boole, prod_div_distrib, prod_const_one, ← Nat.cast_prod]
  have he : ((range L).erase x).filter (fun y => ∀ p ∈ s, x % p = y % p) = t.erase x := by
    ext y
    simp [t, and_assoc]
  rw [he, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by exact_mod_cast hM : (0 : ℝ) < (M : ℝ))).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hM).mp hle

/-- Expand the number of allowed pairs as a product with nonnegative
coefficients. The nonconstant local term tests equality of residues.
Outside the diagonal its joint sum has the independent upper bound. -/
lemma pair_row {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {L x : ℕ} (hx : x ∈ range L) :
    ∑ y ∈ range L, (∏ p ∈ s, ((if x % p = y % p then (1:ℝ) else 0) + (p-2)))
    ≤ (∏ p ∈ s, ((p:ℝ)-1)) + (L:ℝ) * ∏ p ∈ s, (((p:ℝ)-1)^2 / p) := by
  have hdiag : (∏ p ∈ s, ((if x % p = x % p then (1:ℝ) else 0) + (p-2)))
      = ∏ p ∈ s, ((p:ℝ)-1) := by
    apply prod_congr rfl
    intro p _
    rw [if_pos rfl]
    ring
  rw [← add_sum_erase _ _ hx, hdiag]
  apply add_le_add_right
  have he : (∏ p ∈ s, (((p:ℝ)-1)^2 / p)) =
      ∏ p ∈ s, ((1 / (p:ℝ)) + (p-2)) := by
    apply prod_congr rfl
    intro p hp
    have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
    field_simp
    ring
  rw [he, prod_add]
  simp_rw [prod_add (fun p : ℕ => if x % p = _ % p then (1 : ℝ) else 0)]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [← sum_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · exact bucket (fun p hp => hs p (mem_powerset.mp ht hp)) hx
  · apply prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (by exact_mod_cast (hs p (mem_sdiff.mp hp).1).two_le)

lemma local_pair {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    ∑ r : Fin p, (if x % p ≠ r.val then (1 : ℝ) else 0) *
      (if y % p ≠ r.val then (1 : ℝ) else 0) =
      (if x % p = y % p then (1:ℝ) else 0) + (p-2) := by
  let u : Fin p := ⟨x % p, Nat.mod_lt _ hp⟩
  let v : Fin p := ⟨y % p, Nat.mod_lt _ hp⟩
  have he (r : Fin p) :
      (if x % p ≠ r.val then (1 : ℝ) else 0) * (if y % p ≠ r.val then (1 : ℝ) else 0) =
      1 - (if u = r then 1 else 0) - (if v = r then 1 else 0) +
        (if u = r then (if v = u then 1 else 0) else 0) := by
    change (if u.val ≠ r.val then (1 : ℝ) else 0) * (if v.val ≠ r.val then (1 : ℝ) else 0) = _
    simp only [ne_eq, ← Fin.ext_iff]
    by_cases hu : u = r
    · subst r; by_cases hv : v = u <;> simp [hv]
    · by_cases hv : v = r <;> simp [hu, hv]
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, Fintype.sum_ite_eq,
    Fintype.sum_ite_eq, Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [show (v = u) = (x % p = y % p) from propext (Fin.ext_iff.trans eq_comm)]
  ring

lemma both_count {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (x y : ℕ) :
    ∑ r : (p : s) → Fin p.val, (if ∀ p : s, x % p.val ≠ (r p).val then (1 : ℝ) else 0) *
      (if ∀ p : s, y % p.val ≠ (r p).val then (1 : ℝ) else 0) =
      ∏ p ∈ s, ((if x % p = y % p then (1:ℝ) else 0) + (p-2)) := by
  have fact (r : (p : s) → Fin p.val) (x : ℕ) :
      (if ∀ p : s, x % p.val ≠ (r p).val then (1 : ℝ) else 0) =
      ∏ p : s, if x % p.val ≠ (r p).val then (1 : ℝ) else 0 := by
    symm
    split
    · next h => exact prod_eq_one fun p _ => if_pos (h p)
    · next h =>
        push Not at h
        obtain ⟨p, hp⟩ := h
        exact prod_eq_zero (mem_univ p) (if_neg (not_not.mpr hp))
  simp_rw [fact, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun p : s => fun r : Fin p.val =>
    (if x % p.val ≠ r.val then (1 : ℝ) else 0) * (if y % p.val ≠ r.val then (1 : ℝ) else 0))]
  rw [← prod_finset_coe (fun p : ℕ => (if x % p = y % p then (1:ℝ) else 0) + (p-2)) s]
  apply prod_congr rfl
  intro p _
  exact local_pair (hs p.val p.property).pos x y

lemma one_count {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (x : ℕ) :
    ∑ r : (p : s) → Fin p.val, (if ∀ p : s, x % p.val ≠ (r p).val then (1 : ℝ) else 0) =
      ∏ p ∈ s, ((p:ℝ)-1) := by
  have h := both_count hs x x
  have e (a : Prop) [Decidable a] : (if a then (1:ℝ) else 0) * (if a then 1 else 0) =
      (if a then 1 else 0) := by split <;> simp
  simp only [e, if_true] at h
  rw [h]
  apply prod_congr rfl
  intro p _
  ring

lemma moments {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (L : ℕ) :
    let A (r : (p : s) → Fin p.val) := ((range L).filter
      (fun x => ∀ p : s, x % p.val ≠ (r p).val)).card
    let W := Fintype.card ((p : s) → Fin p.val)
    let μ := (L : ℝ) * ∏ p ∈ s, ((p:ℝ)-1) / p
    (∑ r, (A r : ℝ)) = W * μ ∧
    (∑ r, ((A r : ℝ) - μ)^2) ≤ W * μ := by
  intro A W μ
  let B (x : ℕ) (r : (p : s) → Fin p.val) :=
    (if ∀ p : s, x % p.val ≠ (r p).val then (1 : ℝ) else 0)
  have hA (r : (p : s) → Fin p.val) : (A r : ℝ) = ∑ x ∈ range L, B x r :=
    (sum_boole _ _).symm
  have hW : (W : ℝ) = ∏ p ∈ s, (p:ℝ) := by
    unfold W
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Nat.cast_prod]
    exact prod_finset_coe (fun p : ℕ => (p:ℝ)) s
  have hp (p : ℕ) (h : p ∈ s) : (p:ℝ) ≠ 0 := by exact_mod_cast (hs p h).ne_zero
  have wm : (W:ℝ) * μ = L * ∏ p ∈ s, ((p:ℝ)-1) := by
    unfold μ
    rw [hW, mul_left_comm, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun p h => mul_div_cancel₀ _ (hp p h)
  have wm2 : (W:ℝ) * μ ^ 2 = L * ((L:ℝ) * ∏ p ∈ s, (((p:ℝ)-1)^2 / p)) := by
    unfold μ
    rw [hW, mul_pow, mul_left_comm, ← prod_pow, ← prod_mul_distrib, sq (L:ℝ), mul_assoc]
    congr 2
    apply prod_congr rfl
    intro p h
    have := hp p h
    field_simp
  have first : (∑ r, (A r : ℝ)) = W * μ := by
    simp_rw [hA]
    rw [sum_comm, wm]
    simp_rw [show ∀ x, (∑ r, B x r) = ∏ p ∈ s, ((p:ℝ)-1) from one_count hs]
    rw [sum_const, card_range, nsmul_eq_mul]
  have second : (∑ r, (A r : ℝ)^2) ≤ W * μ + W * μ^2 := by
    have ex (r : (p : s) → Fin p.val) :
        (A r : ℝ)^2 = ∑ x ∈ range L, ∑ y ∈ range L, B x r * B y r := by
      rw [hA, sq, sum_mul]
      simp_rw [mul_sum]
    simp_rw [ex]
    rw [sum_comm, wm, wm2, ← mul_add]
    have hr (b:ℝ) : L * b = ∑ _x ∈ range L, b := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [hr]
    refine sum_le_sum fun x hx => ?_
    rw [sum_comm]
    simp_rw [show ∀ y, (∑ r, B x r * B y r) =
      ∏ p ∈ s, ((if x % p = y % p then (1:ℝ) else 0) + (p-2)) from both_count hs x]
    exact pair_row hs hx
  refine ⟨first, ?_⟩
  simp_rw [sub_sq, show ∀ a : ℝ, 2*a*μ = 2*μ*a from fun a => by ring]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, first]
  dsimp [W] at *
  linarith

set_option maxRecDepth 16000 in
lemma wheel_base :
    (∏ p ∈ Nat.primesBelow 302, (p:ℝ) / (p-1))^3 ≤ 1188 := by
  have h : (∏ p ∈ Nat.primesBelow 302, p)^3 ≤
      1188 * (∏ p ∈ Nat.primesBelow 302, (p-1))^3 := by decide +kernel
  have hp (p : ℕ) (h : p ∈ Nat.primesBelow 302) : 1 < p :=
    (Nat.prime_of_mem_primesBelow h).one_lt
  have hd : 0 < ∏ p ∈ Nat.primesBelow 302, ((p:ℝ)-1) :=
    prod_pos fun p h => sub_pos.mpr (by exact_mod_cast hp p h)
  have hc : ∏ p ∈ Nat.primesBelow 302, ((p:ℝ)-1) =
      ∏ p ∈ Nat.primesBelow 302, ((p-1:ℕ):ℝ) := by
    apply prod_congr rfl
    intro p h
    rw [Nat.cast_sub (hp p h).le, Nat.cast_one]
  rw [prod_div_distrib, div_pow, div_le_iff₀ (pow_pos hd _), hc,
    ← Nat.cast_prod, ← Nat.cast_prod]
  exact_mod_cast h

lemma compare_products {s t : Finset ℕ} (h : s ⊆ t) (ht : ∀ p ∈ t, 1 < p) :
    (∏ p ∈ s, (p:ℝ) / (p-1)) ≤ ∏ p ∈ t, (p:ℝ) / (p-1) := by
  have h1 (p : ℕ) (hp : p ∈ t) : (1:ℝ) ≤ p / ((p:ℝ)-1) := by
    have hu : (1:ℝ) < p := by exact_mod_cast ht p hp
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact prod_le_prod_of_subset_of_one_le h (fun p hp => (zero_le_one.trans (h1 p (h hp))))
    (fun p hp _ => h1 p hp)

lemma six_step (x : ℝ) (hx : 0 ≤ x) :
    (24*(50+x)-12) * (((6*(50+x)+5) / (6*(50+x)+4)) *
      ((6*(50+x)+7)/(6*(50+x)+6)))^3 ≤ 24*(50+x+1)-12 := by
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- After 300, enlarge the product using *both* possible prime
positions in each block of six. The cube has linear growth. -/
lemma wheel_six (j : ℕ) (hj : 50 ≤ j) :
    (∏ p ∈ Nat.primesBelow (6*j+2), (p:ℝ)/(p-1))^3 ≤ 24*(j:ℝ)-12 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num; rw [← prod_div_distrib]; exact wheel_base
  | succ j hj ih =>
    let t := insert (6*j+5) (insert (6*j+7) (Nat.primesBelow (6*j+2)))
    have h : Nat.primesBelow (6*(j+1)+2) ⊆ t := by
      intro p hp
      obtain ⟨hl, hpr⟩ := Nat.mem_primesBelow.mp hp
      simp only [t, mem_insert, Nat.mem_primesBelow, hpr, and_true]
      by_cases hc : p < 6*j+2
      · omega
      have h2 := hpr.eq_two_or_odd.resolve_left (by omega)
      have h3 : ¬ 3 ∣ p := fun hd => ((Nat.dvd_prime hpr).mp hd).elim (by omega) (by omega)
      omega
    have ht : ∀ p ∈ t, 1 < p := by
      intro p hp
      simp only [t, mem_insert, Nat.mem_primesBelow] at hp
      rcases hp with rfl | rfl | ⟨_, h⟩
      · omega
      · omega
      · exact h.one_lt
    have hu := compare_products h ht
    have hn : 0 ≤ ∏ p ∈ Nat.primesBelow (6*(j+1)+2), (p:ℝ)/(p-1) := by
      apply prod_nonneg
      intro p hp
      have hp' : (1:ℝ) < p := by exact_mod_cast ht p (h hp)
      exact div_nonneg (by positivity) (by linarith)
    apply le_trans (pow_le_pow_left₀ hn hu 3)
    have hn5 : 6*j+5 ∉ insert (6*j+7) (Nat.primesBelow (6*j+2)) := by
      simp only [mem_insert, Nat.mem_primesBelow]
      omega
    have hn7 : 6*j+7 ∉ Nat.primesBelow (6*j+2) := by
      rw [Nat.mem_primesBelow]
      omega
    unfold t
    rw [prod_insert hn5, prod_insert hn7, ← mul_assoc, mul_pow, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ih ?_) ?_
    · push_cast
      have : 0 ≤ (6:ℝ) * j := by positivity
      exact pow_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith))
        (div_nonneg (by positivity) (by linarith))) _
    · push_cast
      have hj' : (50:ℝ) ≤ j := by exact_mod_cast hj
      have h6 := six_step ((j:ℝ)-50) (by linarith)
      rw [show (50:ℝ)+(j-50) = j by ring] at h6
      rw [show (6:ℝ)*j+5-1 = 6*j+4 by ring, show (6:ℝ)*j+7-1 = 6*j+6 by ring]
      exact h6

lemma inverse_sieve_bound {n : ℕ} (hn : 840 < n) {s : Finset ℕ}
    (hs : s ⊆ Nat.primesBelow n) :
    (∏ p ∈ s, (p:ℝ)/(p-1))^3 ≤ 4*(n:ℝ) := by
  let j := (n+3)/6
  have hj : 50 ≤ j := by unfold j; omega
  have hs' : s ⊆ Nat.primesBelow (6*j+2) := by
    intro p hp
    obtain ⟨hl, hpr⟩ := Nat.mem_primesBelow.mp (hs hp)
    exact Nat.mem_primesBelow.mpr ⟨by unfold j; omega, hpr⟩
  have h := compare_products hs' (fun p hp => (Nat.prime_of_mem_primesBelow hp).one_lt)
  have hpos : 0 ≤ ∏ p ∈ s, (p:ℝ)/(p-1) := by
    apply prod_nonneg
    intro p hp
    have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow (hs hp)).one_lt
    exact div_nonneg (by positivity) (by linarith)
  refine (pow_le_pow_left₀ hpos h 3).trans ((wheel_six j hj).trans ?_)
  have hle : 6*j ≤ n+3 := by unfold j; omega
  linarith [show (6:ℝ)*j ≤ n+3 by exact_mod_cast hle]

lemma mean_bound {n : ℕ} (hn : 840 < n) {s : Finset ℕ}
    (hs : s ⊆ Nat.primesBelow n) :
    19 / 10 * (n.sqrt : ℝ) ≤ ((n-1:ℕ):ℝ) * ∏ p ∈ s, ((p:ℝ)-1) / p := by
  let M := ∏ p ∈ s, (p:ℝ)/(p-1)
  have hM : 0 < M := by
    apply prod_pos
    intro p hp
    have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow (hs hp)).one_lt
    exact div_pos (by linarith) (by linarith)
  have hI : M^3 ≤ 4*(n:ℝ) := inverse_sieve_bound hn hs
  have hi : (∏ p ∈ s, ((p:ℝ)-1) / p) = M⁻¹ := by
    unfold M
    rw [← prod_inv_distrib]
    simp only [inv_div]
  rw [hi, ← div_eq_mul_inv, le_div_iff₀ hM]
  have h29 : 29 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have h29' : (29:ℝ) ≤ n.sqrt := by exact_mod_cast h29
  have hsq : (n.sqrt:ℝ)^2 ≤ n := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hb : (n.sqrt:ℝ)^3 * 29 ≤ (n:ℝ)^2 := by
    calc
      _ ≤ (n.sqrt:ℝ)^3 * n.sqrt := by gcongr
      _ = ((n.sqrt:ℝ)^2)^2 := by ring
      _ ≤ _ := by gcongr
  have hn' : (840:ℝ) < n := by exact_mod_cast hn
  have ha : (99 / 100 : ℝ) * n ≤ ((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  calc
    _ = (19/10:ℝ)^3 * (n.sqrt:ℝ)^3 * M^3 := by ring
    _ ≤ (19/10:ℝ)^3 * (n.sqrt:ℝ)^3 * (4*n) := by gcongr
    _ ≤ ((99/100:ℝ) * n)^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ n by positivity),
        show 0 ≤ (n:ℝ)^3 by positivity]
    _ ≤ _ := by gcongr

lemma lower_half {α : Type} [Fintype α] (A : α → ℕ) (ha : 0 < Fintype.card α)
    (b : ℕ) (hb : 29 ≤ b) (μ : ℝ) (hm : 19/10 * (b:ℝ) ≤ μ)
    (hv : ∑ r, ((A r : ℝ) - μ)^2 ≤ Fintype.card α * μ) :
    2 * (univ.filter (fun r => 2 * A r ≤ 3*b)).card < Fintype.card α := by
  let s := univ.filter (fun r => 2 * A r ≤ 3*b)
  let u := μ - 3/2 * b
  have hb' : (29:ℝ) ≤ b := by exact_mod_cast hb
  have hu : (11:ℝ) < u := by unfold u; linarith
  have hsmall : 2*μ < u^2 := by
    have he : 2*μ ≤ 10*u := by unfold u; linarith
    nlinarith
  have hc : (s.card : ℝ) * u^2 ≤ Fintype.card α * μ := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ hv
    calc
      _ ≤ ∑ r ∈ s, ((A r:ℝ)-μ)^2 := by
        apply sum_le_sum
        intro r hr
        have h : 2 * A r ≤ 3*b := (mem_filter.mp hr).2
        have h' : (2:ℝ) * A r ≤ 3*b := by exact_mod_cast h
        rw [← neg_sq ((A r:ℝ)-μ)]
        have : u ≤ -((A r:ℝ)-μ) := by unfold u; linarith
        exact pow_le_pow_left₀ (by linarith) this 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  by_contra! hbad
  have ht : (Fintype.card α:ℝ) ≤ 2 * s.card := by exact_mod_cast hbad
  have hp : (0:ℝ) < Fintype.card α := by exact_mod_cast ha
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg u),
    mul_lt_mul_of_pos_left hsmall hp]

/-- For any subset of the primes below n, over half the choices of
one banned residue per prime leave more than 3 floor(√n) / 2 positions. -/
def H1 : Prop := ∀ n : ℕ, 840 < n → ∀ s ⊆ Nat.primesBelow n,
    let A (r : (p : s) → Fin p.val) := ((range (n-1)).filter
      (fun x => ∀ p : s, x % p.val ≠ (r p).val)).card
    2 * (univ.filter (fun r => 2 * A r ≤ 3 * n.sqrt)).card <
      Fintype.card ((p : s) → Fin p.val)

/-- Pointwise comparison with the median at the particular residues
for k = x+1. A prime divisor of n has no banned class and is omitted. -/
def H2 : Prop := ∀ n : ℕ, 840 < n →
    let s := (Nat.primesBelow n).filter (fun p => ¬ p ∣ n)
    let A (r : (p : s) → Fin p.val) := ((range (n-1)).filter
      (fun x => ∀ p : s, x % p.val ≠ (r p).val)).card
    ∀ c : (p : s) → Fin p.val, (∀ p, p.val ∣ n * ((c p).val + 1) + 1) →
      Fintype.card ((p : s) → Fin p.val) ≤
        2 * (univ.filter (fun r => 2 * A r ≤ 3 * A c)).card

theorem typical_sieves : H1 := by
  intro n hn s hs A
  have hpr (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesBelow (hs hp)
  have ha : 0 < Fintype.card ((p : s) → Fin p.val) :=
    Fintype.card_pos_iff.mpr ⟨fun p => ⟨0, (hpr p.val p.property).pos⟩⟩
  exact lower_half A ha n.sqrt (Nat.le_sqrt.mpr (by omega)) _
    (mean_bound hn hs) (moments hpr (n-1)).2

/-- A sufficient numerical test for the comparison in H2. If the
threshold lies at least sqrt(2μ) above the mean, the upper tail has
mass at most one half. -/
lemma upper_test {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (L C : ℕ) (μ : ℝ) (he : μ = (L:ℝ) * ∏ p ∈ s, ((p:ℝ)-1) / p)
    (hμ : 0 < μ) (hc : 2*μ < 3*C) (ht : 8*μ ≤ (3*C - 2*μ)^2) :
    let A (r : (p : s) → Fin p.val) := ((range L).filter
      (fun x => ∀ p : s, x % p.val ≠ (r p).val)).card
    Fintype.card ((p : s) → Fin p.val) ≤
      2 * (univ.filter (fun r => 2 * A r ≤ 3 * C)).card := by
  intro A
  let good := univ.filter (fun r => 2 * A r ≤ 3 * C)
  let bad := univ \ good
  have hv : ∑ r, ((A r : ℝ) - μ)^2 ≤ Fintype.card ((p : s) → Fin p.val) * μ := by
    rw [he]
    exact (moments hs L).2
  have hb : (bad.card:ℝ) * (2*μ) ≤ Fintype.card ((p : s) → Fin p.val) * μ := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ hv
    calc
      _ ≤ ∑ r ∈ bad, ((A r:ℝ)-μ)^2 := by
        apply sum_le_sum
        intro r hr
        have h : ¬ 2 * A r ≤ 3*C :=
          fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hh : 3*(C:ℝ) < 2*A r := by exact_mod_cast not_le.mp h
        nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hnr : (2:ℝ) * bad.card ≤ Fintype.card ((p : s) → Fin p.val) :=
    (mul_le_mul_iff_left₀ hμ).mp (by linarith)
  have hn : 2 * bad.card ≤ Fintype.card ((p : s) → Fin p.val) := by exact_mod_cast hnr
  have hb' : bad.card + good.card = Fintype.card ((p : s) → Fin p.val) := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  change _ ≤ 2 * good.card
  omega


/-- The distinguished system is realized by the residue -1-1/n. -/
lemma banned {n p : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    ∃ c : Fin p, ∀ x : ℕ, p ∣ n * (x+1)+1 ↔ x % p = c.val := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (n:ZMod p) ≠ 0 := fun e => h ((ZMod.natCast_eq_zero_iff ..).mp e)
  let b := -1 - (n : ZMod p)⁻¹
  refine ⟨⟨b.val, ZMod.val_lt b⟩, ?_⟩
  intro x
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have he : x % p = b.val ↔ (x : ZMod p) = b := by
    calc
      x % p = b.val ↔ x ≡ b.val [MOD p] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (ZMod.val_lt b)]
      _ ↔ _ := by rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [he]
  conv_rhs => rw [← mul_right_inj' hn]
  unfold b
  rw [mul_sub, mul_inv_cancel₀ hn]
  constructor <;> intro ha <;> linear_combination ha

lemma comparison_count (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 840 < n) :
    n.sqrt < ((Finset.Ico 1 n).filter (fun k =>
      ∀ p ∈ (Nat.primesBelow n).filter (fun p => ¬ p ∣ n), ¬ p ∣ n*k+1)).card := by
  let s := (Nat.primesBelow n).filter (fun p => ¬ p ∣ n)
  let T (r : (p : s) → Fin p.val) := (range (n-1)).filter
      (fun x => ∀ p : s, x % p.val ≠ (r p).val)
  have hr (p : s) : ∃ c : Fin p.val, ∀ x : ℕ, p.val ∣ n * (x+1) + 1 ↔ x % p.val = c.val :=
    banned (Nat.prime_of_mem_primesBelow (mem_filter.mp p.property).1)
      (mem_filter.mp p.property).2
  choose c hc using hr
  have hcan : ∀ p, p.val ∣ n * ((c p).val + 1) + 1 :=
    fun p => (hc p _).mpr (Nat.mod_eq_of_lt (c p).isLt)
  have hcard : n.sqrt < (T c).card := by
    by_contra! hu
    have hsub : univ.filter (fun r => 2 * (T r).card ≤ 3 * (T c).card) ⊆
        univ.filter (fun r => 2 * (T r).card ≤ 3 * n.sqrt) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hr1, hr2.trans (Nat.mul_le_mul_left 3 hu)⟩
    exact (h₁ n hn s (filter_subset _ _)).not_ge
      ((h₂ n hn c hcan).trans (Nat.mul_le_mul_left 2 (card_le_card hsub)))
  apply hcard.trans_le
  apply card_le_card_of_injOn (fun x => x+1)
  · intro x hx
    obtain ⟨hx', hf⟩ := mem_filter.mp hx
    have := mem_range.mp hx'
    change x + 1 ∈ _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    intro p hp hd
    exact hf ⟨p, hp⟩ ((hc ⟨p, hp⟩ x).mp hd)
  · intro x _ y _ h
    exact Nat.succ.inj h

lemma survivor_prime {n k : ℕ} (hn : 1 < n) (hk : k ∈ Finset.Ico 1 n)
    (h : ∀ p ∈ (Nat.primesBelow n).filter (fun p => ¬ p ∣ n), ¬ p ∣ n*k+1) :
    (n*k+1).Prime := by
  obtain ⟨hk1, hkn⟩ := mem_Ico.mp hk
  have hnk := Nat.mul_le_mul_left n hk1
  simp only [mul_one] at hnk
  by_contra hc
  let p := (n*k+1).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hd : p ∣ n*k+1 := Nat.minFac_dvd _
  have hs : p*p ≤ n*k+1 := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hc
  have hpn : p < n := by
    by_contra! hge
    have := Nat.mul_le_mul hge hge
    nlinarith [Nat.mul_le_mul_left n (show k+1 ≤ n by omega)]
  have hnd : ¬ p ∣ n := by
    intro he
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left he k)).mp hd)
  exact h p (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hpn, hp⟩, hnd⟩) hd

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R2.H1 := by
  intro h₁ h₂ n hn
  apply (comparison_count h₁ h₂ n hn).trans_le
  apply card_le_card
  intro k hk
  obtain ⟨hi, hd⟩ := mem_filter.mp hk
  have hp := survivor_prime (by omega) hi hd
  exact mem_filter.mpr ⟨hi, (isPrimePow_nat_iff _).mpr ⟨_, 1, hp, by decide, pow_one _⟩⟩

end
end OMA.R_OeisA34693_exists_k_R2_H1_R1

