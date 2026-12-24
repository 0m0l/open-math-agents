import OMAStatements.S_oeis_a048963

-- Problem: OEIS A048963, normality of concatenated prime reciprocal periods.
-- Source: https://oeis.org/A048963 (conjecture of Franklin T. Adams-Watters)
-- Credit: @Cameron-Lyons
-- Statement: @Dugongue
-- Thanks to @perturbedmuffin for the subgroup viewpoint and @vick33 for the
-- earlier conditional proof. The adapted parts are credited again below.

/-!
For a prime p other than 2 or 5, the cyclic windows in the period of 1/p
correspond to a multiplicative subgroup H, of size d. We prove the
following estimates from scratch.

* A Stepanov auxiliary polynomial bounds the intersections of H with
  its additive shifts. We use a sparse polynomial lemma for nonvanishing.
* A fourth moment on the additive Fourier side, summed over cosets,
  bounds each nonzero coefficient by 3 p^(7/32) sqrt(d).
* Fourier inversion transfers this to cyclic interval counts. For all
  primes up to P, the error per row is at most
  388 (P^(61/128) + d P^(-1/128)).
* A prime of order k divides 10^k - 1. Counting prime factors gives
  total length at least m^(3/2)/16 after m ≥ 64 rows. Chebyshev's
  estimate turns this into the required bound in terms of P.

This avoids a separate lower bound on the proportion of primes of
order at least p^(2/3). The cyclic-to-linear transfer also controls
the last, possibly incomplete, row.
-/

section
open Finset Polynomial
open scoped BigOperators Polynomial

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- The Euler derivative acts diagonally on monomials. -/
lemma eulerTerm (a : ZMod p) (n : ℕ) :
    X * derivative (C a * X ^ n) = C (a * n) * X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_C_mul, derivative_X_pow_succ, map_mul, Nat.cast_succ, pow_succ]
    ring

/-- A nonzero polynomial with at most m monomials of degree less than p
has multiplicity less than m at any nonzero point. Subtracting a multiple
of the polynomial from its Euler derivative removes one chosen term. -/
lemma sparse {ι : Type} (s : Finset ι) (e : ι → ℕ)
    (z : ZMod p) (hz : z ≠ 0)
    (hi : Set.InjOn e s) (he : ∀ i ∈ s, e i < p) (c : ι → ZMod p)
    (hd : (X - C z) ^ s.card ∣ ∑ i ∈ s, C (c i) * X ^ e i) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro i his
    by_cases h : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, hji⟩ := h
      let b (k : ι) := c k * ((e k : ZMod p) - e j)
      have hb : (X - C z) ^ (s.erase j).card ∣ ∑ k ∈ s.erase j, C (b k) * X ^ e k := by
        have hh : (∑ k ∈ s.erase j, C (b k) * X ^ e k) = ∑ k ∈ s, C (b k) * X ^ e k := by
          have hhh := sum_erase_add (s := s) (fun k => C (b k) * X ^ e k) hj
          have hbj : b j = 0 := by simp [b]
          rw [hbj, map_zero, zero_mul, add_zero] at hhh
          exact hhh
        rw [hh, card_erase_of_mem hj]
        let f := ∑ k ∈ s, C (c k) * X ^ e k
        have eqn : (∑ k ∈ s, C (b k) * X ^ e k) =
            X * derivative f - C (e j : ZMod p) * f := by
          unfold f
          rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply sum_congr rfl
          intro k _
          rw [eulerTerm]
          simp only [b, map_sub, map_mul]
          ring
        rw [eqn]
        exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hd) _)
          (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le s.card 1)).trans hd) _)
      have z0 := ih (s.erase j) (erase_ssubset hj) (hi.mono (erase_subset _ _))
        (fun k hk => he k (mem_of_mem_erase hk)) b hb i (mem_erase.mpr ⟨Ne.symm hji, his⟩)
      have hij : (e i : ZMod p) ≠ e j := by
        intro eqn
        have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp eqn
        exact hji (hi hj his (by
          rw [Nat.ModEq, Nat.mod_eq_of_lt (he i his), Nat.mod_eq_of_lt (he j hj)] at hm
          exact hm.symm))
      exact (mul_eq_zero.mp z0).resolve_right (sub_ne_zero.mpr hij)
    · have hs : s = {i} := by
        ext j
        rw [mem_singleton]
        exact ⟨fun hj => Classical.byContradiction fun hn => h ⟨j,hj,hn⟩, fun hj => hj.symm ▸ his⟩
      rw [hs, card_singleton, pow_one, sum_singleton] at hd
      have ev : eval z (C (c i) * X ^ e i) = 0 := dvd_iff_isRoot.mp hd
      rw [eval_mul, eval_C, eval_pow, eval_X] at ev
      exact (mul_eq_zero.mp ev).resolve_right (pow_ne_zero _ hz)

end
end PeriodDigits

end

section
open Finset Polynomial
open scoped BigOperators Polynomial

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev Slot (a b : ℕ) := Fin b × Fin b × Fin a

def aux {a b : ℕ} (d : ℕ) (z : ZMod p) (c : Slot a b → ZMod p) : (ZMod p)[X] :=
  ∑ t, C (c t) * (X ^ (d*t.2.1.val) * (X - C z) ^ (d*t.1.val) * X ^ t.2.2.val)

lemma aux_degree {a b d : ℕ} (z : ZMod p) (c : Slot a b → ZMod p) (ha : a ≤ d) :
    (aux d z c).natDegree ≤ 2*d*b := by
  apply natDegree_sum_le_of_forall_le
  intro t _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_)
  rw [natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_pow, mul_one]
  have h₁ := Nat.mul_le_mul_left d t.1.isLt
  have h₂ := Nat.mul_le_mul_left d t.2.1.isLt
  have hi := t.2.2.isLt
  rw [Nat.mul_succ] at h₁ h₂
  rw [mul_assoc]
  omega

/-- Distinct exponents in every layer, with room for sparse interpolation. -/
lemma inj_exp {a b d : ℕ} (ha : a ≤ d) :
    Function.Injective (fun t : Fin b × Fin a => d*t.1.val + t.2.val) := by
  intro t v he
  have ht := t.2.isLt
  have hv := v.2.isLt
  dsimp only at he
  have hk : t.1.val = v.1.val := by
    rcases lt_trichotomy t.1.val v.1.val with h | h | h
    · have h' := Nat.mul_le_mul_left d h
      rw [Nat.mul_succ] at h'
      omega
    · exact h
    · have h' := Nat.mul_le_mul_left d h
      rw [Nat.mul_succ] at h'
      omega
  rw [hk] at he
  exact Prod.ext (Fin.ext hk) (Fin.ext (by omega))

set_option maxHeartbeats 1000000 in
lemma aux_ne {a b d : ℕ} {z : ZMod p} {c : Slot a b → ZMod p}
    (hz : z ≠ 0) (hc : c ≠ 0) (ha : a ≤ d) (hcapa : b*a ≤ d) (hchar : d*b ≤ p) :
    aux d z c ≠ 0 := by
  classical
  let S := univ.filter (fun t : Slot a b => c t ≠ 0)
  have hs : S.Nonempty := by
    by_contra h
    apply hc
    ext t
    exact Classical.byContradiction (fun ht => h ⟨t, mem_filter.mpr ⟨mem_univ _,ht⟩⟩)
  obtain ⟨u,hu,hmin⟩ := S.exists_min_image (fun t => t.1.val) hs
  let k := u.1
  let P := X - C z
  let e (t : Fin b × Fin a) := d*t.1.val + t.2.val
  let L (m : Fin b) := ∑ t, C (c (m,t)) * X ^ e t
  have he : ∀ t ∈ (univ : Finset (Fin b × Fin a)), e t < p := by
    intro t _
    have h := Nat.mul_le_mul_left d t.1.isLt
    rw [Nat.mul_succ] at h
    have hi := t.2.isLt
    unfold e
    omega
  have hsum : aux d z c = ∑ m : Fin b, P ^ (d*m.val) * L m := by
    unfold aux Slot
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro m _
    dsimp only [L]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    dsimp only [e,P]
    rw [pow_add]
    ring
  have ht : P ^ (d*(k.val+1)) ∣
      ∑ m ∈ univ.erase k, P ^ (d*m.val) * L m := by
    apply Finset.dvd_sum
    intro m hm
    by_cases h : k.val < m.val
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.mul_le_mul_left d h)) _
    · have hl : L m = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        have hzero : c (m,t) = 0 := by
          by_contra hne
          have hp : k.val ≤ m.val := hmin (m,t) (mem_filter.mpr ⟨mem_univ _,hne⟩)
          exact (mem_erase.mp hm).1 (Fin.ext (by omega))
        rw [hzero, map_zero, zero_mul]
      rw [hl, mul_zero]
      exact dvd_zero _
  intro hzero
  rw [hsum, ← Finset.add_sum_erase _ _ (mem_univ k)] at hzero
  have hfirst := (dvd_add_left ht).mp (show P ^ (d*(k.val+1)) ∣
      P ^ (d*k.val) * L k + ∑ m ∈ univ.erase k, P ^ (d*m.val) * L m by
    rw [hzero]
    exact dvd_zero _)
  rw [Nat.mul_succ, pow_add] at hfirst
  have hdz : P ^ d ∣ L k :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero z))).mp hfirst
  have hcard : (univ : Finset (Fin b × Fin a)).card ≤ d := by
    simpa using hcapa
  have hfinal := sparse univ e z hz (inj_exp ha).injOn he (fun t => c (k,t))
    ((pow_dvd_pow P hcard).trans hdz) u.2 (mem_univ _)
  exact (mem_filter.mp hu).2 hfinal

end
end PeriodDigits

end

section
open Finset Polynomial
open scoped BigOperators Polynomial

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- Multiplying differentiation by any polynomial nonzero at x still
decreases the order of vanishing by one, up to characteristic p. -/
lemma mult_scaled (G F : (ZMod p)[X]) (x : ZMod p)
    (hg : G.eval x ≠ 0) (hF : F ≠ 0) (n : ℕ) (hn : n ≤ p)
    (hv : ∀ i < n, ((fun P => G * derivative P)^[i] F).eval x = 0) :
    n ≤ rootMultiplicity x F := by
  induction n generalizing F with
  | zero => omega
  | succ n ih =>
    have hroot : F.IsRoot x := hv 0 (by omega)
    have hr := (rootMultiplicity_pos hF).mpr hroot
    by_contra! h
    have hm : (rootMultiplicity x F : ZMod p) ∈ nonZeroDivisors (ZMod p) := by
      apply mem_nonZeroDivisors_of_ne_zero
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd hr hd
      omega
    have he := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hroot hm
    have hder : derivative F ≠ 0 := by
      intro h0
      have hr' := (one_lt_rootMultiplicity_iff_isRoot hF).2
        ⟨hroot, by simp [h0, IsRoot]⟩
      rw [h0, rootMultiplicity_zero] at he
      omega
    have hnz := mul_ne_zero (show G ≠ 0 from fun e => hg (by rw [e,eval_zero])) hder
    have hl := ih (G * derivative F) hnz (by omega) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using hv (i+1) (by omega))
    rw [rootMultiplicity_mul hnz, rootMultiplicity_eq_zero (show ¬G.IsRoot x from hg),
      he] at hl
    omega

lemma count_scaled (s : Finset (ZMod p)) (G F : (ZMod p)[X]) (hF : F ≠ 0)
    (n : ℕ) (hn : n ≤ p) (hg : ∀ x ∈ s, G.eval x ≠ 0)
    (hv : ∀ x ∈ s, ∀ i < n, ((fun P => G * derivative P)^[i] F).eval x = 0) :
    s.card * n ≤ F.natDegree := by
  calc
    s.card * n = ∑ _ ∈ s, n := by simp
    _ ≤ ∑ x ∈ s, F.roots.count x := by
      refine sum_le_sum fun x hx => ?_
      rw [count_roots]
      exact mult_scaled G F x (hg x hx) hF n hn (hv x hx)
    _ ≤ ∑ x : ZMod p, F.roots.count x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = F.roots.card := Multiset.sum_count_eq_card (fun _ _ => mem_univ _)
    _ ≤ F.natDegree := card_roots' F

end
end PeriodDigits

end

section
open Finset Polynomial
open scoped BigOperators Polynomial

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- Derivative on the remaining low-degree factor after extracting the
two powers whose exponents are multiples of d. -/
def evolve (z : ZMod p) (j k : ℕ) (Q : (ZMod p)[X]) : (ZMod p)[X] :=
  (C (j : ZMod p) * (X - C z) + C (k : ZMod p) * X) * Q +
  X * (X - C z) * derivative Q

lemma diff_X (n : ℕ) : (X : (ZMod p)[X]) * derivative (X ^ n) =
    C (n : ZMod p) * X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow_succ, Nat.cast_succ, pow_succ]
    ring

lemma diff_shift (z : ZMod p) (n : ℕ) : (X - C z) * derivative ((X - C z)^n) =
    C (n : ZMod p) * (X - C z) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_sub_C_pow, Nat.succ_sub_one, pow_succ]
    ring

lemma scale_rule (z : ZMod p) (j k : ℕ) (Q : (ZMod p)[X]) :
    X * (X - C z) * derivative (X^j * (X - C z)^k * Q) =
      X^j * (X - C z)^k * evolve z j k Q := by
  unfold evolve
  rw [derivative_mul, derivative_mul]
  linear_combination
    (X - C z) * (X - C z)^k * Q * diff_X (p := p) j +
    X * X^j * Q * diff_shift z k

lemma evolve_degree (z : ZMod p) (j k : ℕ) (Q : (ZMod p)[X]) {N : ℕ}
    (hn : Q.natDegree < N) (hN : 2 ≤ N) : (evolve z j k Q).natDegree < N+1 := by
  have hd := natDegree_derivative_le Q
  unfold evolve
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
  · apply lt_of_le_of_lt natDegree_mul_le
    have h : (C (j : ZMod p) * (X - C z) + C (k : ZMod p) * X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le
        (natDegree_mul_le.trans (by simp)) (natDegree_mul_le.trans (by simp))
    exact (Nat.add_lt_add_of_le_of_lt h hn).trans_eq (Nat.add_comm 1 N)
  · apply lt_of_le_of_lt natDegree_mul_le
    have h : (X * (X - C z)).natDegree ≤ 2 := natDegree_mul_le.trans (by simp)
    omega

def small (z : ZMod p) (j k i : ℕ) (r : ℕ) := (evolve z j k)^[r] (X^i)

lemma small_degree (z : ZMod p) (j k i r a : ℕ) (ha : 2 ≤ a) (hi : i < a) :
    (small z j k i r).natDegree < a+r := by
  induction r with
  | zero => simpa [small] using hi
  | succ r ih =>
    unfold small
    rw [Function.iterate_succ_apply']
    exact evolve_degree (N := a+r) z j k _ ih (by omega)

end
end PeriodDigits

end

section
open Finset Polynomial
open scoped BigOperators Polynomial

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def low {a b : ℕ} (d : ℕ) (z : ZMod p) (c : Slot a b → ZMod p) (r : ℕ) : (ZMod p)[X] :=
  ∑ t, C (c t) * small z (d*t.2.1.val) (d*t.1.val) t.2.2.val r

lemma low_degree {a b : ℕ} (d : ℕ) (z : ZMod p) (c : Slot a b → ZMod p)
    (ha : 2 ≤ a) (r : ℕ) :
    (low d z c r).natDegree < a+r := by
  have hu : (low d z c r).natDegree ≤ a+r-1 := by
    apply natDegree_sum_le_of_forall_le
    intro t _
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    exact Nat.le_sub_one_of_lt (small_degree _ _ _ _ _ _ ha t.2.2.isLt)
  omega

/-- More coefficients than conditions. Use a collision of two coefficient
tables to avoid any independence requirement on the conditions. -/
lemma find_aux {a b n : ℕ} (d : ℕ) (z : ZMod p) (ha : 2 ≤ a)
    (hsize : n*(a+n) < b*(b*a)) :
    ∃ c : Slot a b → ZMod p, c ≠ 0 ∧ ∀ r < n, low d z c r = 0 := by
  classical
  let M (c : Slot a b → ZMod p) (i : Fin n × Fin (a+n)) :=
    (low d z c i.1.val).coeff i.2.val
  have hcard : Fintype.card (Fin n × Fin (a+n) → ZMod p) <
      Fintype.card (Slot a b → ZMod p) := by
    simp only [Fintype.card_fun, Slot, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact pow_lt_pow_right₀ (Fact.out (p := p.Prime)).one_lt hsize
  obtain ⟨c,e,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt M hcard
  refine ⟨c-e, sub_ne_zero.mpr hne, ?_⟩
  intro r hr
  ext i
  rw [coeff_zero]
  by_cases hi : i < a+n
  · have heq := congrFun he (⟨r,hr⟩,⟨i,hi⟩)
    have hd : low d z (c-e) r = low d z c r - low d z e r := by
      unfold low
      simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hd,coeff_sub]
    exact sub_eq_zero.mpr heq
  · exact coeff_eq_zero_of_natDegree_lt ((low_degree d z (c-e) ha r).trans_le (by omega))

lemma aux_iter {a b : ℕ} (d : ℕ) (z : ZMod p) (c : Slot a b → ZMod p) (r : ℕ) :
    (fun P => X * (X - C z) * derivative P)^[r] (aux d z c) =
      ∑ t, C (c t) * (X^(d*t.2.1.val) * (X - C z)^(d*t.1.val) *
        small z (d*t.2.1.val) (d*t.1.val) t.2.2.val r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [map_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    rw [derivative_C_mul, mul_left_comm, scale_rule]
    unfold small
    rw [Function.iterate_succ_apply']

lemma eval_aux {a b : ℕ} {d : ℕ} (z : ZMod p) (c : Slot a b → ZMod p) (r : ℕ) (x : ZMod p)
    (hx : x^d = 1) (hy : (x-z)^d = 1) :
    eval x ((fun P => X * (X - C z) * derivative P)^[r] (aux d z c)) =
      eval x (low d z c r) := by
  rw [aux_iter, low, eval_finsetSum, eval_finsetSum]
  apply sum_congr rfl
  intro t _
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, pow_mul, hx, hy, one_pow, one_mul]

/-- Stepanov's method. For a subgroup of order d in the middle range
the overlap with any nonzero translate is at most 4d/u. -/
theorem overlap {u d : ℕ} (hu : 0 < u) (hlo : 4*u^3 ≤ d) (hhi : d*(2*u) ≤ p)
    (s : Finset (ZMod p)) (z : ZMod p) (hz : z ≠ 0)
    (hx : ∀ x ∈ s, x ^ d = 1) (hy : ∀ x ∈ s, (x-z) ^ d = 1) :
    s.card * u ≤ 4*d := by
  let a := 2*u^2
  let b := 2*u
  let n := u^2
  have ha : 2 ≤ a := by unfold a; nlinarith [Nat.one_le_pow 2 u hu]
  have hcapa : b*a ≤ d := by unfold a b; convert hlo using 1; ring
  have hb : 1 ≤ b := by unfold b; omega
  have ha' : a ≤ d := (Nat.le_mul_of_pos_left a hb).trans hcapa
  have hn : n ≤ p := calc
    n ≤ a := by unfold a n; omega
    _ ≤ d := ha'
    _ ≤ d*b := Nat.le_mul_of_pos_right _ hb
    _ ≤ p := hhi
  have hv : n*(a+n) < b*(b*a) := by
    unfold n a b
    nlinarith [show 0 < u^4 by positivity]
  obtain ⟨c,hc,hlo'⟩ := find_aux d z ha hv
  have hF := aux_ne hz hc ha' hcapa hhi
  have cnt : s.card * n ≤ (aux d z c).natDegree := by
    apply count_scaled s (X * (X - C z)) _ hF n hn
    · intro x hxs
      rw [eval_mul, eval_X, eval_sub, eval_X, eval_C]
      have hd : d ≠ 0 := by omega
      exact mul_ne_zero (fun h => by simpa [h,hd] using hx x hxs)
        (fun h => by simpa [h,hd] using hy x hxs)
    · intro x hxs r hr
      rw [eval_aux z c r x (hx x hxs) (hy x hxs), hlo' r hr, eval_zero]
  have hbound := cnt.trans (aux_degree z c ha')
  apply le_of_mul_le_mul_right _ hu
  unfold b n at hbound
  convert hbound using 1 <;> ring

end
end PeriodDigits

end

section
open Finset Filter
open scoped BigOperators Topology ComplexConjugate

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

-- Adapted from @vick33's reduction, with the cyclic strategy of @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3723ab534c9630434ba998f78b7ec7d5787efa2/reductions/oeis-a048963.R1.lean (via LTS Wiki)
/-- Parseval for a multiset of residues, with the repetitions parametrized by f. -/
lemma pairs {ι : Type} (H : Finset ι) (f : ι → ZMod p) :
    (∑ a : ZMod p, ‖∑ h ∈ H, ZMod.stdAddChar (a*f h)‖^2) =
    ∑ x ∈ H, ∑ y ∈ H, if f y = f x then (p : ℝ) else 0 := by
    classical
    have hc (z : ZMod p) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
      simp [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]
    have orth (x y : ZMod p) :
        ∑ a : ZMod p, ZMod.stdAddChar ((x-y)*a) = if x=y then (p : ℂ) else 0 := by
      by_cases h : x=y
      · simp [h]
      · simp only [h, if_false]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr h))
    have expand (a : ZMod p) :
        ((‖∑ h ∈ H, ZMod.stdAddChar (a*f h)‖ : ℝ) : ℂ)^2 =
          ∑ x ∈ H, ∑ y ∈ H, ZMod.stdAddChar ((f y-f x)*a) := by
      rw [← Complex.mul_conj']
      simp only [map_sum, sum_mul, mul_sum, hc, ← AddChar.map_add_eq_mul]
      congr 1
      ext x
      congr 1
      ext y
      congr 1
      ring
    apply Complex.ofReal_injective
    push_cast
    simp_rw [expand]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ H, ∑ y ∈ H, ∑ a : ZMod p, ZMod.stdAddChar ((f y-f x)*a) := by
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        simp_rw [orth]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        by_cases h : f y = f x <;> simp [h]

def ft (H : Finset (ZMod p)) (t : ZMod p) :=
  ∑ x ∈ H, ZMod.stdAddChar (t*x)

lemma parseval (H : Finset (ZMod p)) :
    (∑ a : ZMod p, ‖ft H a‖^2) = (p : ℝ)*H.card := by
  simpa [ft,mul_comm] using pairs H (fun x => x)

lemma ft_diff (H : Finset (ZMod p)) (a : ZMod p) :
    ‖∑ h ∈ H ×ˢ H, ZMod.stdAddChar (a * (h.1-h.2))‖ ^ 2 = ‖ft H a‖^4 := by
  have hc (z : ZMod p) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    simp [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]
  have e : (∑ h ∈ H ×ˢ H, ZMod.stdAddChar (a * (h.1-h.2))) = ft H a * conj (ft H a) := by
    unfold ft
    rw [sum_product, map_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hc, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
  rw [e, norm_mul, RCLike.norm_conj]
  ring

def transCount (H : Finset (ZMod p)) (z : ZMod p) : ℕ :=
  (H.filter (fun x => x-z ∈ H)).card

lemma fourth (H : Finset (ZMod p)) :
    (∑ a : ZMod p, ‖ft H a‖^4) =
      ∑ x ∈ H, ∑ y ∈ H, (p : ℝ) * transCount H (x-y) := by
  classical
  simp_rw [← ft_diff]
  rw [pairs (H ×ˢ H) (fun h => h.1 - h.2), sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_product]
  have hh (z w : ZMod p) : z - w = x - y ↔ w = z - (x - y) := by
    constructor <;> intro h <;> linear_combination -h
  dsimp only
  simp_rw [hh, Finset.sum_ite_eq', transCount, ← Finset.sum_filter]
  simp [mul_comm]

end
end PeriodDigits

end

section
open Finset Filter
open scoped BigOperators Topology ComplexConjugate

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

-- Adapted from @vick33's reduction, with the cyclic strategy of @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3723ab534c9630434ba998f78b7ec7d5787efa2/reductions/oeis-a048963.R1.lean (via LTS Wiki)
lemma ft_mul_eq (H : Finset (ZMod p))
      (mul_cl : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H) {u : ZMod p} (hu : u∈H) (hu0 : u≠0)
      (t : ZMod p) : ft H (t*u)=ft H t := by
    classical
    have inj : Function.Injective (fun y : ZMod p => u*y) := mul_right_injective₀ hu0
    have stable : H.image (fun y => u*y)=H := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        exact mul_cl u hu v hv
      · rw [card_image_of_injective _ inj]
    unfold ft
    simp_rw [mul_assoc]
    conv_rhs => rw [←stable, sum_image (fun _ _ _ _ h => inj h)]

/-- The same Fourier coefficient occurs on a whole coset. -/
lemma ft_repeated (H : Finset (ZMod p)) (hzero : (0:ZMod p) ∉ H)
    (hcl : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) {t : ZMod p} (ht : t ≠ 0) (n : ℕ) :
    H.card * ‖ft H t‖^n ≤ ∑ a : ZMod p, ‖ft H a‖^n := by
  have inj : Function.Injective (fun y : ZMod p => t*y) := mul_right_injective₀ ht
  calc
    _ = ∑ _ ∈ H, ‖ft H t‖^n := by simp
    _ = ∑ a ∈ H.image (fun y => t*y), ‖ft H a‖^n := by
      rw [sum_image (fun _ _ _ _ he => inj he)]
      exact sum_congr rfl fun x hx => by rw [ft_mul_eq H hcl hx (fun h => hzero (h ▸ hx))]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

lemma energy_bound {u : ℕ} (hu : 0 < u) (H : Finset (ZMod p))
    (hlo : 4*u^3 ≤ H.card) (hhi : H.card*(2*u) ≤ p)
    (hrt : ∀ x ∈ H, x ^ H.card = 1) :
    (∑ a : ZMod p, ‖ft H a‖^4) * u ≤ 5 * p * (H.card : ℝ)^3 := by
  have hu' : u ≤ H.card :=
    (Nat.le_self_pow (by decide : (3:ℕ)≠0) u).trans (by omega)
  have hcnt (x y : ZMod p) :
      transCount H (x-y)*u ≤ 4*H.card + if y=x then H.card*u else 0 := by
    by_cases h : y=x
    · simp [h, transCount]
    rw [if_neg h, add_zero]
    apply overlap hu hlo hhi _ _ (sub_ne_zero.mpr (Ne.symm h))
    · exact fun a ha => hrt a (mem_filter.mp ha).1
    · exact fun a ha => hrt _ (mem_filter.mp ha).2
  have hrow (x : ZMod p) (hx : x ∈ H) :
      (∑ y ∈ H, (p:ℝ) * transCount H (x-y)) * u ≤ 5 * p * (H.card:ℝ)^2 := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ y ∈ H, (p:ℝ) * (4*H.card + if y=x then (H.card:ℝ)*u else 0) := by
        refine sum_le_sum fun y _ => ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hcnt x y
      _ = (p:ℝ) * ((H.card:ℝ)*(4*H.card) + H.card*u) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [hx]
      _ ≤ _ := by
        have huc : (u:ℝ) ≤ H.card := by exact_mod_cast hu'
        nlinarith [mul_le_mul_of_nonneg_left huc (show (0 : ℝ) ≤ p * (H.card:ℝ) by positivity)]
  rw [fourth, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ H, 5 * (p:ℝ) * (H.card:ℝ)^2 := sum_le_sum hrow
    _ = _ := by simp; ring

lemma ft_card (H : Finset (ZMod p)) (t : ZMod p) : ‖ft H t‖ ≤ H.card := by
  unfold ft
  exact (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply, Circle.norm_coe])

/-- The middle range uses additive energy. The low and high ranges just
need the triangle inequality and the usual Parseval bound, respectively. -/
lemma ft_four_bound (H : Finset (ZMod p)) (hne : H.Nonempty)
    (hzero : (0:ZMod p) ∉ H) (hcl : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H)
    (hrt : ∀ x ∈ H, x ^ H.card = 1) {t : ZMod p} (ht : t ≠ 0)
    (u : ℕ) (hu : 0 < u) (hp : u^8 ≤ p) :
    ‖ft H t‖^4 * u ≤ 16 * p * (H.card : ℝ)^2 := by
  have hd : (0:ℝ) < H.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hup : 0 < (u:ℝ) := by exact_mod_cast hu
  by_cases hlo : 4*u^3 ≤ H.card
  · by_cases hhi : H.card*(2*u) ≤ p
    · have he := (mul_le_mul_of_nonneg_right (ft_repeated H hzero hcl ht 4) hup.le).trans
        (energy_bound hu H hlo hhi hrt)
      apply le_of_mul_le_mul_left _ hd
      nlinarith only [he, show 0 ≤ (p:ℝ) * (H.card:ℝ)^3 by positivity]
    · have hsq := ft_repeated H hzero hcl ht 2
      rw [parseval, mul_comm (p:ℝ)] at hsq
      have hw := le_of_mul_le_mul_left hsq hd
      have hu3 : (u:ℝ)^3 ≤ (p:ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right hu (show 3≤8 by decide)).trans hp
      have hlarge : (p:ℝ) ≤ H.card*(2*(u:ℝ)) := by exact_mod_cast (lt_of_not_ge hhi).le
      calc
        _ ≤ ((H.card:ℝ)*(2*u))^2 * u := by
          rw [show (4:ℕ)=2*2 from rfl,pow_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hw.trans hlarge) _) hup.le
        _ = 4*(u:ℝ)^3*(H.card:ℝ)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hlow : (H.card:ℝ) ≤ 4*(u:ℝ)^3 := by exact_mod_cast (lt_of_not_ge hlo).le
    have hu7 : (u:ℝ)^7 ≤ (p:ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right hu (show 7≤8 by decide)).trans hp
    calc
      _ ≤ ((H.card:ℝ)^2 * (4*(u:ℝ)^3)^2)*u := by
        rw [show (4:ℕ)=2+2 from rfl,pow_add]
        gcongr
        · exact ft_card H t
        · exact (ft_card H t).trans hlow
      _ = 16*(u:ℝ)^7*(H.card:ℝ)^2 := by ring
      _ ≤ _ := by gcongr

lemma subgroup_bound (H : Finset (ZMod p)) (hne : H.Nonempty)
    (hzero : (0:ZMod p) ∉ H) (hcl : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H)
    (hrt : ∀ x ∈ H, x ^ H.card = 1) {t : ZMod p} (ht : t ≠ 0) :
    ‖ft H t‖ ≤ 3 * (p:ℝ)^(7/32:ℝ) * Real.sqrt H.card := by
  let u := ⌊(p:ℝ)^(1/8:ℝ)⌋₊
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hm : 1 ≤ (p:ℝ)^(1/8:ℝ) := Real.one_le_rpow hp1 (by norm_num)
  have hj : (p:ℝ)^(1/8:ℝ) < u+1 := Nat.lt_floor_add_one _
  have hu : 0 < u := by
    have : 0 < (u:ℝ) := by linarith
    exact_mod_cast this
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hu8 : u^8 ≤ p := by
    have hf : (u:ℝ) ≤ (p:ℝ)^(1/8:ℝ) := Nat.floor_le (by positivity)
    have h : (u:ℝ)^8 ≤ p := calc
      _ ≤ ((p:ℝ)^(1/8:ℝ))^8 := pow_le_pow_left₀ (by positivity) hf _
      _ = _ := by rw [← Real.rpow_mul_natCast hp0.le]; norm_num
    exact_mod_cast h
  have hmain := ft_four_bound H hne hzero hcl hrt ht u hu hu8
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ)^(1/8:ℝ) by positivity)
  calc
    _ ≤ ‖ft H t‖^4 * (2*(u:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 81 * p * (H.card:ℝ)^2 := by
      linarith only [hmain, show 0 ≤ (p:ℝ) * (H.card:ℝ)^2 by positivity]
    _ = _ := by
      have h1 : ((p:ℝ)^(7/32:ℝ))^4 * (p:ℝ)^(1/8:ℝ) = p := by
        rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0]
        norm_num
      have h2 : Real.sqrt H.card ^ 4 = (H.card:ℝ)^2 := by
        rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
      rw [mul_pow,mul_pow,h2]
      linear_combination -81 * (H.card:ℝ)^2 * h1

end
end PeriodDigits

end

section
open Finset Filter
open scoped BigOperators Topology ComplexConjugate
namespace PeriodDigits

def Interval : Prop := ∀ (p : ℕ) (_ : p.Prime) [NeZero p]
    (H : Finset (ZMod p)) (M v : ℕ), 0 < M → v < M → H.Nonempty →
    (∀ t : ZMod p, t ≠ 0 →
      ‖∑ x ∈ H, ZMod.stdAddChar (t*x)‖ ≤ 3 * (p:ℝ)^(7/32:ℝ) * Real.sqrt H.card) →
    |(((H.filter (fun h => M*h.val/p=v)).card:ℕ):ℝ) - (H.card:ℝ)/(M:ℝ)| ≤
      388 * (p:ℝ)^(29/128:ℝ) * Real.sqrt H.card

end PeriodDigits

-- Adapted from @vick33's reduction, with the cyclic strategy of @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3723ab534c9630434ba998f78b7ec7d5787efa2/reductions/oeis-a048963.R1.lean (via LTS Wiki)
open Finset
namespace PeriodDigits
theorem residue_interval_size (p M v : ℕ) (hp : 0<p) (hM : 0<M) (hv : v<M) :
    |((((Finset.range p).filter (fun h => M*h/p=v)).card : ℕ) : ℝ) - (p:ℝ)/(M:ℝ)| ≤ 1 := by
  let L : ℝ := (p:ℝ)*v/M
  let U : ℝ := (p:ℝ)*(v+1)/M
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hpr : (0:ℝ)<p := by exact_mod_cast hp
  have width : U - L = (p:ℝ)/M := by dsimp [U,L]; ring
  have hlpos : 0 ≤ L := by dsimp [L]; positivity
  have hup : U ≤ p := by
    apply (div_le_iff₀ hm).2
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv : (v:ℝ)+1 ≤ M) hpr.le
  have hle : L ≤ U := by linarith [div_pos hpr hm]
  have hceil : ⌈L⌉₊ ≤ ⌈U⌉₊ := Nat.ceil_mono hle
  have hcap : ⌈U⌉₊ ≤ p := Nat.ceil_le.mpr hup
  have eql : ((Finset.range p).filter (fun h => M*h/p=v)) = Finset.Ico ⌈L⌉₊ ⌈U⌉₊ := by
    ext x
    simp only [mem_filter,mem_range,mem_Ico]
    have low : (v ≤ M*x/p) ↔ ⌈L⌉₊ ≤ x := by
      rw [Nat.le_div_iff_mul_le hp,Nat.ceil_le,div_le_iff₀ hm]
      simpa only [mul_comm] using (show (v*p ≤ M*x) ↔ (v:ℝ)*p ≤ M*x by exact_mod_cast Iff.rfl)
    have high : (M*x/p < v+1) ↔ x < ⌈U⌉₊ := by
      rw [Nat.div_lt_iff_lt_mul hp,Nat.lt_ceil,lt_div_iff₀ hm]
      exact_mod_cast (show M*x<(v+1)*p ↔ x*M<p*(v+1) by rw [mul_comm x M,mul_comm p])
    constructor
    · rintro ⟨_,hx⟩
      exact ⟨low.mp hx.ge,high.mp (by omega)⟩
    · rintro ⟨hlo,hhi⟩
      exact ⟨lt_of_lt_of_le hhi hcap,by have := low.mpr hlo; have := high.mpr hhi; omega⟩
  rw [eql,Nat.card_Ico,Nat.cast_sub hceil,←width]
  have hl1 := Nat.le_ceil L
  have hu1 := Nat.le_ceil U
  have hl2 := Nat.ceil_lt_add_one hlpos
  have hu2 := Nat.ceil_lt_add_one (hlpos.trans hle)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end PeriodDigits

namespace PeriodDigits
theorem root_gap {p : ℕ} [NeZero p] (t : ZMod p) (h : 2*t.val ≤ p) :
    4*(t.val:ℝ)/(p:ℝ) ≤ ‖(1:ℂ)-ZMod.stdAddChar t‖ := by
  have hp : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let x : ℝ := Real.pi * t.val / p
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hval : 2*(t.val:ℝ) ≤ p := by exact_mod_cast h
  have hxpi : x ≤ Real.pi / 2 := by
    dsimp [x]
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hval) Real.pi_pos.le]
  have hsin := Real.mul_le_sin hx hxpi
  have hz : ZMod.stdAddChar t = Complex.exp (Complex.I * ((2*x : ℝ):ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hz,norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*x/2=x by ring,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])))]
  calc
    4*(t.val:ℝ)/(p:ℝ) = 2 * (2/Real.pi*x) := by
      dsimp [x]
      field_simp [Real.pi_ne_zero,hp.ne']
      ring
    _ ≤ _ := by linarith
end PeriodDigits

open Filter Finset 
open scoped BigOperators Topology ComplexConjugate
namespace PeriodDigits

set_option maxHeartbeats 1500000 in
theorem interval_of_rounding
    (rounding : ∀ p M v : ℕ, 0<p → 0<M → v<M →
      |((((Finset.range p).filter (fun h => M*h/p=v)).card : ℕ):ℝ) - (p:ℝ)/(M:ℝ)| ≤ 1) : Interval := by
  let F {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (t : ZMod p) :=
    ∑ x ∈ S, ZMod.stdAddChar (t*x)

  have inversion_count {p : ℕ} [NeZero p] (H I : Finset (ZMod p)) :
      ∑ t : ZMod p, F H t * F I (-t) = (p:ℂ)*(H∩I).card := by
    classical
    have orth (x y : ZMod p) : ∑ t : ZMod p, ZMod.stdAddChar ((x-y)*t) =
        if x=y then (p:ℂ) else 0 := by
      by_cases h : x=y
      · simp [h]
      · simp only [h,if_false]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr h))
    have expd (t : ZMod p) : F H t * F I (-t) =
        ∑ x ∈ H, ∑ y ∈ I, ZMod.stdAddChar ((x-y)*t) := by
      simp only [F,sum_mul,mul_sum,← AddChar.map_add_eq_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      congr 1
      ring
    simp_rw [expd]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ H, ∑ y ∈ I, ∑ t : ZMod p, ZMod.stdAddChar ((x-y)*t) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        simp_rw [orth]
        simp [mul_comm]

  have discrepancy_from_mass {p : ℕ} [NeZero p] (H I : Finset (ZMod p)) {A B : ℝ} (hA : 0≤A)
      (bound : ∀ t : ZMod p, t≠0 → ‖F H t‖≤A)
      (mass : ∑ t ∈ (univ.erase (0:ZMod p)), ‖F I (-t)‖ ≤ B) :
      |(p:ℝ)*(H∩I).card-(H.card:ℝ)*I.card| ≤ A*B := by
    classical
    have hi := inversion_count H I
    have hzero (S : Finset (ZMod p)) : F S 0=(S.card:ℂ) := by simp [F]
    rw [← sum_erase_add _ _ (mem_univ (0:ZMod p)),neg_zero,hzero,hzero] at hi
    have ee : ∑ t ∈ univ.erase (0:ZMod p), F H t * F I (-t) =
        ((p:ℂ)*(H∩I).card-(H.card:ℂ)*I.card) := by linear_combination hi
    have en : |(p:ℝ)*(H∩I).card-(H.card:ℝ)*I.card| =
        ‖((p:ℂ)*(H∩I).card-(H.card:ℂ)*I.card)‖ := by
      norm_cast
    rw [en,←ee]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ t ∈ univ.erase (0:ZMod p), A*‖F I (-t)‖ := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (bound i (mem_erase.mp hi).1) (norm_nonneg _)
      _ = A*∑ t ∈ univ.erase (0:ZMod p), ‖F I (-t)‖ := (mul_sum ..).symm
      _ ≤ A*B := mul_le_mul_of_nonneg_left mass hA

  let segment {p : ℕ} [NeZero p] (a l : ℕ) : Finset (ZMod p) :=
    (range l).image (fun j => ((a+j:ℕ):ZMod p))

  have bucket_segment (p M v : ℕ) [NeZero p] (hm : 0<M) (hv : v<M) :
      ∃ a l, a+l≤p ∧ univ.filter (fun h : ZMod p => M*h.val/p=v) = segment a l := by
    let a := (v*p) ⌈/⌉ M
    let b := ((v+1)*p) ⌈/⌉ M
    have hp := NeZero.pos p
    have ab : a≤b := (gc_mul_ceilDiv hm).monotone_l (Nat.mul_le_mul_right _ (Nat.le_succ v))
    have bp : b≤p := (ceilDiv_le_iff_le_mul hm).mpr (Nat.mul_le_mul_right _ (by omega))
    refine ⟨a,b-a,by omega,?_⟩
    ext x
    have xp := ZMod.val_lt x
    have iff' : M*x.val/p=v ↔ a≤x.val ∧ x.val<b := by
      change _ ↔ v*p ⌈/⌉ M ≤ x.val ∧ x.val < (v+1)*p ⌈/⌉ M
      rw [ceilDiv_le_iff_le_mul hm,lt_iff_not_ge,ceilDiv_le_iff_le_mul hm,not_le,
        ← Nat.le_div_iff_mul_le hp,← Nat.div_lt_iff_lt_mul hp]
      omega
    simp only [mem_filter,mem_univ,true_and,iff',segment,mem_image,mem_range]
    constructor
    · intro ⟨hl,hu⟩
      refine ⟨x.val-a,by omega,?_⟩
      rw [Nat.add_sub_of_le hl,ZMod.natCast_zmod_val]
    · rintro ⟨j,hj,h⟩
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : a+j<p)] at hh
      omega

  have segment_geom {p : ℕ} [NeZero p] (a l : ℕ) (hl : a+l≤p) (t : ZMod p) :
      ‖F (segment a l) t‖*‖1-ZMod.stdAddChar t‖ ≤ 2 := by
    classical
    have inj : Set.InjOn (fun j : ℕ => ((a+j:ℕ):ZMod p)) (range l : Set ℕ) := by
      intro x hx y hy he
      have h₁ := Finset.mem_range.mp hx
      have h₂ := Finset.mem_range.mp hy
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega : a+x<p),ZMod.val_natCast_of_lt (by omega : a+y<p)] at hh
      omega
    have expand : F (segment a l) t = ZMod.stdAddChar (t*(a:ZMod p)) *
        ∑ j ∈ range l, (ZMod.stdAddChar t)^j := by
      dsimp only [F,segment]
      rw [sum_image inj,mul_sum]
      apply sum_congr rfl
      intro j hj
      push_cast
      rw [mul_add,AddChar.map_add_eq_mul]
      congr 1
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]
    have hn (z : ZMod p) : ‖ZMod.stdAddChar z‖=1 := Circle.norm_coe _
    rw [expand,norm_mul,hn,one_mul,← norm_mul,geom_sum_mul_neg]
    calc
      _ ≤ ‖(1:ℂ)‖+‖ZMod.stdAddChar t^l‖ := norm_sub_le .. 
      _ = _ := by simp [norm_pow,hn];norm_num

  have F_neg_norm {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (t : ZMod p) :
      ‖F S (-t)‖=‖F S t‖ := by
    have eq : F S (-t)=conj (F S t) := by
      simp only [F,map_sum,neg_mul]
      apply sum_congr rfl
      intro h hh
      simp [ZMod.stdAddChar_apply,←Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv]
    rw [eq,Complex.norm_conj]

  have harmonic_freq {p : ℕ} [NeZero p] :
      ∑ t ∈ univ.erase (0:ZMod p), (t.val:ℝ)⁻¹ ≤ 1+Real.log p := by
    classical
    let Q := univ.erase (0:ZMod p)
    have incl : Q.image ZMod.val ⊆ Icc 1 p := by
      intro j hj
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
      have hzero := (ZMod.val_eq_zero t).not.mpr (mem_erase.mp ht).1
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hzero,(ZMod.val_lt t).le⟩
    calc
      _ = ∑ j ∈ Q.image ZMod.val, (j:ℝ)⁻¹ := (sum_image (ZMod.val_injective p).injOn).symm
      _ ≤ ∑ j ∈ Icc 1 p, (j:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
      _ = (harmonic p : ℝ) := by rw [harmonic_eq_sum_Icc];push_cast;rfl
      _ ≤ _ := harmonic_le_one_add_log p

  have segment_mass {p : ℕ} [NeZero p] (a l : ℕ) (hl : a+l≤p)
      (gap : ∀ t : ZMod p, 2*t.val≤p → 4*(t.val:ℝ)/(p:ℝ) ≤ ‖(1:ℂ)-ZMod.stdAddChar t‖) :
      ∑ t ∈ univ.erase (0:ZMod p), ‖F (segment a l) (-t)‖ ≤ (p:ℝ)*(1+Real.log p) := by
    classical
    let I : Finset (ZMod p) := segment a l
    let Q := univ.erase (0:ZMod p)
    have hp0 : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
    have sm (t : ZMod p) (ht : t≠0) (half : 2*t.val ≤ p) :
        ‖F I t‖ ≤ (p:ℝ)/2*(t.val:ℝ)⁻¹ := by
      have tv : (0:ℝ)<t.val := by exact_mod_cast (Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr ht))
      rw [← div_eq_mul_inv, le_div_iff₀ tv]
      have h := (mul_le_mul_of_nonneg_left (gap t half) (norm_nonneg (F I t))).trans (segment_geom a l hl t)
      have h' : ‖F I t‖*(4*(t.val:ℝ)) ≤ 2*p := by
        rwa [← mul_div_assoc,div_le_iff₀ hp0] at h
      linarith
    have each (t : ZMod p) (ht : t≠0) :
        ‖F I (-t)‖ ≤ (p:ℝ)/2*((t.val:ℝ)⁻¹+((-t).val:ℝ)⁻¹) := by
      by_cases h : 2*t.val≤p
      · rw [F_neg_norm]
        refine (sm t ht h).trans ?_
        rw [mul_add];exact le_add_of_nonneg_right (by positivity)
      · have : NeZero t := ⟨ht⟩
        have hh : 2*(-t).val≤p := by rw [ZMod.val_neg_of_ne_zero]; have := ZMod.val_lt t;omega
        refine (sm (-t) (neg_ne_zero.mpr ht) hh).trans ?_
        rw [mul_add];exact le_add_of_nonneg_left (by positivity)
    have hneg : ∑ t ∈ Q, ((-t).val:ℝ)⁻¹ = ∑ t ∈ Q, (t.val:ℝ)⁻¹ := by
      apply Finset.sum_nbij' (fun t => -t) (fun t => -t)
      · intro t ht; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ht).1,mem_univ _⟩
      · intro t ht; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ht).1,mem_univ _⟩
      · simp
      · simp
      · simp
    calc
      _ ≤ ∑ t ∈ Q, (p:ℝ)/2*((t.val:ℝ)⁻¹+((-t).val:ℝ)⁻¹) :=
        sum_le_sum (fun t ht => each t (mem_erase.mp ht).1)
      _ = (p:ℝ)*(∑ t ∈ Q, (t.val:ℝ)⁻¹) := by rw [←mul_sum,sum_add_distrib,hneg];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left harmonic_freq hp0.le

  have bucket_card (p M v : ℕ) [NeZero p] :
      (univ.filter (fun h : ZMod p => M*h.val/p=v)).card =
      ((range p).filter (fun h => M*h/p=v)).card := by
    classical
    apply card_bij (fun x _ => x.val)
    · intro x hx
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x),(mem_filter.mp hx).2⟩
    · intro x _ y _ he
      exact ZMod.val_injective _ he
    · intro x hx
      have h := mem_range.mp (mem_filter.mp hx).1
      refine ⟨(x:ZMod p),?_,ZMod.val_natCast_of_lt h⟩
      simpa [ZMod.val_natCast_of_lt h] using (mem_filter.mp hx).2

  have finite_estimate (p : ℕ) [NeZero p] (H : Finset (ZMod p)) (M v : ℕ)
      (hm : 0<M) (hv : v<M)
      (gap : ∀ t : ZMod p, 2*t.val≤p → 4*(t.val:ℝ)/(p:ℝ) ≤ ‖(1:ℂ)-ZMod.stdAddChar t‖)
      (rounding : |((((range p).filter (fun h => M*h/p=v)).card : ℕ):ℝ) - (p:ℝ)/(M:ℝ)| ≤ 1)
      (A : ℝ) (hA : 0 ≤ A) (hb : ∀ t : ZMod p, t≠0 → ‖F H t‖ ≤ A) :
      |(((H.filter (fun h => M*h.val/p=v)).card:ℕ):ℝ) - (H.card:ℝ)/(M:ℝ)| ≤ A*(1+Real.log p)+1 := by
    classical
    let I := univ.filter (fun h : ZMod p => M*h.val/p=v)
    obtain ⟨a,l,hp,hi⟩ := bucket_segment p M v hm hv
    have hp0 : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
    have hm0 : (0:ℝ)<M := by exact_mod_cast hm
    have hI : I=segment a l := hi
    have E := discrepancy_from_mass H I hA hb
      (by simpa only [hI] using segment_mass a l hp gap)
    have he : |((H∩I).card:ℝ) - (H.card:ℝ)*I.card/p| ≤ A*(1+Real.log p) := by
      have eq : ((H∩I).card:ℝ) - (H.card:ℝ)*I.card/p =
          ((p:ℝ)*(H∩I).card-(H.card:ℝ)*I.card)/p := by field_simp
      rw [eq,abs_div,abs_of_pos hp0,div_le_iff₀ hp0]
      linarith only [E,show A*((p:ℝ)*(1+Real.log p))=A*(1+Real.log p)*p by ring]
    have hround : |(I.card:ℝ)-(p:ℝ)/(M:ℝ)|≤1 := by simpa [I,bucket_card] using rounding
    have hf : (H.card:ℝ)≤p := by exact_mod_cast (Finset.card_le_univ H).trans_eq (ZMod.card p)
    have hfrac : (H.card:ℝ)/p ≤ 1 := (div_le_one hp0).mpr hf
    have hround' : |(H.card:ℝ)*I.card/p-(H.card:ℝ)/M| ≤ 1 := by
      have eq : (H.card:ℝ)*I.card/p-(H.card:ℝ)/M = (H.card:ℝ)/p*((I.card:ℝ)-(p:ℝ)/M) := by
        field_simp
      rw [eq,abs_mul,abs_of_nonneg (by positivity : 0≤(H.card:ℝ)/p)]
      calc
        _ ≤ ((H.card:ℝ)/p)*1 := mul_le_mul_of_nonneg_left hround (by positivity)
        _ ≤ 1 := by simpa using hfrac
    have hi' : H.filter (fun h => M*h.val/p=v) = H∩I := by ext x; simp [I]
    rw [hi']
    have ht := abs_sub_le ((H∩I).card:ℝ) ((H.card:ℝ)*I.card/p) ((H.card:ℝ)/M)
    exact ht.trans (add_le_add he hround')

  intro p hp inst H M v hM hv hn hb
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hm : (1:ℝ) ≤ H.card := by exact_mod_cast card_pos.mpr hn
  have hroot : 1 ≤ Real.sqrt H.card := by
    simpa using Real.sqrt_le_sqrt hm
  have he := finite_estimate p H M v hM hv (fun t ht => root_gap t ht)
    (rounding p M v hp.pos hM hv) _ (by positivity) hb
  apply he.trans
  have hε := Real.log_natCast_le_rpow_div p (show (0:ℝ)<1/128 by norm_num)
  have hsmall : 1 ≤ (p:ℝ)^(1/128:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hbig : 1 ≤ (p:ℝ)^(29/128:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have heq : (p:ℝ)^(7/32:ℝ)*(p:ℝ)^(1/128:ℝ)=(p:ℝ)^(29/128:ℝ) := by
    rw [←Real.rpow_add hp0];norm_num
  have hlog : 1+Real.log p ≤ 129*(p:ℝ)^(1/128:ℝ) := by linarith
  calc
    _ ≤ 3*(p:ℝ)^(7/32:ℝ) * Real.sqrt H.card * (129*(p:ℝ)^(1/128:ℝ)) + 1 := by
      gcongr
    _ = 387 * (p:ℝ)^(29/128:ℝ) * Real.sqrt H.card + 1 := by rw [← heq]; ring
    _ ≤ _ := by linarith [one_le_mul_of_one_le_of_one_le hbig hroot]

theorem interval_bound : Interval := interval_of_rounding residue_interval_size

end PeriodDigits

end

section
open Finset Filter
open scoped BigOperators Topology

namespace PeriodDigits
open OMA.S_oeis_a048963
noncomputable section

/-- A decimal period k can occur for at most 4k nonexceptional primes. -/
lemma few_divisors (k : ℕ) (hk : 0 < k) :
    (10^k - 1 : ℕ).primeFactors.card ≤ 4*k := by
  let n := 10^k - 1
  have hpow : 1 < (10:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  have hn : 0 < n := by unfold n; omega
  have h2 : 2^n.primeFactors.card ≤ 2^(4*k) := calc
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.pow_card_le_prod n.primeFactors id 2 fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ 10^k := Nat.sub_le _ _
    _ ≤ 2^(4*k) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) k
  exact le_of_not_gt fun h => (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) h).not_ge h2

lemma period_dvd {p : ℕ} (hp : p.Prime) (h : ¬(p=2 ∨ p=5)) :
    let : Fact p.Prime := ⟨hp⟩
    0 < orderOf (10:ZMod p) ∧ p ∣ 10 ^ orderOf (10:ZMod p) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : (10:ZMod p)≠0 := by
    intro hz
    have hh : p∣2*5 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa using hz)
    rcases hp.dvd_mul.mp hh with h'|h'
    · exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'))
    · exact h (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h'))
  have hpos := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr ha).isOfFinOrder
  refine ⟨hpos, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    pow_orderOf_eq_one, sub_self]

def possible (k : ℕ) := insert 2 (insert 5 (10^(k+1)-1 : ℕ).primeFactors)

lemma row_possible (i : ℕ) :
    let m := (primeReciprocalPeriodDigits i).length
    0 < m ∧ Nat.nth Nat.Prime i ∈ possible (m-1) := by
  let p := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime i
  unfold primeReciprocalPeriodDigits
  by_cases h : p=2 ∨ p=5
  · rcases h with h|h <;> simp [possible, show Nat.nth Nat.Prime i = _ from h]
  · have hd := period_dvd hp h
    change 0 < (if p=2 ∨ p=5 then [0] else _).length ∧
      p ∈ possible ((if p=2 ∨ p=5 then [0] else _).length-1)
    rw [if_neg h]
    simp only [List.length_ofFn]
    refine ⟨hd.1,?_⟩
    rw [possible, Nat.sub_add_cancel hd.1]
    have hh := one_lt_pow₀ (by decide : (1:ℕ)<10) hd.1.ne'
    exact mem_insert_of_mem (mem_insert_of_mem (Nat.mem_primeFactors.mpr
      ⟨hp,hd.2,by omega⟩))

lemma short_count (m T : ℕ) :
    ((range m).filter fun i => (primeReciprocalPeriodDigits i).length ≤ T).card ≤ T*(4*T+2) := by
  let S := (range m).filter fun i => (primeReciprocalPeriodDigits i).length ≤ T
  have inc : S.image (Nat.nth Nat.Prime) ⊆ (range T).biUnion possible := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hd := (mem_filter.mp hi).2
    have hrow := row_possible i
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.sub_one_lt_of_le hrow.1 hd),hrow.2⟩
  change S.card ≤ _
  rw [← card_image_of_injective S (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ range T, (4*T+2) := by
      refine sum_le_sum fun i hi => ?_
      have hh := few_divisors (i+1) (by omega)
      have h1 := card_insert_le (2:ℕ) (insert 5 (10^(i+1)-1 : ℕ).primeFactors)
      have h2 := card_insert_le (5:ℕ) (10^(i+1)-1 : ℕ).primeFactors
      have h3 := mem_range.mp hi
      unfold possible
      omega
    _ = _ := by simp

end
end PeriodDigits

end

section
open Finset Filter
open scoped BigOperators Topology

namespace PeriodDigits
open OMA.S_oeis_a048963
noncomputable section

lemma lower_mass (m : ℕ) (hm : 64 ≤ m) :
    (m:ℝ)^(3/2:ℝ) ≤ 16 * (concatPrefix m).length := by
  let L (n : ℕ) := (concatPrefix n).length
  let d (i : ℕ) := (primeReciprocalPeriodDigits i).length
  have hlen (n : ℕ) : (L n:ℝ) = ∑ i ∈ range n, (d i:ℝ) := by
    induction n with
    | zero => simp [L,concatPrefix]
    | succ n ih =>
      have he : L (n+1) = L n + d n := by simp [L,d,concatPrefix,List.range_succ]
      rw [he, Nat.cast_add,ih,sum_range_succ]
  let T := ⌊Real.sqrt m / 4⌋₊
  let G := (range m).filter (fun i => ¬ d i ≤ T)
  have hm8 : 8 ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact_mod_cast hm
  have hup : (T:ℝ) ≤ Real.sqrt m/4 := Nat.floor_le (by positivity)
  have hlo : Real.sqrt m/4 < (T:ℝ)+1 := Nat.lt_floor_add_one _
  have ht : Real.sqrt m/8 ≤ (T:ℝ) := by linarith
  have hT : (T:ℝ)*(4*T+2) ≤ m/2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity),
      pow_le_pow_left₀ (by positivity) hup 2, sq_nonneg (Real.sqrt m-4)]
  have hg : (m:ℝ)/2 ≤ G.card := by
    have hcnt : m ≤ T*(4*T+2) + G.card := by
      have he := card_filter_add_card_filter_not (s := range m) (fun i => d i ≤ T)
      rw [card_range] at he
      exact he.ge.trans (Nat.add_le_add_right (short_count m T) G.card)
    have hc : (m:ℝ) ≤ (T:ℝ)*(4*T+2) + G.card := by exact_mod_cast hcnt
    linarith
  have htot : (m:ℝ)/2 * (Real.sqrt m/8) ≤ L m := calc
    _ ≤ (G.card:ℝ)*T := mul_le_mul hg ht (by positivity) (by positivity)
    _ = ∑ _ ∈ G, (T:ℝ) := by simp
    _ ≤ ∑ i ∈ G, (d i:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      exact_mod_cast (lt_of_not_ge (mem_filter.mp hi).2).le
    _ ≤ ∑ i ∈ range m, (d i:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := (hlen m).symm
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hm0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  change _ ≤ 16 * (L m:ℝ)
  linarith

def Mass : Prop := ∀ᶠ m : ℕ in atTop,
    (Nat.nth Nat.Prime m : ℝ)^(190/128:ℝ) ≤ (concatPrefix m).length

-- Adapted from @vick33's reduction, with the cyclic strategy of @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3723ab534c9630434ba998f78b7ec7d5787efa2/reductions/oeis-a048963.R1.lean (via LTS Wiki)
/-- The elementary Chebyshev bound suffices to pass from the row index
to the last prime. The extra power 1/1600 absorbs the fixed constant. -/
lemma mass : Mass := by
  let pp := Nat.nth Nat.Prime

  have pi_at_prime (n : ℕ) : (pp n).primeCounting=n+1 := by
    have hp := Nat.prime_nth_prime n
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ,if_pos hp]
    simp [pp,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

  have index_lower (n : ℕ) (hn : 2≤n) :
      Real.log 2/400*(pp n:ℝ)^(99/100:ℝ) ≤ n := by
    let p:=pp n
    have hp := (Nat.prime_nth_prime n).one_lt
    have hp' : (1:ℝ)<p := by exact_mod_cast hp
    have h2p : (2:ℝ)≤p := by exact_mod_cast hp
    have h0 := Real.log_pos hp'
    have hl := Chebyshev.pi_ge p
    have hg := (div_le_iff₀ h0).mp hl
    have hlog : Real.log ((p:ℝ)+1) ≤ Real.log 2+Real.log p := by
      rw [←Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [show p.primeCounting=n+1 by exact pi_at_prime n] at hg
    push_cast at hg
    have he : Real.log 2*(p:ℝ)/2 ≤ ((n:ℝ)+2)*Real.log p := by
      nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (sub_nonneg.mpr h2p)]
    have he' : Real.log 2*(p:ℝ)/2 ≤ (2*n)*Real.log p := by
      exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+2≤2*n by omega)) h0.le)
    have hlog' := Real.log_natCast_le_rpow_div p (show (0:ℝ)<1/100 by norm_num)
    have hrat := mul_le_mul_of_nonneg_left hlog' (by positivity : 0≤2*(n:ℝ))
    have ep : (p:ℝ)^(99/100:ℝ)*(p:ℝ)^(1/100:ℝ)=p := by
      rw [←Real.rpow_add (by positivity)];norm_num
    have hs : (0:ℝ)<(p:ℝ)^(1/100:ℝ) := by positivity
    apply le_of_mul_le_mul_right (a:=(p:ℝ)^(1/100:ℝ)) _ hs
    change Real.log 2/400*((p:ℝ)^(99/100:ℝ)) * _ ≤ _
    nlinarith [he'.trans hrat]

  let C := Real.log 2 / 400
  have hc : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun m => (pp m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hb : Tendsto (fun m => (pp m:ℝ)^(1/1600:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1600)).comp ht
  filter_upwards [eventually_ge_atTop 64,
    hb.eventually (eventually_ge_atTop (16 / C^(3/2:ℝ)))] with m hm hbig
  have hp : 0 < (pp m:ℝ) := by exact_mod_cast (Nat.prime_nth_prime m).pos
  have hh : 16 ≤ (pp m:ℝ)^(1/1600:ℝ)*C^(3/2:ℝ) := (div_le_iff₀ (by positivity)).mp hbig
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<16 by norm_num)
  calc
    _ ≤ (pp m:ℝ)^(1/1600:ℝ)*C^(3/2:ℝ)*(pp m:ℝ)^(190/128:ℝ) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (C*(pp m:ℝ)^(99/100:ℝ))^(3/2:ℝ) := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hp.le,
        mul_comm _ (C ^ _), mul_assoc, ← Real.rpow_add hp]
      norm_num
    _ ≤ (m:ℝ)^(3/2:ℝ) :=
      Real.rpow_le_rpow (by positivity) (index_lower m (by omega)) (by norm_num)
    _ ≤ _ := lower_mass m hm

end
end PeriodDigits

end

section
open Finset Filter
open scoped BigOperators Topology ComplexConjugate

namespace PeriodDigits

noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- Choose a common cutoff for every row up to the same terminal prime P.
Below it use a fixed error, above it use an error proportional to length. -/
lemma cut {P y d : ℝ} (hP : 1 ≤ P) (hy : 0 ≤ y) (hle : y ≤ P) (hd : 0 ≤ d) :
    388 * y^(29/128:ℝ) * Real.sqrt d ≤
    388 * P^(61/128:ℝ) + 388 * P^(-(1/128):ℝ) * d := by
  have hp : 0 < P := by linarith
  have hyP := Real.rpow_le_rpow hy hle (by norm_num : (0:ℝ)≤29/128)
  rcases le_total (Real.sqrt d) (P^(1/4:ℝ)) with h | h
  · calc
      _ ≤ 388 * P^(29/128:ℝ) * P^(1/4:ℝ) := by gcongr
      _ = 388 * P^(61/128:ℝ) := by rw [mul_assoc, ← Real.rpow_add hp]; norm_num
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h' : y^(29/128:ℝ) ≤ P^(-(1/128):ℝ) * Real.sqrt d := calc
      _ ≤ P^(29/128:ℝ) := hyP
      _ ≤ P^((-(1/128):ℝ)+1/4) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _ = P^(-(1/128):ℝ) * P^(1/4:ℝ) := Real.rpow_add hp _ _
      _ ≤ _ := by gcongr
    calc
      _ ≤ 388 * (P^(-(1/128):ℝ) * Real.sqrt d) * Real.sqrt d := by gcongr
      _ = 388 * P^(-(1/128):ℝ)*d := by
        rw [mul_assoc, mul_assoc, ← sq, Real.sq_sqrt hd, mul_assoc]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

lemma total_error {p m l r N a : ℝ} (hp : 1 ≤ p) (hm : m ≤ p) (hl : l ≤ N)
    (hr : r ≤ p) (ha : 0 ≤ a) (hden : p^(190/128:ℝ) ≤ N) :
    m * (388 * p^(61/128:ℝ) + a) + 388 * p^(-(1/128):ℝ)*l + r ≤
      ((777+a) * p^(-(1/128):ℝ)) * N := by
  have hp0 : 0 < p := by linarith
  have hP : 1 ≤ p^(61/128:ℝ) := Real.one_le_rpow hp (by norm_num)
  have hpp : p * p^(61/128:ℝ) = p^(-(1/128):ℝ) * p^(190/128:ℝ) := by
    rw [← Real.rpow_add hp0, show (-(1/128):ℝ)+190/128=1+61/128 by norm_num,
      Real.rpow_add hp0,Real.rpow_one]
  calc
    _ ≤ p*(388*p^(61/128:ℝ)+a) + 388*p^(-(1/128):ℝ)*N + p := by gcongr
    _ ≤ (389+a)*(p*p^(61/128:ℝ)) + 388*p^(-(1/128):ℝ)*N := by
      nlinarith only [mul_le_mul_of_nonneg_left hP hp0.le,
        mul_le_mul_of_nonneg_left hP (mul_nonneg ha hp0.le)]
    _ ≤ (389+a)*(p^(-(1/128):ℝ)*N) + 388*p^(-(1/128):ℝ)*N := by
      rw [hpp]
      gcongr
    _ = _ := by ring
end
end PeriodDigits

end

section
open Finset Filter
open scoped BigOperators Topology

namespace PeriodDigits
open OMA.S_oeis_a048963
noncomputable section

-- Adapted from @vick33's reduction, with the cyclic strategy of @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3723ab534c9630434ba998f78b7ec7d5787efa2/reductions/oeis-a048963.R1.lean (via LTS Wiki)
/- Pass to the digit sequence, including starting positions crossing the
boundary of a row, and prefixes that stop in the middle of a row. -/
set_option maxHeartbeats 2000000 in
theorem normal (lengthInput : Mass) (intervalInput : Interval) : type_of% @OMA.S_oeis_a048963.main := by
  let pp (n : ℕ) := Nat.nth Nat.Prime n
  let row (n : ℕ) := primeReciprocalPeriodDigits n
  let L (n : ℕ) := (concatPrefix n).length

  have row_length_bounds (n : ℕ) : 0 < (row n).length ∧ (row n).length ≤ pp n := by
    let p := pp n
    have hp : p.Prime := Nat.prime_nth_prime n
    have : Fact p.Prime := ⟨hp⟩
    change 0 < (if p=2 ∨ p=5 then [0] else _).length ∧ (if p=2 ∨ p=5 then [0] else _).length ≤ p
    split_ifs with h
    · simp only [List.length_cons,List.length_nil,zero_add]
      exact ⟨by decide,hp.one_lt.le⟩
    · have hh : (10 : ZMod p) ≠ 0 := by
        intro hz
        have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa using hz)
        rw [show (10:ℕ)=2*5 by decide] at hd
        rcases hp.dvd_mul.mp hd with ha|ha
        · exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ha))
        · exact h (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp ha))
      simp only [List.length_ofFn]
      exact ⟨orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr hh).isOfFinOrder,
        (Nat.le_of_dvd (by have := hp.one_lt;omega) (ZMod.orderOf_dvd_card_sub_one hh)).trans (Nat.sub_le ..)⟩

  have prefix_succ (n : ℕ) : concatPrefix (n+1)=concatPrefix n ++ row n := by
    simp [concatPrefix, List.range_succ, row]
  have L_succ (n : ℕ) : L (n+1)=L n+(row n).length := by
    simp [L,prefix_succ]
  have L_strict : StrictMono L :=
    strictMono_nat_of_lt_succ fun n => by rw [L_succ];exact Nat.lt_add_of_pos_right (row_length_bounds n).1

  have prefix_getD_mono {n m i : ℕ} (hm : n ≤ m) (hi : i < L n) :
      (concatPrefix m).getD i 0 = (concatPrefix n).getD i 0 := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [prefix_succ,List.getD_append _ _ _ _ (hi.trans_le (L_strict.monotone hm)),ih]

  have digit_in_row {n i : ℕ} (hi : i<(row n).length) :
      digitAt (L n+i)=(row n).getD i 0 := by
    have hL : n≤L n := L_strict.id_le n
    have hk : L n+i<L (n+1) := by rw [L_succ];omega
    unfold digitAt
    rw [prefix_getD_mono (n:=n+1) (by omega) hk, prefix_succ,
      List.getD_append_right _ _ _ _ (show (concatPrefix n).length≤L n+i by exact Nat.le_add_right ..)]
    simp [L]

  let hit (w : List ℕ) (f : ℕ → ℕ) (i : ℕ) : ℝ :=
    if (List.range w.length).map (fun j => f (i+j))=w then 1 else 0
  let cyc (n : ℕ) (j : ℕ) : ℕ := (row n).getD (j%(row n).length) 0
  let count (w : List ℕ) (N : ℕ) : ℝ := ∑ i ∈ range N, hit w digitAt i
  let cyclicCount (w : List ℕ) (n : ℕ) : ℝ :=
    ∑ i ∈ range (row n).length, hit w (cyc n) i

  have hit_mem (w : List ℕ) (f : ℕ → ℕ) (i : ℕ) : hit w f i=0 ∨ hit w f i=1 := by
    unfold hit
    split <;> simp
  have hit_internal (w : List ℕ) {n i : ℕ} (hi : i+w.length≤(row n).length) :
      hit w digitAt (L n+i)=hit w (cyc n) i := by
    unfold hit
    have eq : (List.range w.length).map (fun j => digitAt (L n+i+j)) =
        (List.range w.length).map (fun j => cyc n (i+j)) := by
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      have hr : i+j<(row n).length := by omega
      rw [Nat.add_assoc,digit_in_row hr]
      simp [cyc,Nat.mod_eq_of_lt hr]
    rw [eq]

  have boundary_error (w : List ℕ) (n : ℕ) :
      |count w (L (n+1))-count w (L n)-cyclicCount w n|≤w.length := by
    let l := (row n).length
    let f := fun i => hit w digitAt (L n+i)-hit w (cyc n) i
    have he : count w (L (n+1))-count w (L n)-cyclicCount w n = ∑ i ∈ range l, f i := by
      simp [count,cyclicCount,L_succ,Finset.sum_range_add,f,Finset.sum_sub_distrib,l]
    have first : ∑ i ∈ range (l-w.length), f i=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      exact sub_eq_zero.mpr (hit_internal w (by change i+w.length≤l;omega))
    have rest : l=l-w.length+(l-(l-w.length)) := by omega
    rw [he,rest,Finset.sum_range_add,first,zero_add]
    calc
      _ ≤ ∑ j ∈ range (l-(l-w.length)), |f (l-w.length+j)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ range (l-(l-w.length)), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        dsimp [f]
        rcases hit_mem w digitAt _ with h|h <;> rcases hit_mem w (cyc n) _ with h'|h' <;> rw [h,h'] <;> norm_num
      _ ≤ (w.length : ℝ) := by simp;exact_mod_cast (show l ≤ w.length+(l-w.length) by omega)

  have exists_row (N : ℕ) : ∃ m, N < L (m+1) := ⟨N, (Nat.lt_succ_self N).trans_le (L_strict.id_le _)⟩
  let rowIndex (N : ℕ) := Nat.find (exists_row N)
  have rowIndex_bounds (N : ℕ) : L (rowIndex N)≤N ∧ N < L (rowIndex N+1) := by
    refine ⟨?_,Nat.find_spec (exists_row N)⟩
    rcases hm : rowIndex N with _|m
    · simp [L,concatPrefix]
    · by_contra! h
      have := Nat.find_min' (exists_row N) h
      change rowIndex N ≤ m at this
      omega
  have rowIndex_tendsto : Tendsto rowIndex atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (L m)] with N hN
    have hh := (rowIndex_bounds N).2
    by_contra! h
    have h' := L_strict.monotone (show rowIndex N+1 ≤ m by omega)
    omega

  have local_to_complete (w : List ℕ) (a A B : ℝ) (m : ℕ)
      (h : ∀ i < m, |cyclicCount w i - ((row i).length:ℝ)*a| ≤ A + B*(row i).length) :
      |count w (L m)-(L m:ℝ)*a| ≤ (m:ℝ)*(A+w.length) + B * L m := by
    induction m with
    | zero => simp [L,concatPrefix,count]
    | succ m ih =>
      have he : count w (L (m+1))-(L (m+1):ℝ)*a =
          (count w (L m)-(L m:ℝ)*a) +
          ((count w (L (m+1))-count w (L m)-cyclicCount w m) +
          (cyclicCount w m-((row m).length:ℝ)*a)) := by
        rw [L_succ]
        push_cast
        ring
      rw [he]
      calc
        _ ≤ |count w (L m)-(L m:ℝ)*a|+
          (|count w (L (m+1))-count w (L m)-cyclicCount w m|+
          |cyclicCount w m-((row m).length:ℝ)*a|) :=
            (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
        _ ≤ ((m+1:ℕ):ℝ)*(A+w.length) + B * L (m+1) := by
          have h1 := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))
          conv_rhs => rw [L_succ]
          push_cast
          linarith only [h1, boundary_error w m, h m (Nat.lt_succ_self _)]

  have partial_error (w : List ℕ) {a : ℝ} (ha : 0≤a) (ha' : a≤1)
      (B t : ℕ) : |count w (B+t)-count w B-(t:ℝ)*a| ≤ t := by
    have he : count w (B+t)-count w B-(t:ℝ)*a =
        ∑ i ∈ range t, (hit w digitAt (B+i)-a) := by
      simp [count,sum_range_add,sum_sub_distrib]
    rw [he]
    calc
      _ ≤ ∑ j ∈ range t, |hit w digitAt (B+j)-a| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ range t, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        rcases hit_mem w digitAt (B+i) with he|he <;> rw [he,abs_le] <;> constructor <;> linarith
      _ = _ := by simp

  let lengthLowerBound : Prop := ∀ᶠ m : ℕ in atTop, (pp m : ℝ)^(190/128:ℝ) ≤ L m
  let cyclicEstimate : Prop := ∀ (w : List ℕ), w≠[] → (∀ d ∈ w, d<10) → ∀ i,
      |cyclicCount w i - ((row i).length:ℝ)*(1/(10:ℝ)^w.length)| ≤
        388*(pp i:ℝ)^(29/128:ℝ)*Real.sqrt (row i).length

  have all_prefixes (h₁ : lengthLowerBound) (h₂ : cyclicEstimate) (w : List ℕ) (hw : w≠[]) (digits : ∀ d ∈ w, d<10) :
      Tendsto (fun N => count w N/(N:ℝ)) atTop (𝓝 (1/(10:ℝ)^w.length)) := by
    let a := 1/(10:ℝ)^w.length
    have ha : 0≤a := by dsimp [a]; positivity
    have ha' : a≤1 := by dsimp [a]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    let C := 777+(w.length:ℝ)
    have hprime : Tendsto (fun m => (pp m:ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    have hvan : Tendsto (fun N => C*(pp (rowIndex N):ℝ)^(-(1/128):ℝ)) atTop (𝓝 0) := by
      have hz := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/128)).comp (hprime.comp rowIndex_tendsto)
      simpa [Function.comp_def] using hz.const_mul C
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [rowIndex_tendsto.eventually h₁, hvan (Iio_mem_nhds hε), eventually_gt_atTop 0]
      with N hmass hsmall hN
    let m := rowIndex N
    let p : ℝ := pp m
    have hp : 1≤p := by dsimp [p]; exact_mod_cast (Nat.prime_nth_prime m).one_lt.le
    have hp0 : 0<p := by linarith
    have hm : (m:ℝ)≤p := by dsimp [p]; exact_mod_cast (Nat.add_two_le_nth_prime m |>.trans' (Nat.le_add_right ..))
    have hr := rowIndex_bounds N
    change L m≤N ∧ N<L (m+1) at hr
    have ht : N-L m ≤ (row m).length := by rw [L_succ] at hr;omega
    have ht' : ((N-L m:ℕ):ℝ)≤p := by dsimp [p]; exact_mod_cast ht.trans (row_length_bounds m).2
    have hloc (i : ℕ) (hi : i < m) :
        |cyclicCount w i - ((row i).length:ℝ)*a| ≤
          388 * p^(61/128:ℝ) + 388 * p^(-(1/128):ℝ) * (row i).length := by
      refine (h₂ w hw digits i).trans (cut hp (by positivity) ?_ (by positivity))
      dsimp [p,pp]
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi.le
    have he := local_to_complete w a _ _ m hloc
    have hf := partial_error w ha ha' (L m) (N-L m)
    rw [Nat.add_sub_of_le hr.1] at hf
    have eq : count w N-(N:ℝ)*a = (count w (L m)-(L m:ℝ)*a) +
        (count w N-count w (L m)-((N-L m:ℕ):ℝ)*a) := by
      rw [Nat.cast_sub hr.1]
      ring
    have hN0 : (0:ℝ)<N := by exact_mod_cast hN
    have hden : p^(190/128:ℝ) ≤ (N:ℝ) := hmass.trans (by exact_mod_cast hr.1)
    have bound : |count w N-(N:ℝ)*a| ≤ (C*p^(-(1/128):ℝ))*N := by
      rw [eq]
      refine (abs_add_le ..).trans ((add_le_add he hf).trans ?_)
      exact total_error hp hm (by exact_mod_cast hr.1) ht' (by positivity) hden
    change dist (count w N/(N:ℝ)) a<ε
    have diff : count w N/(N:ℝ)-a=(count w N-(N:ℝ)*a)/(N:ℝ) := by field_simp
    rw [Real.dist_eq, diff, abs_div, abs_of_pos hN0]
    exact (div_lt_iff₀ hN0).mpr (bound.trans_lt (mul_lt_mul_of_pos_right hsmall hN0))

  have normality (h₁ : lengthLowerBound) (h₂ : cyclicEstimate) : type_of% @OMA.S_oeis_a048963.main := by
    intro w hw hd
    have hc : ∀ N, count w N =
        (((Finset.range N).filter (fun i => (List.range w.length).map (fun j => digitAt (i+j))=w)).card : ℝ) := by
      intro N
      classical
      simp [count,hit,Finset.sum_boole]
    simpa only [← hc] using all_prefixes h₁ h₂ w hw hd

  let longDigit (p j : ℕ) := (10^(j+1)/p)%10
  let period (p : ℕ) := orderOf (10 : ZMod p)

  have power_period (p : ℕ) : 10^(period p) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    exact pow_orderOf_eq_one (10 : ZMod p)

  have quotient_scaled (p i r : ℕ) :
      10^(i+r)/p/10^r=10^i/p := by
    rw [Nat.div_div_eq_div_mul,pow_add,Nat.mul_div_mul_right _ _ (by positivity)]

  have quotient_shift (p i k : ℕ) (hp : 0<p) :
      10^(i+k)/p = 10^k*(10^i/p)+(10^k*(10^i%p))/p := by
    have he : 10^(i+k)=10^k*(10^i%p)+p*(10^k*(10^i/p)) := by
      conv_lhs => rw [pow_add,← Nat.mod_add_div (10^i) p]
      ring
    rw [he,Nat.add_mul_div_left _ _ hp,add_comm]
  have longDigit_remainder (p i : ℕ) (hp : 0<p) :
      longDigit p i = (10*(10^i%p))/p := by
    unfold longDigit
    rw [quotient_shift p i 1 hp,pow_one,Nat.add_comm, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by decide)
  have period_reduce {p j : ℕ} : 10^(j%period p) ≡ 10^j [MOD p] := by
    change _ %p=_
    conv_rhs => rw [← Nat.mod_add_div j (period p), pow_add,pow_mul]
    have h := (power_period p).pow (j/period p)
    simpa [Nat.ModEq] using ((Nat.ModEq.refl (10^(j%period p))).mul h).symm

  have row_format (n : ℕ) (hexc : pp n≠2 ∧ pp n≠5) :
      row n = List.ofFn (fun j : Fin (period (pp n)) =>
        (((10^period (pp n)-1)/pp n)/10^(period (pp n)-1-j.val))%10) := by
    simp [row,primeReciprocalPeriodDigits,pp,period,hexc.1,hexc.2] at *

  have one_row_digit {n i : ℕ} (hexc : pp n≠2 ∧ pp n≠5) (hi : i < period (pp n)) :
      (row n).getD i 0=longDigit (pp n) i := by
    let p:=pp n
    let d:=period p
    have hp := Nat.prime_nth_prime n
    have hp' : 1<p := hp.one_lt
    have hper := power_period p
    have hrem : (10^d)%p = 1 := by
      change _%p = 1%p at hper
      rwa [Nat.mod_eq_of_lt hp'] at hper
    have hdiv : (10^d-1)/p=10^d/p := by
      have eq := Nat.mod_add_div (10^d) p
      rw [hrem] at eq
      rw [show 10^d-1 = p*(10^d/p) by omega,Nat.mul_div_cancel_left _ (by omega)]
    have he : i+1+(d-1-i)=d := by change i<d at hi;omega
    rw [row_format n hexc, List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]
    change ((10^d-1)/p/10^(d-1-i))%10=(10^(i+1)/p)%10
    have hscale := quotient_scaled p (i+1) (d-1-i)
    rw [he] at hscale
    rw [hdiv,hscale]

  have cyclic_longDigit {n : ℕ} (hexc : pp n≠2 ∧ pp n≠5) (j : ℕ) :
      cyc n j = longDigit (pp n) j := by
    let p:=pp n
    have hp : 0<p := (Nat.prime_nth_prime n).pos
    have hlen : (row n).length=period p := by simp [row_format n hexc,p]
    have hd : 0<period p := hlen ▸ (row_length_bounds n).1
    unfold cyc
    rw [hlen,one_row_digit hexc (Nat.mod_lt _ hd)]
    rw [longDigit_remainder _ _ hp,longDigit_remainder _ _ hp]
    exact congrArg (fun r => 10*r/p) (period_reduce (j:=j) (p:=p))

  let digitWord (f : ℕ → ℕ) (i k : ℕ) := (List.range k).map fun j => f (i+j)
  let value (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse

  have block_division (p i k : ℕ) :
      value (digitWord (longDigit p) i k)+10^k*(10^i/p)=10^(i+k)/p := by
    induction k with
    | zero => simp [value,digitWord]
    | succ k ih =>
      have he : 10^(i+k+1)/p/10=10^(i+k)/p := by simpa using quotient_scaled p (i+k) 1
      have hrep := Nat.mod_add_div (10^(i+k+1)/p) 10
      rw [he] at hrep
      have hword : value (digitWord (longDigit p) i (k+1)) =
          longDigit p (i+k)+10*value (digitWord (longDigit p) i k) := by
        simp [value,digitWord,List.range_succ,Nat.ofDigits]
      rw [hword,pow_succ]
      rw [show longDigit p (i+k)=(10^(i+(k+1))/p)%10 by simp [longDigit,Nat.add_assoc]]
      rw [Nat.add_assoc i k 1] at hrep
      rw [← ih] at hrep
      nlinarith

  have block_remainder (p i k : ℕ) (hp : 0<p) :
      value (digitWord (longDigit p) i k)=10^k*(10^i%p)/p := by
    have h := block_division p i k
    rw [quotient_shift p i k hp] at h
    omega

  have word_iff_value (p i : ℕ) (w : List ℕ) (hd : ∀ d ∈ w, d<10) :
      digitWord (longDigit p) i w.length=w ↔ value (digitWord (longDigit p) i w.length)=value w := by
    refine ⟨fun h => congrArg value h,fun h => ?_⟩
    apply List.reverse_inj.mp
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10) (by simp [digitWord]) _ _ h
    · intro j hj
      have h' := List.mem_reverse.mp hj
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h'
      exact Nat.mod_lt _ (by decide)
    · intro j hj
      exact hd j (List.mem_reverse.mp hj)

  let orbit (p : ℕ) [NeZero p] := (range (period p)).image (fun i => (10:ZMod p)^i)
  have orbit_card (p : ℕ) [NeZero p] : (orbit p).card=period p := by
    classical
    dsimp only [orbit]
    rw [card_image_of_injOn,card_range]
    intro i hi j hj h
    exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

  have orbit_closed {p : ℕ} [NeZero p] (hd : 0<period p) {x y : ZMod p}
      (hx : x∈orbit p) (hy : y∈orbit p) : x*y∈orbit p := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(i+j)%period p, mem_range.mpr (Nat.mod_lt _ hd),
      by rw [pow_mod_orderOf, pow_add]⟩

  have orbit_bound {p : ℕ} [Fact p.Prime] (ha : (10:ZMod p)≠0) {t : ZMod p} (ht : t≠0) :
      ‖ft (orbit p) t‖ ≤ 3*(p:ℝ)^(7/32:ℝ) * Real.sqrt (orbit p).card := by
    have hd : 0<period p := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr ha).isOfFinOrder
    apply subgroup_bound _ _ _ (fun _ hx _ hy => orbit_closed hd hx hy) _ ht
    · exact card_pos.mp (by rwa [orbit_card])
    · intro hin
      obtain ⟨i,_,hi⟩ := mem_image.mp hin
      exact pow_ne_zero i ha hi
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [orbit_card, ← pow_mul, Nat.mul_comm, pow_mul]
      simp [period, pow_orderOf_eq_one]

  have cyclic_orbit_count (n : ℕ) (hexc : pp n≠2 ∧ pp n≠5) (w : List ℕ)
      (hd : ∀ a ∈ w, a<10) :
      let p:=pp n
      have : NeZero p := ⟨(Nat.prime_nth_prime n).ne_zero⟩
      cyclicCount w n = ((orbit p).filter (fun h => 10^w.length*h.val/p=value w)).card := by
    let p:=pp n
    have : NeZero p := ⟨(Nat.prime_nth_prime n).ne_zero⟩
    have hp : 0<p := (Nat.prime_nth_prime n).pos
    have hlen : (row n).length=period p := by simp [row_format n hexc,p]
    have hcf : (cyc n) = longDigit p := funext (cyclic_longDigit hexc)
    have he (i : ℕ) : hit w (cyc n) i =
          if 10^w.length*((10:ZMod p)^i).val/p=value w then 1 else 0 := by
      rw [hcf]
      unfold hit
      change (if digitWord (longDigit p) i w.length=w then _ else _) = _
      simp only [word_iff_value p i w hd,block_remainder p i w.length hp]
      have hv : ((10:ZMod p)^i).val=10^i%p := by
        exact (ZMod.val_natCast p (10^i)) ▸ (by push_cast; rfl)
      rw [hv]
    change cyclicCount w n = (((orbit p).filter _).card:ℝ)
    dsimp only [cyclicCount]
    rw [hlen]
    simp_rw [he]
    classical
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    dsimp only [orbit]
    rw [Finset.sum_image]
    intro i hi j hj he
    exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he

  have cyclic_estimate_of_fourier (hs : Interval) : cyclicEstimate := by
    intro w hw hd n
    let p:=pp n
    have hp : p.Prime := Nat.prime_nth_prime n
    have : Fact p.Prime := ⟨hp⟩
    by_cases exc : pp n=2 ∨ pp n=5
    · have row0 : row n=[0] := by simp [row,primeReciprocalPeriodDigits,pp] at *;tauto
      have he : cyclicCount w n=0 ∨ cyclicCount w n=1 := by
        simpa [cyclicCount,row0] using hit_mem w (cyc n) 0
      have hpos : 0≤1/(10:ℝ)^w.length := by positivity
      have hle : 1/(10:ℝ)^w.length ≤1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have hpow : 1≤(pp n:ℝ)^(29/128:ℝ) := Real.one_le_rpow
        (by exact_mod_cast hp.one_lt.le) (by norm_num)
      have hk' : 1 ≤ 388*(pp n:ℝ)^(29/128:ℝ) :=
        one_le_mul_of_one_le_of_one_le (by norm_num) hpow
      rw [row0]
      simp only [List.length_cons,List.length_nil,zero_add,Nat.cast_one,one_mul,
        Real.sqrt_one,mul_one]
      rcases he with he|he <;> rw [he,abs_le] <;> constructor <;> linarith
    · have hexc : pp n≠2 ∧ pp n≠5 := by tauto
      have hz : (10:ZMod p)≠0 := by
        intro hz
        have hh : p∣2*5 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa using hz)
        rcases hp.dvd_mul.mp hh with h|h
        · exact hexc.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        · exact hexc.2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h)
      have hv : value w < 10^w.length := by
        simpa [value] using Nat.ofDigits_lt_base_pow_length (b:=10) (l:=w.reverse) (by decide) (by simpa using hd)
      have hn : (orbit p).Nonempty := card_pos.mp (by
        rw [orbit_card]
        exact orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr hz).isOfFinOrder)
      have hf := hs p hp (orbit p) (10^w.length) (value w) (by positivity) hv hn
        (fun _ ht => orbit_bound hz ht)
      rw [cyclic_orbit_count n hexc w hd]
      have hlen : (row n).length=period p := by simp [row_format n hexc,p]
      rw [orbit_card] at hf
      push_cast at hf
      simpa [hlen,div_eq_mul_inv,p] using hf
  exact normality lengthInput (cyclic_estimate_of_fourier intervalInput)

end
end PeriodDigits

end

theorem OMA.solution : type_of% @OMA.S_oeis_a048963.main :=
  PeriodDigits.normal PeriodDigits.mass PeriodDigits.interval_bound
