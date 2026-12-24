import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Regularized first-order sub-reduction of Bugeaud32.adamczewski_faverjon.R1.H2
following B. Adamczewski and C. Faverjon, Mahler's method in several variables
and finite automata, arXiv:2012.08283 (2020), Sections 2, 4, and 10.

In the parent hypothesis, each coordinate sequence belongs to a finite bounded
k_i-kernel dissection system evaluated at a possibly singular rational point
alpha_i in (0, 1), with Q-linearly independent logarithms log(alpha_i).
Inside this reduction we prove:
1. Synchronization of transformation orders k_i to powers q_i = k_i ^ d_i >= 2
   so any two distinct q_i and q_j share no common positive power.
2. Exact d_i-fold iteration of each finite k_i-kernel dissection system on the
   same finite state set S_i into a finite q_i-kernel dissection system.
3. Coordinatewise regularization and Q[z]-basis extraction (via H1) shifting
   each point to beta_i = alpha_i ^ (q_i ^ R_i) where the extracted first-order
   invertible q_i-Mahler system has no poles or determinant zeros anywhere along
   the forward orbit of beta_i, while reconstructing y_i as a Q-linear
   combination of the regular basis values at beta_i.
4. Preservation of Q-linear independence of logarithms under the positive-power
   shifts alpha_i -> beta_i = alpha_i ^ (q_i ^ R_i).
5. Assembly of diagonal orbit nonvanishing (H2), common-order regular first-order
   Mahler purity (H3, Theorem 2.1 and Theorem 1.5), and power-independent-orders
   block algebraic disjointness (H4, Theorem 4.1).
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2

open Filter Polynomial
open scoped BigOperators Classical Topology

private lemma synchronize_orders {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ∃ q : ι → ℕ, (∀ i, ∃ d : ℕ, 0 < d ∧ k i ^ d = q i) ∧
      ∀ i j, q i ≠ q j → ∀ u v : ℕ, 0 < u → 0 < v → q i ^ u ≠ q j ^ v := by
  let rel (x y : ℕ) := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x ^ a = y ^ b
  have refl (x : ℕ) : rel x x := ⟨1, 1, by decide, by decide, rfl⟩
  have symm {x y : ℕ} : rel x y → rel y x := by
    rintro ⟨a, b, ha, hb, h⟩
    exact ⟨b, a, hb, ha, h.symm⟩
  have trans {x y z : ℕ} : rel x y → rel y z → rel x z := by
    rintro ⟨a, b, ha, hb, hxy⟩ ⟨c, d, hc, hd, hyz⟩
    refine ⟨a * c, d * b, Nat.mul_pos ha hc, Nat.mul_pos hd hb, ?_⟩
    calc
      x ^ (a * c) = (y ^ b) ^ c := by rw [pow_mul, hxy]
      _ = (y ^ c) ^ b := by rw [← pow_mul, Nat.mul_comm b c, pow_mul]
      _ = z ^ (d * b) := by rw [hyz, pow_mul]
  let common (i : ι) (m : ℕ) :=
    ∀ j, rel (k i) (k j) → ∃ d : ℕ, 0 < d ∧ k j ^ d = m
  have exists_common (i : ι) : ∃ m, common i m := by
    have exponent (j : ι) : ∃ e : ℕ, 0 < e ∧
        (rel (k i) (k j) → ∃ f : ℕ, 0 < f ∧ k i ^ e = k j ^ f) := by
      by_cases hr : rel (k i) (k j)
      · obtain ⟨e, f, he, hf, h⟩ := hr
        exact ⟨e, he, fun _ => ⟨f, hf, h⟩⟩
      · exact ⟨1, by decide, fun h => (hr h).elim⟩
    choose e he witness using exponent
    let D := ∏ j, e j
    have hD : 0 < D := Finset.prod_pos fun j _ => he j
    refine ⟨k i ^ D, fun j hrel => ?_⟩
    obtain ⟨f, hf, heq⟩ := witness j hrel
    obtain ⟨c, hc⟩ : e j ∣ D := Finset.dvd_prod_of_mem e (Finset.mem_univ j)
    have hcpos : 0 < c := by
      by_contra! h
      have hc0 : c = 0 := by omega
      simp [hc, hc0] at hD
    exact ⟨f * c, Nat.mul_pos hf hcpos, by rw [hc, pow_mul, pow_mul, heq]⟩
  let q (i : ι) := Nat.find (exists_common i)
  have hp (i : ι) : ∃ d : ℕ, 0 < d ∧ k i ^ d = q i :=
    Nat.find_spec (exists_common i) i (refl _)
  refine ⟨q, hp, ?_⟩
  intro i j hne a b ha hb hab
  obtain ⟨u, hu, hi⟩ := hp i
  obtain ⟨v, hv, hj⟩ := hp j
  have hij : rel (k i) (k j) := ⟨u * a, v * b, Nat.mul_pos hu ha,
    Nat.mul_pos hv hb, by simpa only [pow_mul, hi, hj] using hab⟩
  apply hne
  apply Nat.find_congr'
  intro m
  exact ⟨fun h l hl => h l (trans hij hl), fun h l hl => h l (trans (symm hij) hl)⟩

private lemma fin_div_lt_pow {k d : ℕ} (hk : 0 < k) {x : ℕ} (hx : x < k ^ (d + 1)) :
    x / k < k ^ d := by
  by_contra hge
  have hle : k ^ d ≤ x / k := Nat.le_of_not_lt hge
  have hmul : k * k ^ d ≤ k * (x / k) := Nat.mul_le_mul_left k hle
  have hdiv : k * (x / k) + x % k = x := Nat.div_add_mod x k
  have hpow : k ^ (d + 1) = k * k ^ d := by rw [pow_succ, Nat.mul_comm]
  have _ := hk
  omega

private lemma euclid_unique {k q1 r1 q2 r2 : ℕ} (hr1 : r1 < k) (hr2 : r2 < k)
    (heq : k * q1 + r1 = k * q2 + r2) : q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : k * (q1 + 1) ≤ k * q2 := Nat.mul_le_mul_left k hlt
      have h2 : k * (q1 + 1) = k * q1 + k := by ring
      omega
    · have h1 : k * (q2 + 1) ≤ k * q1 := Nat.mul_le_mul_left k hgt
      have h2 : k * (q2 + 1) = k * q2 + k := by ring
      omega
  subst hq
  exact ⟨rfl, by omega⟩

private lemma iterate_k_kernel_dissection {σ : Type*} {k : ℕ} (hk : 0 < k)
    (F : σ → ℝ → ℝ) (tr : σ → Fin k → σ)
    (step : ∀ (s : σ) (z : ℝ), |z| < 1 → F s z = ∑ j : Fin k, z ^ j.1 * F (tr s j) (z ^ k))
    (d : ℕ) :
    ∃ tr_d : σ → Fin (k ^ d) → σ, ∀ (s : σ) (z : ℝ), |z| < 1 →
      F s z = ∑ J : Fin (k ^ d), z ^ J.1 * F (tr_d s J) (z ^ (k ^ d)) := by
  induction d with
  | zero =>
    refine ⟨fun s _ => s, fun s z _ => ?_⟩
    change F s z = ∑ J : Fin 1, z ^ J.1 * F s (z ^ 1)
    simp
  | succ d ih =>
    obtain ⟨tr_d, htr_d⟩ := ih
    let tr_succ : σ → Fin (k ^ (d + 1)) → σ := fun s J =>
      tr_d (tr s ⟨J.1 % k, Nat.mod_lt J.1 hk⟩) ⟨J.1 / k, fin_div_lt_pow hk J.2⟩
    refine ⟨tr_succ, fun s z hz => ?_⟩
    have hzk : |z ^ k| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg z) hz hk.ne'
    let e : Fin k × Fin (k ^ d) ≃ Fin (k ^ (d + 1)) :=
      { toFun := fun p => ⟨k * p.2.1 + p.1.1, by
          have h1 : k * (p.2.1 + 1) ≤ k * k ^ d := Nat.mul_le_mul_left k p.2.2
          have h2 : k * (p.2.1 + 1) = k * p.2.1 + k := by ring
          have h3 : k ^ (d + 1) = k * k ^ d := by rw [pow_succ, Nat.mul_comm]
          have h4 := p.1.2
          omega⟩
        invFun := fun J => (⟨J.1 % k, Nat.mod_lt J.1 hk⟩, ⟨J.1 / k, fin_div_lt_pow hk J.2⟩)
        left_inv := fun p => by
          have h := euclid_unique (Nat.mod_lt (k * p.2.1 + p.1.1) hk) p.1.2
            (Nat.div_add_mod (k * p.2.1 + p.1.1) k)
          ext
          · exact h.2
          · exact h.1
        right_inv := fun J => by
          ext
          exact Nat.div_add_mod J.1 k }
    rw [step s z hz]
    simp_rw [fun j => htr_d (tr s j) (z ^ k) hzk, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun p => ?_
    have h := euclid_unique (Nat.mod_lt (k * p.2.1 + p.1.1) hk) p.1.2
      (Nat.div_add_mod (k * p.2.1 + p.1.1) k)
    have hj : (⟨(e p).1 % k, Nat.mod_lt (e p).1 hk⟩ : Fin k) = p.1 := Fin.ext h.2
    have hJ : (⟨(e p).1 / k, fin_div_lt_pow hk (e p).2⟩ : Fin (k ^ d)) = p.2 := Fin.ext h.1
    have htr_eq : tr_succ s (e p) = tr_d (tr s p.1) p.2 := by
      dsimp [tr_succ]
      rw [hj, hJ]
    rw [htr_eq]
    have hexp1 : z ^ p.1.1 * (z ^ k) ^ p.2.1 = z ^ (k * p.2.1 + p.1.1) := by
      rw [← pow_mul, ← pow_add, add_comm]
    have hexp2 : (z ^ k) ^ (k ^ d) = z ^ (k ^ (d + 1)) := by
      rw [← pow_mul, pow_succ, Nat.mul_comm]
    rw [← mul_assoc, hexp1, hexp2]
    rfl

private lemma log_pow_linearIndependent {r : ℕ} (α : Fin r → ℚ) (e : Fin r → ℕ)
    (he : ∀ i, 0 < e i)
    (hlog : LinearIndependent ℚ (fun i => Real.log (α i : ℝ))) :
    LinearIndependent ℚ (fun i => Real.log (((α i ^ e i : ℚ) : ℝ))) := by
  rw [Fintype.linearIndependent_iff] at hlog ⊢
  intro g hg i
  have hrew : ∑ j : Fin r, g j • Real.log (((α j ^ e j : ℚ) : ℝ)) =
      ∑ j : Fin r, (g j * (e j : ℚ)) • Real.log (α j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.cast_pow, Real.log_pow]
    simp [Rat.smul_def, mul_assoc]
  rw [hrew] at hg
  have hzero : g i * (e i : ℚ) = 0 := hlog (fun j => g j * (e j : ℚ)) hg i
  have he_ne : (e i : ℚ) ≠ 0 := by exact_mod_cast (he i).ne'
  exact (mul_eq_zero.mp hzero).resolve_right he_ne

/-- One-variable regularization and Q[z]-basis extraction for bounded finite q-kernel
Mahler systems at a rational point alpha in (0, 1). -/
def H1 : Prop :=
  ∀ (q B m : ℕ), 2 ≤ q → ∀ (α : ℚ), 0 < α → α < 1 →
    ∀ (seq : Fin m → ℕ → ℕ) (step : Fin m → Fin q → Fin m),
      (∀ u l, seq u l ≤ B) →
      (∀ (u : Fin m) (z : ℝ), |z| < 1 →
        ∑' l : ℕ, (seq u l : ℝ) * z ^ l =
          ∑ j : Fin q, z ^ j.1 * ∑' l : ℕ, (seq (step u j) l : ℝ) * (z ^ q) ^ l) →
      ∃ (n R B' : ℕ) (c : Fin n → ℕ → ℕ) (M : Matrix (Fin m) (Fin n) ℚ)
        (Q : Polynomial ℚ) (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)),
        (∀ t l, c t l ≤ B') ∧
        (∀ u : Fin m,
          ∑' l : ℕ, (seq u l : ℝ) * (α : ℝ) ^ l =
            ∑ t : Fin n, (M u t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * ((α ^ (q ^ R) : ℚ) : ℝ) ^ l) ∧
        (∀ P : Fin n → Polynomial ℚ,
          (∀ z : ℝ, |z| < 1 →
            ∑ t : Fin n, (Polynomial.aeval z (P t)) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) = 0) →
          ∀ t : Fin n, P t = 0) ∧
        (∀ (t : Fin n) (z : ℝ), |z| < 1 →
          (Polynomial.aeval z Q) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) =
            ∑ u : Fin n, (Polynomial.aeval z (A t u)) * (∑' l : ℕ, (c u l : ℝ) * (z ^ q) ^ l)) ∧
        (∀ l : ℕ,
          Polynomial.eval ((α ^ (q ^ R)) ^ (q ^ l)) Q ≠ 0 ∧
          Polynomial.eval ((α ^ (q ^ R)) ^ (q ^ l)) A.det ≠ 0)

/-- Diagonal q-Mahler orbit admissibility: at rational points beta_i in (0, 1) with
Q-linearly independent logarithms, every nonzero multivariable complex power series
absolutely convergent on a positive power ray of beta is eventually nonvanishing along
the diagonal orbit beta ^ (q ^ l). -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ), 2 ≤ q → ∀ (β : ι → ℚ),
    (∀ i, 0 < β i ∧ β i < 1) →
    LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) →
    ∀ (coeff : (ι → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
      Summable (fun e : ι → ℕ => ‖coeff e‖ * (∏ i : ι, (β i : ℝ) ^ e i) ^ L) →
      ∀ᶠ l : ℕ in Filter.atTop,
        (∑' e : ι → ℕ, (∏ i : ι, (β i : ℝ) ^ e i) ^ (q ^ l) • coeff e) ≠ 0

/-- Common-order regular first-order Mahler purity (Adamczewski-Faverjon, Theorems 1.5
and 2.1): transcendental rational linear combinations of Q[z]-linearly independent
regular invertible first-order q-Mahler systems at admissible multiplicatively
independent rational points beta_i in (0, 1) are algebraically independent over Q. -/
def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ), 2 ≤ q →
    ∀ (n B' : ι → ℕ) (β : ι → ℚ)
      (c : ∀ i : ι, Fin (n i) → ℕ → ℕ)
      (w : ∀ i : ι, Fin (n i) → ℚ)
      (Q : ι → Polynomial ℚ)
      (A : ∀ i : ι, Matrix (Fin (n i)) (Fin (n i)) (Polynomial ℚ)),
      (∀ i, 0 < β i ∧ β i < 1) →
      LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) →
      (∀ (coeff : (ι → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
        Summable (fun e : ι → ℕ => ‖coeff e‖ * (∏ i : ι, (β i : ℝ) ^ e i) ^ L) →
        ∀ᶠ l : ℕ in Filter.atTop,
          (∑' e : ι → ℕ, (∏ i : ι, (β i : ℝ) ^ e i) ^ (q ^ l) • coeff e) ≠ 0) →
      (∀ i t l, c i t l ≤ B' i) →
      (∀ i (P : Fin (n i) → Polynomial ℚ),
        (∀ z : ℝ, |z| < 1 →
          ∑ t : Fin (n i), (Polynomial.aeval z (P t)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) = 0) →
        ∀ t : Fin (n i), P t = 0) →
      (∀ i (t : Fin (n i)) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z (Q i)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) =
          ∑ u : Fin (n i), (Polynomial.aeval z (A i t u)) * (∑' l : ℕ, (c i u l : ℝ) * (z ^ q) ^ l)) →
      (∀ i (l : ℕ),
        Polynomial.eval ((β i) ^ (q ^ l)) (Q i) ≠ 0 ∧
        Polynomial.eval ((β i) ^ (q ^ l)) (A i).det ≠ 0) →
      (∀ i, Transcendental ℚ
        (∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (β i : ℝ) ^ l)) →
      AlgebraicIndependent ℚ
        (fun i : ι => ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (β i : ℝ) ^ l)

/-- Multiplicatively-independent-orders regular first-order Mahler block disjointness
(Adamczewski-Faverjon, Theorem 4.1): when distinct transformation orders q_i share no
common positive power and each equal-order block of regular first-order Mahler values
is algebraically independent over Q, the full tuple is algebraically independent over Q. -/
def H4 : Prop :=
  ∀ (r : ℕ) (q n B' : Fin r → ℕ) (β : Fin r → ℚ)
    (c : ∀ i : Fin r, Fin (n i) → ℕ → ℕ)
    (w : ∀ i : Fin r, Fin (n i) → ℚ)
    (Q : Fin r → Polynomial ℚ)
    (A : ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (Polynomial ℚ)),
    (∃ i j : Fin r, q i ≠ q j) →
    (∀ i j : Fin r, q i ≠ q j → ∀ u v : ℕ, 0 < u → 0 < v → q i ^ u ≠ q j ^ v) →
    (∀ i, 2 ≤ q i) →
    (∀ i, 0 < β i ∧ β i < 1) →
    LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) →
    (∀ t : Set.range q,
      ∀ (coeff : ({i : Fin r // q i = t.1} → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
        Summable (fun e => ‖coeff e‖ * (∏ i : {i : Fin r // q i = t.1}, (β i.1 : ℝ) ^ e i) ^ L) →
        ∀ᶠ l : ℕ in Filter.atTop,
          (∑' e, (∏ i : {i : Fin r // q i = t.1}, (β i.1 : ℝ) ^ e i) ^ (t.1 ^ l) • coeff e) ≠ 0) →
    (∀ i t l, c i t l ≤ B' i) →
    (∀ i (P : Fin (n i) → Polynomial ℚ),
      (∀ z : ℝ, |z| < 1 →
        ∑ t : Fin (n i), (Polynomial.aeval z (P t)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) = 0) →
      ∀ t : Fin (n i), P t = 0) →
    (∀ i (t : Fin (n i)) (z : ℝ), |z| < 1 →
      (Polynomial.aeval z (Q i)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) =
        ∑ u : Fin (n i), (Polynomial.aeval z (A i t u)) * (∑' l : ℕ, (c i u l : ℝ) * (z ^ (q i)) ^ l)) →
    (∀ i (l : ℕ),
      Polynomial.eval ((β i) ^ ((q i) ^ l)) (Q i) ≠ 0 ∧
      Polynomial.eval ((β i) ^ ((q i) ^ l)) (A i).det ≠ 0) →
    (∀ t : Set.range q,
      AlgebraicIndependent ℚ
        (fun i : {i : Fin r // q i = t.1} =>
          ∑ u : Fin (n i.1), (w i.1 u : ℝ) * ∑' l : ℕ, (c i.1 u l : ℝ) * (β i.1 : ℝ) ^ l)) →
    AlgebraicIndependent ℚ
      (fun i : Fin r => ∑ u : Fin (n i), (w i u : ℝ) * ∑' l : ℕ, (c i u l : ℝ) * (β i : ℝ) ^ l)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Bugeaud32_adamczewski_faverjon_R1.H2 := by
  intro hReg hOrbit hCommon hMixed r k B α a hk hα hlog hsys htrans
  obtain ⟨q, hpowers, hsep⟩ := synchronize_orders k
  choose d hd_pos hq_eq using hpowers
  have hq2 : ∀ i : Fin r, 2 ≤ q i := by
    intro i
    rw [← hq_eq i]
    exact one_lt_pow₀ (show 1 < k i from hk i) (hd_pos i).ne'
  have hreg_each : ∀ i : Fin r,
      ∃ (n R B' : ℕ) (c : Fin n → ℕ → ℕ) (w : Fin n → ℚ)
        (Q : Polynomial ℚ) (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)),
        (∀ t l, c t l ≤ B') ∧
        (∑' l : ℕ, (a i l : ℝ) * (α i : ℝ) ^ l =
          ∑ t : Fin n, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * (((α i) ^ ((q i) ^ R) : ℚ) : ℝ) ^ l) ∧
        (∀ P : Fin n → Polynomial ℚ,
          (∀ z : ℝ, |z| < 1 →
            ∑ t : Fin n, (Polynomial.aeval z (P t)) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) = 0) →
          ∀ t : Fin n, P t = 0) ∧
        (∀ (t : Fin n) (z : ℝ), |z| < 1 →
          (Polynomial.aeval z Q) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) =
            ∑ u : Fin n, (Polynomial.aeval z (A t u)) * (∑' l : ℕ, (c u l : ℝ) * (z ^ (q i)) ^ l)) ∧
        (∀ l : ℕ,
          Polynomial.eval (((α i) ^ ((q i) ^ R)) ^ ((q i) ^ l)) Q ≠ 0 ∧
          Polynomial.eval (((α i) ^ ((q i) ^ R)) ^ ((q i) ^ l)) A.det ≠ 0) := by
    intro i
    obtain ⟨S, ha_mem, hS_bd, tr, htr⟩ := hsys i
    let G : S → ℝ → ℝ := fun s z => ∑' l : ℕ, (s.1 l : ℝ) * z ^ l
    have hk_pos : 0 < k i := by have := hk i; omega
    obtain ⟨tr_d, htr_d⟩ := iterate_k_kernel_dissection hk_pos G tr htr (d i)
    let eS : S ≃ Fin S.card := S.equivFin
    let eJ : Fin (k i ^ d i) ≃ Fin (q i) := finCongr (hq_eq i)
    let seq : Fin S.card → ℕ → ℕ := fun u => (eS.symm u).1
    let step_q : Fin S.card → Fin (q i) → Fin S.card := fun u J =>
      eS (tr_d (eS.symm u) (eJ.symm J))
    have hseq_bd : ∀ u l, seq u l ≤ B i := fun u l => hS_bd _ (eS.symm u).2 l
    have hstep_q : ∀ (u : Fin S.card) (z : ℝ), |z| < 1 →
        ∑' l : ℕ, (seq u l : ℝ) * z ^ l =
          ∑ J : Fin (q i), z ^ J.1 * ∑' l : ℕ, (seq (step_q u J) l : ℝ) * (z ^ (q i)) ^ l := by
      intro u z hz
      change G (eS.symm u) z = _
      rw [htr_d (eS.symm u) z hz]
      refine Fintype.sum_equiv eJ _ _ fun J => ?_
      have hval : (eJ J).1 = J.1 := rfl
      have hst : seq (step_q u (eJ J)) = (tr_d (eS.symm u) J).1 := by
        dsimp [seq, step_q]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rw [hval, hst, ← hq_eq i]
    obtain ⟨n, R, B', c, M, Q, A, hc_bd, hM_eq, hc_ind, hMahler, hRegβ⟩ :=
      hReg (q i) (B i) S.card (hq2 i) (α i) (hα i).1 (hα i).2 seq step_q hseq_bd hstep_q
    let u₀ : Fin S.card := eS ⟨a i, ha_mem⟩
    have hseq_u₀ : seq u₀ = a i := by
      dsimp [seq, u₀]
      rw [Equiv.symm_apply_apply]
    refine ⟨n, R, B', c, fun t => M u₀ t, Q, A, hc_bd, ?_, hc_ind, hMahler, hRegβ⟩
    have hu₀ := hM_eq u₀
    rwa [hseq_u₀] at hu₀
  choose n R B' c w Q A hc_bd hy_eq hc_ind hMahler hRegβ using hreg_each
  let β : Fin r → ℚ := fun i => (α i) ^ ((q i) ^ (R i))
  have hRegβ' : ∀ (i : Fin r) (l : ℕ),
      Polynomial.eval ((β i) ^ ((q i) ^ l)) (Q i) ≠ 0 ∧
      Polynomial.eval ((β i) ^ ((q i) ^ l)) (A i).det ≠ 0 := hRegβ
  have hpow_pos : ∀ i : Fin r, 0 < (q i) ^ (R i) := fun i =>
    pow_pos (by have := hq2 i; omega) (R i)
  have hβ_bounds : ∀ i : Fin r, 0 < β i ∧ β i < 1 := fun i =>
    ⟨pow_pos (hα i).1 _, pow_lt_one₀ (hα i).1.le (hα i).2 (hpow_pos i).ne'⟩
  have hβ_log : LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) :=
    log_pow_linearIndependent α (fun i => (q i) ^ (R i)) hpow_pos hlog
  let y_reg : Fin r → ℝ := fun i =>
    ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (β i : ℝ) ^ l
  have hy_fun : (fun i : Fin r => ∑' l : ℕ, (a i l : ℝ) * (α i : ℝ) ^ l) = y_reg := by
    ext i
    exact hy_eq i
  have htrans_reg : ∀ i : Fin r, Transcendental ℚ (y_reg i) := by
    intro i
    dsimp only [y_reg]
    rw [← hy_eq i]
    exact htrans i
  rw [hy_fun]
  have horbit_block : ∀ t : Set.range q,
      ∀ (coeff : ({i : Fin r // q i = t.1} → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
        Summable (fun e => ‖coeff e‖ * (∏ i : {i : Fin r // q i = t.1}, (β i.1 : ℝ) ^ e i) ^ L) →
        ∀ᶠ l : ℕ in Filter.atTop,
          (∑' e, (∏ i : {i : Fin r // q i = t.1}, (β i.1 : ℝ) ^ e i) ^ (t.1 ^ l) • coeff e) ≠ 0 := by
    intro t
    have ht2 : 2 ≤ t.1 := by
      obtain ⟨i, hi⟩ := t.2
      exact hi ▸ hq2 i
    exact hOrbit {i : Fin r // q i = t.1} t.1 ht2 (fun i => β i.1) (fun i => hβ_bounds i.1)
      (hβ_log.comp _ Subtype.val_injective)
  have hblock_ind : ∀ t : Set.range q,
      AlgebraicIndependent ℚ (fun i : {i : Fin r // q i = t.1} => y_reg i.1) := by
    intro t
    have ht2 : 2 ≤ t.1 := by
      obtain ⟨i, hi⟩ := t.2
      exact hi ▸ hq2 i
    exact hCommon {i : Fin r // q i = t.1} t.1 ht2 (fun i => n i.1) (fun i => B' i.1)
      (fun i => β i.1) (fun i => c i.1) (fun i => w i.1) (fun i => Q i.1) (fun i => A i.1)
      (fun i => hβ_bounds i.1) (hβ_log.comp _ Subtype.val_injective) (horbit_block t)
      (fun i => hc_bd i.1) (fun i => hc_ind i.1)
      (fun ⟨idx, hidx⟩ u z hz => by
        have hm := hMahler idx u z hz
        rw [hidx] at hm
        exact hm)
      (fun ⟨idx, hidx⟩ l => by
        have hr := hRegβ' idx l
        rw [hidx] at hr
        exact hr)
      (fun i => htrans_reg i.1)
  by_cases hdistinct : ∃ i j : Fin r, q i ≠ q j
  · exact hMixed r q n B' β c w Q A hdistinct hsep hq2 hβ_bounds hβ_log horbit_block
      hc_bd hc_ind hMahler hRegβ' hblock_ind
  · cases isEmpty_or_nonempty (Fin r) with
    | inl _ => exact algebraicIndependent_empty_type
    | inr hne =>
      obtain ⟨i₀⟩ := hne
      have hsame : ∀ i : Fin r, q i = q i₀ := fun i =>
        Classical.byContradiction fun h => hdistinct ⟨i, i₀, h⟩
      exact hCommon (Fin r) (q i₀) (hq2 i₀) n B' β c w Q A hβ_bounds hβ_log
        (hOrbit (Fin r) (q i₀) (hq2 i₀) β hβ_bounds hβ_log) hc_bd hc_ind
        (fun i u z hz => by rw [← hsame i]; exact hMahler i u z hz)
        (fun i l => by rw [← hsame i]; exact hRegβ' i l)
        htrans_reg

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2
