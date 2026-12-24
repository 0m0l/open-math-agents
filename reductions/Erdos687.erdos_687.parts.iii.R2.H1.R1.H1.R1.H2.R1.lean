import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1

-- Reduction Erdos687.erdos_687.parts.iii.R2.H1.R1.H1.R1.H2.R1 of step Erdos687.erdos_687.parts.iii.R2.H1.R1.H1.R1.H2
-- Credit: @kumagi

/-!
# A necessary concentration of pairs in a covering

Write z = 2^(2j). First sieve [1,z³] at primes up to z, leaving S.
In a full covering each survivor can be assigned to one prime p
in (z,2z²]. The resulting disjoint sets have all differences
divisible by their label. We estimate the total number of ordered
distinct pairs in these sets, weighted by p log z / log p.

A factorial estimate and a cofinal choice of j control the reciprocal
weights. The pair obstruction below is unconditional. The two sieve
estimates at the end are the remaining inputs.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1

open Finset Real

lemma factorial_log (n : ℕ) :
    ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p =
      log (n.factorial : ℝ) := by
  have hfac : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
      fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero _⟩⟩
  have he := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [hfac] at he
  have he' : (n.factorial : ℝ) = ∏ p ∈ n.primesLE, (p : ℝ)^n.factorial.factorization p := by
    exact_mod_cast he
  rw [he', Real.log_prod]
  · exact sum_congr rfl (fun p _ => (Real.log_pow _ _).symm)
  intro p hp
  have h := (Nat.mem_primesLE.mp hp).2.pos
  positivity

lemma legendre_piece (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n : ℝ) * (log p / p) ≤
      (n.factorial.factorization p : ℝ) * log p + log p := by
  have hd : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (by omega : Nat.log p n < Nat.log p n + 2)]
    simpa using single_le_sum (f := fun i => n / p^i) (fun i _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
  have hq : n < (n.factorial.factorization p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
  have hr : (n : ℝ) / p ≤ (n.factorial.factorization p : ℝ) + 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
    exact_mod_cast hq.le
  have hl : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  calc
    _ = (n : ℝ) / p * log p := by ring
    _ ≤ _ := by simpa [add_mul] using mul_le_mul_of_nonneg_right hr hl

/-- The rounding loss in the first term of Legendre's formula costs
at most the first Chebyshev function. -/
lemma weight_bound {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primesLE, log (p : ℝ) / p ≤ log n + log 4 := by
  have hf : log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le_pow n
  have hθ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
  rw [mul_sum]
  have h := sum_le_sum (s := n.primesLE)
    (fun p hp => legendre_piece n (Nat.mem_primesLE.mp hp).2)
  rw [sum_add_distrib, factorial_log] at h
  linarith


lemma slow_step (F : ℕ → ℝ) {B δ : ℝ}
    (hB : ∀ j, F j ≤ B) (hδ : 0 < δ) (J : ℕ) :
    ∃ j ≥ J, F (2*j+1) ≤ F j + δ := by
  by_contra! h
  have grow (r : ℕ) : ∃ j ≥ J, F J + (r : ℝ)*δ ≤ F j := by
    induction r with
    | zero => exact ⟨J, le_rfl, by simp⟩
    | succ r ih =>
      obtain ⟨j, hj, hr⟩ := ih
      refine ⟨2*j+1, by omega, ?_⟩
      rw [Nat.cast_succ]
      linarith [h j hj]
  obtain ⟨r, hr⟩ := exists_nat_gt ((B - F J) / δ)
  obtain ⟨j, _, he⟩ := grow r
  linarith [(div_lt_iff₀ hδ).mp hr, hB j]

lemma window_sum {z x y : ℕ} (hzx : z ≤ x) (hxy : x ≤ y) :
    (∑ p ∈ (Ioc z x).filter Nat.Prime, log (p : ℝ) / p) +
    (∑ p ∈ z.primesLE, log (p : ℝ) / p) ≤
      ∑ p ∈ y.primesLE, log (p : ℝ) / p := by
  have sub : z.primesLE ⊆ x.primesLE := by
    intro p hp
    rw [Nat.mem_primesLE] at *
    exact ⟨hp.1.trans hzx, hp.2⟩
  have he : (Ioc z x).filter Nat.Prime = x.primesLE \ z.primesLE := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp, not_le]
    omega
  rw [he, sum_sdiff sub]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Nat.mem_primesLE] at *
    exact ⟨hp.1.trans hxy, hp.2⟩
  intro p hp _
  have h := (Nat.mem_primesLE.mp hp).2.one_lt
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.le)) (by positivity)

/-- For every positive error there are arbitrarily late admissible
scales. No prime number theorem or asymptotic for prime sums is used. -/
lemma cofinal_weights (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ J,
      let z : ℕ := 2^(2*j)
      1 < z ∧ (∑ p ∈ (Ioc z (2*z^2)).filter Nat.Prime,
        log (p : ℝ) / p / log z) ≤ 1 + ε := by
  let Z := fun i : ℕ => (2:ℕ)^(2*i)
  let D := fun n : ℕ => ∑ p ∈ n.primesLE, log (p : ℝ) / p
  let F := fun i : ℕ => D (Z i) - log (Z i)
  have hF (i : ℕ) : F i ≤ log 4 := by
    have hz : 0 < Z i := pow_pos (by decide) _
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact weight_bound hz)
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  obtain ⟨j, hj, hs⟩ := slow_step F hF hlog (max J (K+1))
  have hlarge : 2 < (j : ℝ) * ε := by
    apply (div_lt_iff₀ hε).mp
    exact hK.trans_le (by exact_mod_cast (show K ≤ j by omega))
  have hz : 1 < Z j := one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega : 2*j ≠ 0)
  have he : Z (2*j+1) = 4 * (Z j)^2 := by
    unfold Z
    rw [show 2*(2*j+1) = 2 + 2*j*2 by omega, pow_add, pow_mul]
    rfl
  have hw := window_sum (z := Z j) (x := 2*(Z j)^2) (y := Z (2*j+1))
    (by nlinarith) (by rw [he]; omega)
  have hform (i : ℕ) : log (Z i) = 2*(i:ℝ)*log 2 := by
    unfold Z
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  refine ⟨j, by omega, hz, ?_⟩
  change (∑ p ∈ (Ioc (Z j) (2*(Z j)^2)).filter Nat.Prime,
      log (p : ℝ) / p / log (Z j)) ≤ 1 + ε
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast hz : 1 < (Z j : ℝ)))).mpr
  unfold F D at hs
  rw [hform, hform] at hs
  rw [hform]
  push_cast at hs
  linarith [mul_lt_mul_of_pos_right hlarge hlog]


/-- Allocate each survivor to a single covering prime. Neither
pairwise disjointness nor the congruences cost any of the mass. -/
lemma allocate (S P : Finset ℕ) (a : ℕ → ℕ)
    (h : ∀ m ∈ S, ∃ p ∈ P, m ≡ a p [MOD p]) :
    ∃ T : ℕ → Finset ℕ,
      (∀ p ∈ P, T p ⊆ S ∧ ∀ m ∈ T p, m ≡ a p [MOD p]) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (T p) (T q)) ∧
      ∑ p ∈ P, (T p).card = S.card := by
  classical
  choose! f hf using h
  let T := fun p => S.filter fun m => f m = p
  refine ⟨T, ?_, ?_, ?_⟩
  · intro p _
    refine ⟨filter_subset _ _, ?_⟩
    intro m hm
    obtain ⟨hs, he⟩ := mem_filter.mp hm
    rw [← he]
    exact (hf m hs).2
  · intro p _ q _ hne
    apply disjoint_left.mpr
    intro m hp hq
    exact hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  · have he : S.filter (fun m => f m ∈ P) = S := filter_true_of_mem fun m hm => (hf m hm).1
    exact (sum_card_fiberwise_eq_card_filter S P f).trans (congrArg card he)

/-- The inverse weight cannot exceed the largest allowed prime. -/
lemma weight_range {z x p : ℕ} (hz : 1 < z) (hp : p ∈ (Ioc z x).filter Nat.Prime) :
    let w := log (p : ℝ) / p / log z
    0 < w ∧ 1 / w ≤ x := by
  intro w
  obtain ⟨hzp, hpx⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have h1 : 1 < (z : ℝ) := by exact_mod_cast hz
  have h2 : (z : ℝ) < p := by exact_mod_cast hzp
  have lz := Real.log_pos h1
  have lp := Real.log_pos (h1.trans h2)
  have hpos : 0 < (p : ℝ) := by linarith
  have hw : 0 < w := by unfold w; positivity
  refine ⟨hw, le_trans ?_ (show (p : ℝ) ≤ x by exact_mod_cast hpx)⟩
  rw [div_le_iff₀ hw]
  unfold w
  field_simp
  exact Real.log_le_log (by linarith) h2.le


/-- Complete a square for a single load d. A load at most K can
be discarded entirely. A larger one pays only for distinct pairs. -/
lemma single_load {w X : ℝ} (hw : 0 < w) (hx : 1 / w ≤ X)
    (A : ℝ) {K : ℕ} (hk : 0 < K) (d : ℕ) :
    2*A*d ≤ A^2*w + K*X*d +
      (if K < d then (d:ℝ)*(d-1) / w else 0) := by
  have hsq : 2*A*d ≤ A^2*w + (d:ℝ)^2 / w := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hw]
    nlinarith [sq_nonneg (A*w-d)]
  have hdiag : (d:ℝ) / w ≤ X*d := by
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) d)
  have hX : 0 ≤ X := le_trans (by positivity) hx
  have hkd : (d:ℝ) / w ≤ K*X*d := hdiag.trans
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hX (by exact_mod_cast hk : (1:ℝ) ≤ K)) (by positivity))
  split_ifs with h
  · have he : (d:ℝ)^2 / w = (d:ℝ)*(d-1) / w + (d:ℝ)/w := by ring
    linarith
  · have hd : (d:ℝ) ≤ K := by exact_mod_cast le_of_not_gt h
    have he : (d:ℝ)^2 / w ≤ K*X*d := by
      calc
        _ = (d:ℝ)*(d/w) := by ring
        _ ≤ (K:ℝ)*(X*d) := mul_le_mul hd hdiag (by positivity) (by positivity)
        _ = _ := by ring
    linarith

lemma pair_lower {P : Finset ℕ} {w : ℕ → ℝ} {X A δ : ℝ} {K : ℕ} (hk : 0 < K)
    (hw : ∀ p ∈ P, 0 < w p ∧ 1 / w p ≤ X)
    (hbudget : ∑ p ∈ P, w p ≤ 1 + δ)
    (d : ℕ → ℕ) (hmass : ∑ p ∈ P, (d p : ℝ) = A) :
    (1-δ)*A^2 - K*X*A ≤
      ∑ p ∈ P.filter (fun p => K < d p), (d p : ℝ)*(d p - 1) / w p := by
  have h := sum_le_sum (s := P) (fun p hp =>
    single_load (hw p hp).1 (hw p hp).2 A hk (d p))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    hmass, ← sum_filter] at h
  linarith [mul_le_mul_of_nonneg_left hbudget (sq_nonneg A)]


lemma cover_of_le {x N : ℕ} (h : N ≤ Erdos687.Y x) :
    Green46.IsCoveredByResidues x N := by
  let U := {y : ℕ | Green46.IsCoveredByResidues x y}
  have hne : U.Nonempty := by
    refine ⟨0, fun _ => 0, ?_⟩
    intro m hm
    have := mem_Icc.mp hm
    omega
  have hb : BddAbove U :=
    ⟨primorial x, fun _ hy => (Erdos687.lt_primorial_of_isCoveredByResidues hy).le⟩
  obtain ⟨a, ha⟩ : Green46.IsCoveredByResidues x (Erdos687.Y x) := Nat.sSup_mem hne hb
  refine ⟨a, fun m hm => ha m ?_⟩
  exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans h⟩

/-- A cover forces disjoint large classes. The retained classes
need not cover S, and Q need not contain every available prime. -/
lemma concentration {z x N K : ℕ} {δ : ℝ} (hz : 1 < z) (hk : 0 < K)
    (hbudget : (∑ p ∈ (Ioc z x).filter Nat.Prime, log (p : ℝ) / p / log z) ≤ 1 + δ)
    (hc : N ≤ Erdos687.Y x) :
    ∃ a : ℕ → ℕ,
      let S := (Icc 1 N).filter fun m =>
        ∀ p ∈ z.primesLE, ¬ m ≡ a p [MOD p]
      ∃ (Q : Finset ℕ) (T : ℕ → Finset ℕ),
        Q ⊆ (Ioc z x).filter Nat.Prime ∧
        (∀ p ∈ Q, T p ⊆ S ∧ K < (T p).card ∧
          ∀ m ∈ T p, ∀ r ∈ T p, m ≡ r [MOD p]) ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (T p) (T q)) ∧
        (1-δ)*(S.card : ℝ)^2 - (K:ℝ)*x*S.card ≤
          ∑ p ∈ Q, ((T p).card : ℝ)*((T p).card - 1) /
            (log (p : ℝ) / p / log z) := by
  obtain ⟨a, ha⟩ := cover_of_le hc
  refine ⟨a, ?_⟩
  intro S
  let P := (Ioc z x).filter Nat.Prime
  have catchall (m : ℕ) (hm : m ∈ S) : ∃ p ∈ P, m ≡ a p [MOD p] := by
    obtain ⟨hI, hav⟩ := mem_filter.mp hm
    obtain ⟨p, hpx, hp, hres⟩ := ha m hI
    have hzp : z < p := by
      by_contra! h
      exact hav p (Nat.mem_primesLE.mpr ⟨h, hp⟩) hres
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzp, hpx⟩, hp⟩, hres⟩
  obtain ⟨T, ht, hd, hm⟩ := allocate S P a catchall
  let Q := P.filter fun p => K < (T p).card
  have hsub : Q ⊆ P := filter_subset _ _
  refine ⟨Q, T, hsub, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hS, hr⟩ := ht p (hsub hp)
    exact ⟨hS, (mem_filter.mp hp).2, fun m h r h' => (hr m h).trans (hr r h').symm⟩
  · exact fun p hp q hq => hd p (hsub hp) q (hsub hq)
  · have hmr : ∑ p ∈ P, ((T p).card : ℝ) = S.card := by exact_mod_cast hm
    exact pair_lower hk (fun p hp => weight_range hz hp) hbudget
      (fun p => (T p).card) hmr


/-- Lower sieve only to the cube root of the interval length.
The requested count grows faster than z^(5/2). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ j ≥ J, ∀ a : ℕ → ℕ,
    let z : ℕ := 2^(2*j)
    let S := (Icc 1 (z^3)).filter fun m =>
      ∀ p ∈ z.primesLE, ¬ m ≡ a p [MOD p]
    (↑(2^j : ℕ) : ℝ) * ↑(2*z^2 : ℕ) < η * S.card

/-- A uniform saving in a weighted pair count. Only disjoint sets
of more than √z points from one progression per prime are tested.
The sets are arbitrary subsets and need not cover the survivors. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ a : ℕ → ℕ,
    let z : ℕ := 2^(2*j)
    let S := (Icc 1 (z^3)).filter fun m =>
      ∀ p ∈ z.primesLE, ¬ m ≡ a p [MOD p]
    ∀ (Q : Finset ℕ) (T : ℕ → Finset ℕ),
      Q ⊆ (Ioc z (2*z^2)).filter Nat.Prime →
      (∀ p ∈ Q, T p ⊆ S ∧ 2^j < (T p).card ∧
        ∀ m ∈ T p, ∀ r ∈ T p, m ≡ r [MOD p]) →
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (T p) (T q)) →
      (∑ p ∈ Q, ((T p).card : ℝ)*((T p).card - 1) /
        (log (p : ℝ) / p / log z)) ≤ (1-ε)*(S.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1.H2 := by
  intro sieve pairs J _
  obtain ⟨ε, hε, J₂, h₂⟩ := pairs
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨J₁, h₁⟩ := sieve (ε/2) hhalf
  obtain ⟨j, hj, hz, hbudget⟩ := cofinal_weights (max J (max J₁ J₂)) hhalf
  let z : ℕ := 2^(2*j)
  have hx : 2 * 2^(4*j) = 2*z^2 := by
    unfold z
    rw [← pow_mul, show 2*j*2 = 4*j by omega]
  have hN : 2^(6*j) = z^3 := by
    unfold z
    rw [← pow_mul, show 2*j*3 = 6*j by omega]
  refine ⟨j, by omega, ?_⟩
  rw [hx, hN]
  by_contra! hc
  obtain ⟨a, Q, T, hQ, hT, hd, hlow⟩ :=
    concentration hz (by positivity : 0 < (2:ℕ)^j) hbudget hc
  let S := (Icc 1 (z^3)).filter fun m =>
    ∀ p ∈ z.primesLE, ¬ m ≡ a p [MOD p]
  have hsize : (↑(2^j : ℕ) : ℝ) * ↑(2*z^2 : ℕ) < ε/2 * S.card :=
    h₁ j (by omega) a
  have hpos : 0 < (S.card : ℝ) := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) hsize) hhalf.le
  have hup := h₂ j (by omega) a Q T hQ hT hd
  have himp : (1-ε/2)*(S.card : ℝ)^2 - (↑(2^j : ℕ) : ℝ) * ↑(2*z^2 : ℕ) * S.card ≤
      (1-ε)*(S.card : ℝ)^2 := hlow.trans hup
  linarith [mul_lt_mul_of_pos_right hsize hpos]

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1
