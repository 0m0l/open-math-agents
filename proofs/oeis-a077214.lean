import OMAStatements.S_oeis_a077214

/-!
# Unbounded consecutive differences in OEIS A077214

We prove unconditionally that the sequence A077214 (`a(0) = 1`, with `a(n + 1)` the least integer
`y > a(n)` coprime to `a(n)` and having a different prime signature from `a(n)`) has unbounded
first differences `a(n + 1) - a(n)`, resolving the conjecture of Franklin T. Adams-Watters (2006).

The proof has three self-contained elementary components:

1. **Trajectory funnel** (`funnel_gap`): if `x ≥ M' + 2` satisfies
   - `gcd(x, x + k) > 1` for all `2 ≤ k ≤ M'`,
   - `primeSignature (x + 1) = primeSignature x`, and
   - `primeSignature (x - l + 1) ≠ primeSignature (x - l)` for all `1 ≤ l ≤ M'`,
   then the sequence cannot have all gaps `≤ M'`: once it enters `[x - M', x - 1]`, each step is
   forced to advance by `+1` until reaching `x`, from which `nextTerm x > x + M'`.

2. **Compensated Heath-Brown / Schlage-Puchta linear forms** (`algebraic_setup`): for
   `K = 2 ^ 17 = 131072` and any target `M`, we construct an exponent tuple `expA : Fin K → ℕ` with
   the two-value prime-power valuation property on differences `S ^ c - P ^ c` (where `P` is the
   primorial up to `M'` and `S` is a product of equally many large distinct primes), factor out the
   active divisor products via the Chinese Remainder Theorem, insert matching compensating prime
   powers for inactive indices, and enforce distinct high-multiplicity prime factors across the
   `M'` predecessors `x - l` (`1 ≤ l ≤ M'`). This reduces the existence of a funnel point `x` to
   finding `t ≥ 1` where two of `K` admissible linear forms are squarefree with the same number of
   prime factors while finitely many auxiliary linear forms avoid high prime powers.

3. **Elementary multi-dimensional Selberg sieve** (`selberg_equal_omega`): using only Chebyshev-type
   prime sum estimates, exact diagonalization of the `K`-dimensional Selberg quadratic form, and
   coprime divisor-sum asymptotics, we establish a positive-weight set of squarefree tuples free of
   high-power funnel divisors with bounded average `∑_k ω(A_k t + B_k)`, and apply the pigeonhole
   principle across `K = 131072` indices to obtain `i ≠ j` with equal `ω`.
-/

namespace OeisA077214Proof

open scoped BigOperators
open Finset

lemma prod_dvd_of_nat_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hcop : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [prod_insert has]
    have hca : Nat.Coprime (f a) (∏ i ∈ s, f i) := Nat.Coprime.prod_right fun i hi =>
      hcop (mem_insert_self a s) (mem_insert_of_mem hi) (fun h => has (h ▸ hi))
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s))
      (ih (hcop.mono fun _ hx => mem_insert_of_mem hx) fun i hi => hdvd i (mem_insert_of_mem hi))

/-! ### Part 1: Trajectory Funnel, Prime Signatures, and Algebraic Reduction -/

open OMA.S_oeis_a077214

lemma primeSignature_prime {p : ℕ} (hp : p.Prime) :
    primeSignature p = {1} := by
  simp [primeSignature, hp.primeFactors, hp.factorization]

lemma primeSignature_prime_sq {p : ℕ} (hp : p.Prime) :
    primeSignature (p ^ 2) = {2} := by
  simp [primeSignature, Nat.primeFactors_pow_succ, hp.primeFactors, hp.factorization_pow]

lemma nextTerm_set_nonempty {x : ℕ} (hx : 1 ≤ x) :
    { y : ℕ | x < y ∧ Nat.Coprime x y ∧ primeSignature y ≠ primeSignature x }.Nonempty := by
  obtain ⟨p, hpx, hp⟩ := Nat.exists_infinite_primes (x + 1)
  have hlt : x < p := by omega
  have hcop : Nat.Coprime x p :=
    (hp.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hx hd) (by omega)).symm
  by_cases hs : primeSignature p ≠ primeSignature x
  · exact ⟨p, hlt, hcop, hs⟩
  · push Not at hs
    refine ⟨p ^ 2, lt_trans hlt (by nlinarith [hp.two_le]), hcop.pow_right 2, ?_⟩
    rw [← hs, primeSignature_prime hp, primeSignature_prime_sq hp]
    decide

lemma lt_nextTerm {x : ℕ} (hx : 1 ≤ x) : x < nextTerm x :=
  (Nat.sInf_mem (nextTerm_set_nonempty hx)).1

lemma nextTerm_eq_succ {x : ℕ} (hx : 1 ≤ x) (hs : primeSignature (x + 1) ≠ primeSignature x) :
    nextTerm x = x + 1 := by
  have hmem : x + 1 ∈ { y : ℕ | x < y ∧ Nat.Coprime x y ∧ primeSignature y ≠ primeSignature x } :=
    ⟨Nat.lt_succ_self x, by simp, hs⟩
  exact le_antisymm (Nat.sInf_le hmem) (lt_nextTerm hx)

lemma a_succ (n : ℕ) : a (n + 1) = nextTerm (a n) := by
  simp [a, Function.iterate_succ_apply']

lemma a_pos : ∀ n : ℕ, 1 ≤ a n
  | 0 => le_rfl
  | n + 1 => by rw [a_succ]; exact (a_pos n).trans (lt_nextTerm (a_pos n)).le

lemma a_strictMono : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => by rw [a_succ]; exact lt_nextTerm (a_pos n)

/-- Trajectory funnel: if `x` has no admissible successor in `[x+1, x+M]` and every
`y ∈ [x-M, x-1]` satisfies `primeSignature (y+1) ≠ primeSignature y`, then some gap exceeds `M`. -/
lemma funnel_gap {M x : ℕ} (_hM : 1 ≤ M) (_hx : M + 2 ≤ x)
    (hA : ∀ k : ℕ, 2 ≤ k → k ≤ M → ¬ Nat.Coprime x (x + k))
    (hB : primeSignature (x + 1) = primeSignature x)
    (hC : ∀ l : ℕ, 1 ≤ l → l ≤ M → primeSignature (x - l + 1) ≠ primeSignature (x - l)) :
    ∃ n : ℕ, M < a (n + 1) - a n := by
  by_contra hbdd
  push Not at hbdd
  have hex : ∃ n : ℕ, x ≤ a n := ⟨x, (a_strictMono.id_le x)⟩
  set n₀ : ℕ := Nat.find hex
  have hn₀_ge : x ≤ a n₀ := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have : n₀ = 0 := by omega
    rw [this] at hn₀_ge
    change x ≤ 1 at hn₀_ge
    omega
  set m : ℕ := n₀ - 1
  have hm_succ : m + 1 = n₀ := by omega
  have hm_lt : a m < x := by
    by_contra hge; push Not at hge
    exact absurd (Nat.find_min' hex hge) (by omega)
  have hm_gap : a (m + 1) - a m ≤ M := hbdd m
  rw [hm_succ] at hm_gap
  set l₀ : ℕ := x - a m
  have hl₀_pos : 1 ≤ l₀ := by omega
  have hl₀_le : l₀ ≤ M := by omega
  have ham_eq : a m = x - l₀ := by omega
  have hwalk : ∀ j : ℕ, j ≤ l₀ → a (m + j) = x - (l₀ - j) := by
    intro j hj
    induction j with
    | zero => simpa using ham_eq
    | succ j ih =>
      rw [← add_assoc, a_succ, ih (by omega)]
      set r := l₀ - j
      have hr1 : 1 ≤ r := by omega
      have hrM : r ≤ M := by omega
      rw [nextTerm_eq_succ (by omega) (hC r hr1 hrM)]
      omega
  have hhit : a (m + l₀) = x := by simpa using hwalk l₀ le_rfl
  have hnext_mem : nextTerm x ∈
      { y : ℕ | x < y ∧ Nat.Coprime x y ∧ primeSignature y ≠ primeSignature x } :=
    Nat.sInf_mem (nextTerm_set_nonempty (by omega))
  rcases hnext_mem with ⟨hxy, hxcop, hxsig⟩
  have hbig : x + M < nextTerm x := by
    by_contra hle; push Not at hle
    set k := nextTerm x - x
    have hk_eq : nextTerm x = x + k := by omega
    by_cases hk1 : k = 1
    · rw [hk_eq, hk1] at hxsig
      exact hxsig hB
    · rw [hk_eq] at hxcop
      exact hA k (by omega) (by omega) hxcop
  have hgap : M < a (m + l₀ + 1) - a (m + l₀) := by rw [a_succ, hhit]; omega
  exact absurd (hbdd (m + l₀)) (by omega)

lemma primeSignature_mul_of_coprime {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hcop : Nat.Coprime u v) :
    primeSignature (u * v) = primeSignature u + primeSignature v := by
  have hdisj : Disjoint u.primeFactors v.primeFactors := hcop.disjoint_primeFactors
  simp only [primeSignature, hcop.primeFactors_mul]
  rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add, Nat.factorization_mul hu hv]
  congr 1
  · apply Multiset.map_congr rfl; intro p hp
    have hnp : p ∉ v.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hv0 : v.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      rcases Nat.mem_primeFactors.mp hp with ⟨hpp, _, _⟩
      right; left; intro hdv
      exact hnp (Nat.mem_primeFactors.mpr ⟨hpp, hdv, hv⟩)
    simp [hv0]
  · apply Multiset.map_congr rfl; intro p hp
    have hnp : p ∉ u.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hu0 : u.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      rcases Nat.mem_primeFactors.mp hp with ⟨hpp, _, _⟩
      right; left; intro hdu
      exact hnp (Nat.mem_primeFactors.mpr ⟨hpp, hdu, hu⟩)
    simp [hu0]

lemma primeSignature_pow_of_squarefree {u c : ℕ} (hsq : Squarefree u) (_hc : 1 ≤ c) :
    primeSignature (u ^ c) = Multiset.replicate u.primeFactors.card c := by
  have hu : u ≠ 0 := hsq.ne_zero
  have hc0 : c ≠ 0 := by omega
  simp only [primeSignature, Nat.primeFactors_pow u hc0, Nat.factorization_pow]
  have h1 : ∀ p ∈ u.primeFactors.val, (c • u.factorization) p = c := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hdu, _⟩
    have hge : 1 ≤ u.factorization p := hpp.factorization_pos_of_dvd hu hdu
    simp only [Finsupp.smul_apply, smul_eq_mul]
    have hnd : ¬ p ^ 2 ∣ u := fun h2 =>
      hpp.not_isUnit (hsq p (by simpa [sq] using h2))
    have hlt2 : u.factorization p < 2 := by
      by_contra h2; push Not at h2
      exact hnd (Nat.ordProj_dvd u p |> (pow_dvd_pow p h2).trans)
    have heq1 : u.factorization p = 1 := by omega
    rw [heq1, mul_one]
  rw [Multiset.map_congr rfl h1, Multiset.map_const']; rfl

lemma primeSignature_of_squarefree {u : ℕ} (hsq : Squarefree u) :
    primeSignature u = Multiset.replicate u.primeFactors.card 1 := by
  simpa using primeSignature_pow_of_squarefree hsq le_rfl

lemma primeSignature_prod_prime_pow {ι : Type*} (s : Finset ι) (p : ι → ℕ) (e : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p ↑s) (he : ∀ i ∈ s, 1 ≤ e i) :
    primeSignature (∏ i ∈ s, p i ^ e i) = s.val.map e := by
  induction s using Finset.cons_induction with
  | empty => simp [primeSignature]
  | cons a s has ih =>
    have hpa : (p a).Prime := hp a (mem_cons_self a s)
    have hea : 1 ≤ e a := he a (mem_cons_self a s)
    have hps : ∀ i ∈ s, (p i).Prime := fun i hi => hp i (mem_cons.mpr (Or.inr hi))
    have hes : ∀ i ∈ s, 1 ≤ e i := fun i hi => he i (mem_cons.mpr (Or.inr hi))
    have hinjs : Set.InjOn p ↑s := hinj.mono (by intro x hx; exact mem_cons.mpr (Or.inr hx))
    have hcop : Nat.Coprime (p a ^ e a) (∏ i ∈ s, p i ^ e i) := by
      apply Nat.Coprime.prod_right; intro i hi
      apply Nat.Coprime.pow
      exact (hpa.coprime_iff_not_dvd).mpr fun hd => by
        have heq := ((hps i hi).dvd_iff_eq hpa.ne_one).mp hd
        have : a = i := hinj (mem_cons_self a s) (mem_cons.mpr (Or.inr hi)) heq.symm
        exact has (this.symm ▸ hi)
    rw [prod_cons, primeSignature_mul_of_coprime (pow_ne_zero _ hpa.ne_zero)
      (prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hps i hi).ne_zero) hcop,
      ih hps hinjs hes]
    have hsingle : primeSignature (p a ^ e a) = {e a} := by
      simpa [hpa.primeFactors] using primeSignature_pow_of_squarefree hpa.squarefree hea
    rw [hsingle, cons_val, Multiset.map_cons, Multiset.singleton_add]

/-! ### Simultaneous CRT helper -/

lemma exists_crt_finset {ι : Type*} (s : Finset ι) (m r : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcop : (s : Set ι).Pairwise fun i j => Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i ∈ s, x ≡ r i [MOD m i] := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s has ih =>
    have hms : ∀ i ∈ s, 0 < m i := fun i hi => hm i (mem_cons.mpr (Or.inr hi))
    have hcops : (s : Set ι).Pairwise fun i j => Nat.Coprime (m i) (m j) :=
      hcop.mono (by intro x hx; exact mem_cons.mpr (Or.inr hx))
    obtain ⟨x₀, hx₀⟩ := ih hms hcops
    have hcop_prod : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (mem_cons_self a s) (mem_cons.mpr (Or.inr hi)) (fun h => has (h ▸ hi))
    let sol := Nat.chineseRemainder hcop_prod (r a) x₀
    refine ⟨sol.val, fun i hi => ?_⟩
    rcases mem_cons.mp hi with rfl | his
    · exact sol.property.1
    · exact (sol.property.2.of_dvd (dvd_prod_of_mem m his)).trans (hx₀ i his)

/-! ### Exponent tuple with ultrametric-compatible differences -/

lemma exists_good_exponents : ∀ K : ℕ, ∃ a : Fin K → ℕ,
    StrictMono a ∧
    ∀ (q f : ℕ), q.Prime →
      ∀ i j i' j' : Fin K, i < j → i' < j' →
        q ^ f ∣ (a j - a i) → q ^ f ∣ (a j' - a i') →
        q ^ f ∣ Int.natAbs ((a j : ℤ) - a j')
  | 0 => ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ _ _ i => Fin.elim0 i⟩
  | 1 => ⟨fun _ => 0, fun i j h => by omega, fun _ _ _ i j _ _ h => by omega⟩
  | K + 2 => by
    obtain ⟨a₀, hmono₀, hgood₀⟩ := exists_good_exponents (K + 1)
    let M := K + 1
    let pairs : Finset (Fin M × Fin M) := univ.filter fun p => p.1 < p.2
    let Q : ℕ := pairs.lcm fun p => a₀ p.2 - a₀ p.1
    have hQ_pos : 0 < Q := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨⟨i, j⟩, hij, hsub⟩
      simp only [pairs, mem_filter, mem_univ, true_and] at hij
      exact Nat.sub_ne_zero_of_lt (hmono₀ hij) hsub
    have hex_pair : ∀ q ∈ Q.primeFactors,
        ∃ p ∈ pairs, q ^ Q.factorization q ∣ (a₀ p.2 - a₀ p.1) := by
      intro q hq
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hqe : 1 ≤ Q.factorization q :=
        hqp.factorization_pos_of_dvd hQ_pos.ne' (Nat.mem_primeFactors.mp hq).2.1
      by_contra hall; push Not at hall
      have hdvd : Q ∣ Q / q := by
        apply Finset.lcm_dvd; intro p hp
        have hdp : a₀ p.2 - a₀ p.1 ∣ Q := Finset.dvd_lcm hp
        have hpos_p : a₀ p.2 - a₀ p.1 ≠ 0 := by
          exact Nat.sub_ne_zero_of_lt (hmono₀ (mem_filter.mp hp).2)
        rw [← Nat.factorization_le_iff_dvd hpos_p (Nat.div_pos
          (Nat.le_of_dvd hQ_pos (Nat.mem_primeFactors.mp hq).2.1) hqp.pos).ne']
        intro r
        by_cases hrq : r = q
        · subst hrq
          have hlt : (a₀ p.2 - a₀ p.1).factorization r < Q.factorization r := by
            by_contra hge; push Not at hge
            exact hall p hp ((pow_dvd_pow r hge).trans (Nat.ordProj_dvd _ r))
          have hdiv_f : (Q / r).factorization r = Q.factorization r - 1 := by
            have hd := (Nat.mem_primeFactors.mp hq).2.1
            rcases hd with ⟨k, hk⟩
            have hk0 : k ≠ 0 := fun h => by simp [h] at hk; omega
            rw [hk, Nat.mul_div_cancel_left k hqp.pos, Nat.factorization_mul hqp.ne_zero hk0]
            simp [hqp.factorization]
          rw [hdiv_f]; omega
        · have hd := (Nat.mem_primeFactors.mp hq).2.1
          have hdiv_f : (Q / q).factorization r = Q.factorization r := by
            rcases hd with ⟨k, hk⟩
            have hk0 : k ≠ 0 := fun h => by simp [h] at hk; omega
            rw [hk, Nat.mul_div_cancel_left k hqp.pos, Nat.factorization_mul hqp.ne_zero hk0]
            simp [hqp.factorization, hrq]
          rw [hdiv_f]
          exact (Nat.factorization_le_iff_dvd hpos_p hQ_pos.ne').mpr hdp r
      have hle := Nat.le_of_dvd (Nat.div_pos
        (Nat.le_of_dvd hQ_pos (Nat.mem_primeFactors.mp hq).2.1) hqp.pos) hdvd
      exact absurd hle (not_le.mpr (Nat.div_lt_self hQ_pos hqp.one_lt))
    let pickJ : ℕ → ℕ := fun q =>
      if hq : q ∈ Q.primeFactors then a₀ (Classical.choose (hex_pair q hq)).2 else 0
    have hcop_pf : (Q.primeFactors : Set ℕ).Pairwise
        fun q₁ q₂ => Nat.Coprime (q₁ ^ Q.factorization q₁) (q₂ ^ Q.factorization q₂) := by
      intro q₁ hq₁ q₂ hq₂ hne
      have hp₁ := (Nat.mem_primeFactors.mp hq₁).1
      have hp₂ := (Nat.mem_primeFactors.mp hq₂).1
      exact ((hp₁.coprime_iff_not_dvd.mpr fun hd =>
        hne ((hp₂.dvd_iff_eq hp₁.ne_one).mp hd).symm).pow _ _)
    obtain ⟨x₀, hx₀⟩ := exists_crt_finset Q.primeFactors
      (fun q => q ^ Q.factorization q) pickJ
      (fun q hq => pow_pos (Nat.mem_primeFactors.mp hq).1.pos _) hcop_pf
    set Pmod : ℕ := ∏ q ∈ Q.primeFactors, q ^ Q.factorization q
    have hPmod_pos : 0 < Pmod :=
      prod_pos fun q hq => pow_pos (Nat.mem_primeFactors.mp hq).1.pos _
    set lastVal : ℕ := x₀ + Pmod * (a₀ ⟨K, by omega⟩ + 1)
    have hlast_gt : a₀ ⟨K, by omega⟩ < lastVal := by
      have : a₀ ⟨K, by omega⟩ + 1 ≤ Pmod * (a₀ ⟨K, by omega⟩ + 1) :=
        Nat.le_mul_of_pos_left _ hPmod_pos
      omega
    have hlast_mod : ∀ q ∈ Q.primeFactors,
        q ^ Q.factorization q ∣ Int.natAbs ((lastVal : ℤ) - pickJ q) := by
      intro q hq
      have h1 : lastVal ≡ x₀ [MOD q ^ Q.factorization q] := by
        have hd : q ^ Q.factorization q ∣ Pmod := dvd_prod_of_mem _ hq
        rcases hd with ⟨t, ht⟩
        exact Nat.modEq_iff_dvd.mpr ⟨-(t * (a₀ ⟨K, by omega⟩ + 1) : ℤ),
          by dsimp only [lastVal]; rw [ht]; push_cast; ring⟩
      have h2 : lastVal ≡ pickJ q [MOD q ^ Q.factorization q] := h1.trans (hx₀ q hq)
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]
      simpa using h2.symm.dvd
    let aNew : Fin (K + 2) → ℕ := Fin.lastCases lastVal a₀
    have hmono : StrictMono aNew := by
      intro i j hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [aNew, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hmono₀.monotone (Fin.le_last i')).trans_lt hlast_gt
        | cast j' =>
          simp only [aNew, Fin.lastCases_castSucc]
          exact hmono₀ (Fin.castSucc_lt_castSucc_iff.mp hij)
    refine ⟨aNew, hmono, ?_⟩
    intro q f hqp i j i' j' hij hij' hdf hdf'
    cases f with
    | zero => simp
    | succ f =>
      have hhelper : ∀ (u v : Fin M) (w : Fin M), u < v →
          q ^ (f + 1) ∣ (a₀ v - a₀ u) → q ^ (f + 1) ∣ (lastVal - a₀ w) →
          q ^ (f + 1) ∣ Int.natAbs ((a₀ v : ℤ) - lastVal) := by
        intro u v w huv hduv _
        have hmem_p : (u, v) ∈ pairs := mem_filter.mpr ⟨mem_univ _, huv⟩
        have hdQ : q ^ (f + 1) ∣ Q := hduv.trans (Finset.dvd_lcm hmem_p)
        have hqQ : q ∈ Q.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqp, (dvd_pow_self q (by omega)).trans hdQ, hQ_pos.ne'⟩
        have hfle : f + 1 ≤ Q.factorization q :=
          (hqp.pow_dvd_iff_le_factorization hQ_pos.ne').mp hdQ
        have hspec := Classical.choose_spec (hex_pair q hqQ)
        set p₀ := Classical.choose (hex_pair q hqQ)
        have hdp₀ : q ^ (f + 1) ∣ (a₀ p₀.2 - a₀ p₀.1) :=
          (pow_dvd_pow q hfle).trans hspec.2
        have h1 : q ^ (f + 1) ∣ Int.natAbs ((a₀ v : ℤ) - a₀ p₀.2) :=
          hgood₀ q (f + 1) hqp u v p₀.1 p₀.2 huv (mem_filter.mp hspec.1).2 hduv hdp₀
        have h2 : q ^ (f + 1) ∣ Int.natAbs ((lastVal : ℤ) - a₀ p₀.2) := by
          have := (pow_dvd_pow q hfle).trans (hlast_mod q hqQ)
          dsimp only [pickJ, p₀] at this ⊢; rwa [dif_pos hqQ] at this
        rw [← Int.natCast_dvd_natCast] at h1 h2 ⊢
        rw [Int.natCast_natAbs, dvd_abs] at h1 h2 ⊢
        have : (a₀ v : ℤ) - lastVal = ((a₀ v : ℤ) - a₀ p₀.2) - ((lastVal : ℤ) - a₀ p₀.2) := by
          ring
        rw [this]; exact dvd_sub h1 h2
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
      | cast u =>
        induction i' using Fin.lastCases with
        | last => exact absurd hij' (not_lt_of_ge (Fin.le_last j'))
        | cast u' =>
          induction j using Fin.lastCases with
          | last =>
            induction j' using Fin.lastCases with
            | last => simp
            | cast j'₀ =>
              simp only [aNew, Fin.lastCases_last, Fin.lastCases_castSucc] at hdf hdf' ⊢
              have h := hhelper u' j'₀ u (Fin.castSucc_lt_castSucc_iff.mp hij') hdf' hdf
              rwa [show Int.natAbs ((lastVal : ℤ) - a₀ j'₀) =
                Int.natAbs ((a₀ j'₀ : ℤ) - lastVal) by rw [← Int.natAbs_neg]; congr 1; ring]
          | cast j₀ =>
            induction j' using Fin.lastCases with
            | last =>
              simp only [aNew, Fin.lastCases_last, Fin.lastCases_castSucc] at hdf hdf' ⊢
              exact hhelper u j₀ u' (Fin.castSucc_lt_castSucc_iff.mp hij) hdf hdf'
            | cast j'₀ =>
              simp only [aNew, Fin.lastCases_castSucc] at hdf hdf' ⊢
              exact hgood₀ q (f + 1) hqp u j₀ u' j'₀
                (Fin.castSucc_lt_castSucc_iff.mp hij) (Fin.castSucc_lt_castSucc_iff.mp hij')
                hdf hdf'

/-! ### Two-value valuation lemma for `S^c - P^c` and fresh primes -/

lemma sub_pow_factorization_eq {P S M' c₁ c₂ q : ℕ}
    (hP : 1 ≤ P) (hPS : P < S) (hcop : Nat.Coprime P S)
    (hprimeP : ∀ r : ℕ, r ≤ M' → r.Prime → r ∣ P)
    (hc₁ : 1 ≤ c₁) (hc₁M : c₁ ≤ M') (hc₂ : 1 ≤ c₂) (hc₂M : c₂ ≤ M')
    (hq : q.Prime) (hd₁ : q ∣ S ^ c₁ - P ^ c₁) (hd₂ : q ∣ S ^ c₂ - P ^ c₂) :
    (S ^ c₁ - P ^ c₁).factorization q = (S ^ c₂ - P ^ c₂).factorization q := by
  have hqP : ¬ q ∣ P := by
    intro h
    have h1 : q ∣ P ^ c₁ := dvd_pow h (by omega)
    have hle : P ^ c₁ ≤ S ^ c₁ := Nat.pow_le_pow_left hPS.le c₁
    have h2 : q ∣ S ^ c₁ := by
      have := Nat.dvd_add hd₁ h1
      rwa [Nat.sub_add_cancel hle] at this
    exact hq.not_dvd_one (Nat.dvd_gcd h (hq.dvd_of_dvd_pow h2) |> fun hg =>
      by rwa [hcop.gcd_eq_one] at hg)
  have hqM : M' < q := by
    by_contra hle; push Not at hle
    exact hqP (hprimeP q hle hq)
  set g : ℕ := Nat.gcd c₁ c₂
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left c₂ (by omega)
  have hmod_pow : ∀ c : ℕ, q ∣ S ^ c - P ^ c → (S : ZMod q) ^ c = (P : ZMod q) ^ c := by
    intro c hd
    have hle : P ^ c ≤ S ^ c := Nat.pow_le_pow_left hPS.le c
    have hz : ((S ^ c - P ^ c : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_eq_zero] at hz
    exact hz
  have : Fact q.Prime := ⟨hq⟩
  have hPz : (P : ZMod q) ≠ 0 := fun h => hqP ((ZMod.natCast_eq_zero_iff P q).mp h)
  set ζ : ZMod q := (S : ZMod q) * (P : ZMod q)⁻¹
  have hζ1 : ζ ^ c₁ = 1 := by
    simp only [ζ, mul_pow, inv_pow, hmod_pow c₁ hd₁]
    exact mul_inv_cancel₀ (pow_ne_zero c₁ hPz)
  have hζ2 : ζ ^ c₂ = 1 := by
    simp only [ζ, mul_pow, inv_pow, hmod_pow c₂ hd₂]
    exact mul_inv_cancel₀ (pow_ne_zero c₂ hPz)
  have hdg : q ∣ S ^ g - P ^ g := by
    have hog : orderOf ζ ∣ g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hζ1)
      (orderOf_dvd_of_pow_eq_one hζ2)
    have hζg : ζ ^ g = 1 := by
      rcases hog with ⟨t, ht⟩
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
    have hSg : (S : ZMod q) ^ g = (P : ZMod q) ^ g := by
      simp only [ζ, mul_pow, inv_pow] at hζg
      exact (mul_inv_eq_one₀ (pow_ne_zero g hPz)).mp hζg
    have hle : P ^ g ≤ S ^ g := Nat.pow_le_pow_left hPS.le g
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_eq_zero]
    exact hSg
  have hstep : ∀ c : ℕ, 1 ≤ c → c ≤ M' → g ∣ c →
      (S ^ c - P ^ c).factorization q = (S ^ g - P ^ g).factorization q := by
    intro c hc hcM hgc
    rcases hgc with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; omega
    have hkM : k ≤ M' := (Nat.le_mul_of_pos_left k hg_pos).trans hcM
    set A := S ^ g
    set B := P ^ g
    have hBA : B < A := Nat.pow_lt_pow_left hPS (by omega)
    let Qsum : ℕ := ∑ t ∈ range k, A ^ t * B ^ (k - 1 - t)
    have hfac : A ^ k - B ^ k = (A - B) * Qsum := by
      have hle1 : B ≤ A := hBA.le
      have hle2 : B ^ k ≤ A ^ k := Nat.pow_le_pow_left hle1 k
      have hz : (((A ^ k - B ^ k : ℕ) : ℤ)) = (((A - B) * Qsum : ℕ) : ℤ) := by
        simp only [Qsum, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_sum,
          Nat.cast_pow]
        rw [mul_comm]; exact (geom_sum₂_mul (A : ℤ) (B : ℤ) k).symm
      exact Int.ofNat.inj hz
    have hAB_ne : A - B ≠ 0 := Nat.sub_ne_zero_of_lt hBA
    have hQ_ne : Qsum ≠ 0 := by
      apply Nat.ne_zero_of_lt
      have h0 : 0 ∈ range k := mem_range.mpr (by omega)
      calc 0 < A ^ 0 * B ^ (k - 1 - 0) :=
            mul_pos (by simp) (pow_pos (Nat.pow_pos hP) _)
        _ ≤ Qsum := single_le_sum (f := fun t => A ^ t * B ^ (k - 1 - t)) (fun _ _ => Nat.zero_le _) h0
    have hqQ : ¬ q ∣ Qsum := by
      intro hdiv
      have hz : (Qsum : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      have hABz : (A : ZMod q) = (B : ZMod q) := by simpa [A, B] using hmod_pow g hdg
      simp only [Qsum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hABz] at hz
      have hsimp : ∑ t ∈ range k, (B : ZMod q) ^ t * (B : ZMod q) ^ (k - 1 - t) =
          (k : ZMod q) * (B : ZMod q) ^ (k - 1) := by
        calc ∑ t ∈ range k, (B : ZMod q) ^ t * (B : ZMod q) ^ (k - 1 - t)
            = ∑ _t ∈ range k, (B : ZMod q) ^ (k - 1) := by
              apply sum_congr rfl; intro t ht
              rw [← pow_add, Nat.add_sub_cancel' (by have := mem_range.mp ht; omega)]
          _ = (k : ZMod q) * (B : ZMod q) ^ (k - 1) := by simp
      rw [hsimp, mul_eq_zero] at hz
      rcases hz with hk0 | hB0
      · have hqk : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp hk0
        exact absurd (Nat.le_of_dvd (by omega) hqk) (by omega)
      · have hBz : (B : ZMod q) ≠ 0 := by
          simp only [B, Nat.cast_pow]; exact pow_ne_zero g hPz
        exact pow_ne_zero (k - 1) hBz hB0
    have hQ_f0 : Qsum.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hqQ
    calc (S ^ (g * k) - P ^ (g * k)).factorization q
        = (A ^ k - B ^ k).factorization q := by simp [A, B, pow_mul]
      _ = ((A - B) * Qsum).factorization q := by rw [hfac]
      _ = (A - B).factorization q + Qsum.factorization q := by
          rw [Nat.factorization_mul hAB_ne hQ_ne]; rfl
      _ = (S ^ g - P ^ g).factorization q := by simp [hQ_f0, A, B]
  rw [hstep c₁ hc₁ hc₁M (Nat.gcd_dvd_left c₁ c₂),
    hstep c₂ hc₂ hc₂M (Nat.gcd_dvd_right c₁ c₂)]

/-- Produce `n` distinct primes strictly greater than `bound`. -/
lemma exists_distinct_primes_gt (bound : ℕ) : ∀ (n : ℕ),
    ∃ p : Fin n → ℕ, (∀ i, bound < p i ∧ (p i).Prime) ∧ Function.Injective p
  | 0 => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1 => by
    obtain ⟨p₀, hp₀, hinj₀⟩ := exists_distinct_primes_gt bound n
    set B := max bound (univ.sup p₀)
    obtain ⟨q, hqB, hqp⟩ := Nat.exists_infinite_primes (B + 1)
    have hq_gt : bound < q := lt_of_le_of_lt (le_max_left bound (univ.sup p₀)) (Nat.lt_of_succ_le hqB)
    have hq_ne : ∀ i : Fin n, p₀ i ≠ q := by
      intro i
      have : p₀ i ≤ B := (le_sup (mem_univ i)).trans (le_max_right _ _)
      omega
    refine ⟨Fin.lastCases q p₀, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using And.intro hq_gt hqp
      | cast j => simpa using hp₀ j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact absurd hij.symm (hq_ne j')
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact absurd hij (hq_ne i')
        | cast j' =>
          simp only [Fin.lastCases_castSucc] at hij
          exact congr_arg Fin.castSucc (hinj₀ hij)

lemma exists_distinct_primes_fintype {α : Type*} [Fintype α] (bound : ℕ) :
    ∃ p : α → ℕ, (∀ x, bound < p x ∧ (p x).Prime) ∧ Function.Injective p := by
  let e := Fintype.equivFin α
  obtain ⟨p₀, hp₀, hinj₀⟩ := exists_distinct_primes_gt bound (Fintype.card α)
  exact ⟨p₀ ∘ e, fun x => hp₀ (e x), hinj₀.comp e.injective⟩

/-- Exact prime-power congruence helper: if `¬ p ∣ A`, find `x` with `p^e ∣ A*x + B`
and `¬ p^(e+1) ∣ A*x + B`. -/
lemma exists_exact_prime_pow_root {p A B e : ℕ} (hp : p.Prime) (hA : ¬ p ∣ A) :
    ∃ r : ℕ, ∀ x : ℕ, x ≡ r [MOD p ^ (e + 1)] →
      p ^ e ∣ A * x + B ∧ ¬ p ^ (e + 1) ∣ A * x + B := by
  have hcop : Nat.Coprime A (p ^ (e + 1)) := (hp.coprime_iff_not_dvd.mpr hA).symm.pow_right _
  have hu : IsUnit (A : ZMod (p ^ (e + 1))) := (ZMod.isUnit_iff_coprime A _).mpr hcop
  let target : ZMod (p ^ (e + 1)) := (p ^ e : ℕ) - (B : ZMod (p ^ (e + 1)))
  let rZ : ZMod (p ^ (e + 1)) := hu.unit⁻¹ * target
  have hpe_pos : 0 < p ^ (e + 1) := pow_pos hp.pos _
  have : NeZero (p ^ (e + 1)) := ⟨hpe_pos.ne'⟩
  refine ⟨rZ.val, fun x hx => ?_⟩
  have hxZ : (x : ZMod (p ^ (e + 1))) = rZ := by
    rw [← ZMod.natCast_zmod_val rZ]
    exact (ZMod.natCast_eq_natCast_iff x rZ.val _).mpr hx
  have hcalc : ((A * x + B : ℕ) : ZMod (p ^ (e + 1))) = (p ^ e : ℕ) := by
    push_cast
    rw [hxZ]
    have hmul : (A : ZMod (p ^ (e + 1))) * (↑(hu.unit⁻¹) * target) = target := by
      rw [← mul_assoc]
      change (↑hu.unit * ↑(hu.unit⁻¹)) * target = target
      rw [Units.mul_inv, one_mul]
    rw [hmul]
    simp [target]
  have hmod : A * x + B ≡ p ^ e [MOD p ^ (e + 1)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcalc
  constructor
  · have h1 : A * x + B ≡ p ^ e [MOD p ^ e] := hmod.of_dvd (pow_dvd_pow p (Nat.le_succ e))
    have h2 : (A * x + B) % p ^ e = p ^ e % p ^ e := h1
    rw [Nat.mod_self] at h2; exact Nat.dvd_of_mod_eq_zero h2
  · intro hd
    have h0 : p ^ e ≡ 0 [MOD p ^ (e + 1)] := hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    have hd' : p ^ (e + 1) ∣ p ^ e := Nat.dvd_of_mod_eq_zero h0
    exact absurd (Nat.le_of_dvd (pow_pos hp.pos e) hd')
      (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)))

/-- Linear form cross-determinant nonvanishing prevents common prime divisors. -/
lemma not_dvd_of_cross_det {p a₁ b₁ a₂ b₂ x : ℕ}
    (hd₁ : p ∣ a₁ * x + b₁)
    (hgt : Int.natAbs ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) < p)
    (hne : (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0) :
    ¬ p ∣ a₂ * x + b₂ := by
  intro hd₂
  have hz1 : (p : ℤ) ∣ (a₁ : ℤ) * x + b₁ := by exact_mod_cast hd₁
  have hz2 : (p : ℤ) ∣ (a₂ : ℤ) * x + b₂ := by exact_mod_cast hd₂
  have hcomb : (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ =
      (a₁ : ℤ) * ((a₂ : ℤ) * x + b₂) - (a₂ : ℤ) * ((a₁ : ℤ) * x + b₁) := by ring
  have hdz : (p : ℤ) ∣ (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ := by
    rw [hcomb]; exact dvd_sub (dvd_mul_of_dvd_right hz2 _) (dvd_mul_of_dvd_right hz1 _)
  have hdn : p ∣ Int.natAbs ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdz)
  have hpos : 0 < Int.natAbs ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) := Int.natAbs_pos.mpr hne
  exact absurd (Nat.le_of_dvd hpos hdn) (not_le.mpr hgt)

/-- Count of solutions in `range (q ^ E)` to `q ^ E ∣ C * t + d` when `0 < C < q ^ H` and `H ≤ E`. -/
lemma card_mod_prime_pow_le {q E H C d : ℕ} (hq : q.Prime) (hC : 0 < C)
    (hCH : C < q ^ H) (_hHE : H ≤ E) :
    ((range (q ^ E)).filter (fun t => q ^ E ∣ C * t + d)).card ≤ q ^ H := by
  set v := C.factorization q
  have hv_lt : v < H := by
    by_contra hge; push Not at hge
    have hd : q ^ H ∣ C := (pow_dvd_pow q hge).trans (Nat.ordProj_dvd C q)
    exact absurd (Nat.le_of_dvd hC hd) (not_le.mpr hCH)
  have hv_le : v ≤ E := by omega
  have hqv_dvd : q ^ v ∣ C := Nat.ordProj_dvd C q
  set C' := C / q ^ v
  have hC'_mul : C = q ^ v * C' := (Nat.mul_div_cancel' hqv_dvd).symm
  have hC'_cop : Nat.Coprime C' q := by
    refine Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr fun hd => ?_)
    have : q ^ (v + 1) ∣ C := by
      rcases hd with ⟨k, hk⟩
      exact ⟨k, by rw [hC'_mul, hk, pow_succ]; ring⟩
    have := (hq.pow_dvd_iff_le_factorization hC.ne').mp this
    omega
  by_cases hemp : ((range (q ^ E)).filter (fun t => q ^ E ∣ C * t + d)) = ∅
  · simp [hemp]
  · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have ht₀_dvd : q ^ E ∣ C * t₀ + d := (mem_filter.mp ht₀).2
    have hsub : (range (q ^ E)).filter (fun t => q ^ E ∣ C * t + d) ⊆
        (range (q ^ v)).image (fun m => (t₀ % q ^ (E - v)) + q ^ (E - v) * m) := by
      intro t ht
      have htl : t < q ^ E := mem_range.mp (mem_filter.mp ht).1
      have htd : q ^ E ∣ C * t + d := (mem_filter.mp ht).2
      have hdiff : (q ^ E : ℤ) ∣ (C : ℤ) * ((t : ℤ) - t₀) := by
        have h1 : (q ^ E : ℤ) ∣ (C * t + d : ℕ) := by exact_mod_cast htd
        have h2 : (q ^ E : ℤ) ∣ (C * t₀ + d : ℕ) := by exact_mod_cast ht₀_dvd
        have h3 := dvd_sub h1 h2
        rwa [show ((C * t + d : ℕ) : ℤ) - (C * t₀ + d : ℕ) = (C : ℤ) * ((t : ℤ) - t₀) by
          push_cast; ring] at h3
      have hdiff2 : ((q : ℤ) ^ (E - v)) ∣ (C' : ℤ) * ((t : ℤ) - t₀) := by
        have hE : (q : ℤ) ^ E = (q : ℤ) ^ v * (q : ℤ) ^ (E - v) := by
          rw [← pow_add, Nat.add_sub_cancel' hv_le]
        rw [hE, hC'_mul] at hdiff
        push_cast at hdiff
        rw [mul_assoc] at hdiff
        exact (mul_dvd_mul_iff_left (pow_ne_zero v (Nat.cast_ne_zero.mpr hq.ne_zero))).mp hdiff
      have hdiff3 : q ^ (E - v) ∣ Int.natAbs ((t : ℤ) - t₀) := by
        have hdn : q ^ (E - v) ∣ C' * Int.natAbs ((t : ℤ) - t₀) := by
          rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Int.natCast_natAbs]
          have h : ((q ^ (E - v) : ℕ) : ℤ) ∣ |(C' : ℤ) * ((t : ℤ) - t₀)| := by
            rw [dvd_abs]; simpa using hdiff2
          rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg C')] at h
        exact (hC'_cop.pow_right (E - v)).symm.dvd_of_dvd_mul_left hdn
      have hmod : t % q ^ (E - v) = t₀ % q ^ (E - v) := by
        change t ≡ t₀ [MOD q ^ (E - v)]
        rw [Nat.modEq_iff_dvd]
        have : (q ^ (E - v) : ℤ) ∣ Int.natAbs ((t : ℤ) - t₀) := by exact_mod_cast hdiff3
        rw [Int.natCast_natAbs, dvd_abs] at this
        have : (q ^ (E - v) : ℤ) ∣ -((t : ℤ) - t₀) := dvd_neg.mpr this
        simpa using this
      rw [mem_image]
      refine ⟨t / q ^ (E - v), mem_range.mpr ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (pow_pos hq.pos _), ← pow_add, Nat.add_sub_cancel' hv_le]
        exact htl
      · rw [← hmod, add_comm]; exact Nat.div_add_mod t (q ^ (E - v))
    calc ((range (q ^ E)).filter (fun t => q ^ E ∣ C * t + d)).card
        ≤ ((range (q ^ v)).image _).card := card_le_card hsub
      _ ≤ (range (q ^ v)).card := card_image_le
      _ = q ^ v := card_range _
      _ ≤ q ^ H := Nat.pow_le_pow_right hq.pos hv_lt.le


/-! ### Part 5: Algebraic Reduction to Squarefree Equal-ω Linear Forms -/

/-- Auxiliary: if `u, v ∈ (ZMod m)ˣ` satisfy `u ^ c₁ = 1` and `u ^ c₂ = 1`, and every prime power
dividing both `c₁` and `c₂` divides `|d₁ - d₂|`, then `u ^ d₁ = u ^ d₂`. -/
lemma units_pow_eq_of_common_prime_pow {m c₁ c₂ d₁ d₂ : ℕ} (u : (ZMod m)ˣ)
    (hc₁ : 1 ≤ c₁) (h1 : u ^ c₁ = 1) (h2 : u ^ c₂ = 1)
    (hdiv : ∀ q f : ℕ, q.Prime → q ^ f ∣ c₁ → q ^ f ∣ c₂ →
      q ^ f ∣ Int.natAbs ((d₁ : ℤ) - d₂)) :
    u ^ d₁ = u ^ d₂ := by
  set ord := orderOf u
  have ho1 : ord ∣ c₁ := orderOf_dvd_of_pow_eq_one h1
  have ho2 : ord ∣ c₂ := orderOf_dvd_of_pow_eq_one h2
  have ho_pos : 0 < ord := Nat.pos_of_dvd_of_pos ho1 hc₁
  have hod : ord ∣ Int.natAbs ((d₁ : ℤ) - d₂) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ho_pos.ne']
    rw [Finsupp.prod]
    apply prod_dvd_of_nat_coprime
    · intro q₁ hq₁ q₂ hq₂ hne
      have hp₁ := (Nat.mem_primeFactors.mp (Nat.support_factorization ord ▸ hq₁)).1
      have hp₂ := (Nat.mem_primeFactors.mp (Nat.support_factorization ord ▸ hq₂)).1
      exact ((hp₁.coprime_iff_not_dvd.mpr fun hd =>
        hne ((hp₂.dvd_iff_eq hp₁.ne_one).mp hd).symm).pow _ _)
    · intro q hq
      have hqp := (Nat.mem_primeFactors.mp (Nat.support_factorization ord ▸ hq)).1
      have hqo : q ^ ord.factorization q ∣ ord := Nat.ordProj_dvd ord q
      exact hdiv q (ord.factorization q) hqp (hqo.trans ho1) (hqo.trans ho2)
  have hcase : ∀ a b : ℕ, b ≤ a → ord ∣ Int.natAbs ((a : ℤ) - b) → u ^ a = u ^ b := by
    intro a b hba hdv
    have hsub : Int.natAbs ((a : ℤ) - b) = a - b := by
      rw [show (a : ℤ) - b = ((a - b : ℕ) : ℤ) by omega, Int.natAbs_natCast]
    rw [hsub] at hdv; rcases hdv with ⟨k, hk⟩
    rw [show a = b + ord * k by omega, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  rcases le_total d₂ d₁ with hle | hle
  · exact hcase d₁ d₂ hle hod
  · symm; refine hcase d₂ d₁ hle ?_
    rwa [show Int.natAbs ((d₂ : ℤ) - d₁) = Int.natAbs ((d₁ : ℤ) - d₂) by
      rw [← Int.natAbs_neg]; congr 1; ring]


/-- Common prime signature of the compensated middle factor `(D k / u) * Rcomp k`. -/
private lemma mid_primeSignature_eq {K : ℕ} (V u : ℕ) (hV_pos : 0 < V) (hu_pos : 0 < u)
    (active : ℕ → Fin K → Prop) [∀ q k, Decidable (active q k)]
    (D : Fin K → ℕ) (hD_def : ∀ k, D k = ∏ q ∈ V.primeFactors.filter (fun q => active q k),
      q ^ V.factorization q)
    (inactSet : Finset (Fin K × ℕ))
    (hinact_eq : inactSet = (univ ×ˢ V.primeFactors).filter (fun p => ¬ active p.2 p.1))
    (rComp : {p // p ∈ inactSet} → ℕ)
    (hrComp_prime : ∀ x, V < rComp x ∧ (rComp x).Prime)
    (hrComp_inj : Function.Injective rComp)
    (Rcomp : Fin K → ℕ)
    (hRcomp_def : ∀ k, Rcomp k = ∏ idx ∈ (univ : Finset {p // p ∈ inactSet}).filter
      (fun idx => idx.1.1 = k), (rComp idx) ^ V.factorization idx.1.2)
    (hu_val : ∀ q ∈ V.primeFactors, q ∣ u → u.factorization q = V.factorization q)
    (hu_pf_sub : u.primeFactors ⊆ V.primeFactors)
    (k : Fin K) (huk : u ∣ D k) (hact_u : ∀ q ∈ V.primeFactors, q ∣ u → active q k) :
    primeSignature ((D k / u) * Rcomp k) =
      (V.primeFactors.filter (fun q => ¬ q ∣ u)).val.map V.factorization := by
  have hinact : ∀ idx : {p // p ∈ inactSet}, idx.1.2 ∈ V.primeFactors ∧ ¬ active idx.1.2 idx.1.1 :=
    fun idx => by
      subst hinact_eq
      exact ⟨(mem_product.mp (mem_filter.mp idx.2).1).2, (mem_filter.mp idx.2).2⟩
  have hD_pos : 0 < D k := by
    rw [hD_def]; exact prod_pos fun q hq =>
      pow_pos (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.pos _
  have hR_pos : 0 < Rcomp k := by
    rw [hRcomp_def]; exact prod_pos fun idx _ => pow_pos (hrComp_prime idx).2.pos _
  have hDu_eq : D k / u = ∏ q ∈ V.primeFactors.filter (fun q => active q k ∧ ¬ q ∣ u),
      q ^ V.factorization q := by
    have hu_prod : u = ∏ q ∈ V.primeFactors.filter (fun q => active q k ∧ q ∣ u),
        q ^ V.factorization q := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hu_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization]
      have hset : u.primeFactors = V.primeFactors.filter (fun q => active q k ∧ q ∣ u) := by
        ext q; constructor
        · intro hq
          have hqV := hu_pf_sub hq
          have hqd := (Nat.mem_primeFactors.mp hq).2.1
          exact mem_filter.mpr ⟨hqV, hact_u q hqV hqd, hqd⟩
        · intro hq
          exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1,
            (mem_filter.mp hq).2.2, hu_pos.ne'⟩
      rw [hset]; refine prod_congr rfl fun q hq => ?_
      rw [hu_val q (mem_filter.mp hq).1 (mem_filter.mp hq).2.2]
    have hpm := (prod_filter_mul_prod_filter_not
      (V.primeFactors.filter (fun q => active q k)) (fun q => q ∣ u)
      (fun q => q ^ V.factorization q)).symm
    simp only [filter_filter] at hpm
    exact Nat.eq_of_mul_eq_mul_left hu_pos
      (by rw [Nat.mul_div_cancel' huk, hD_def, hpm, ← hu_prod])
  have hcop_DR : Nat.Coprime (D k / u) (Rcomp k) := by
    rw [hRcomp_def]
    refine Nat.Coprime.prod_right fun idx _ => (Nat.Coprime.pow_right _ ?_)
    refine ((hrComp_prime idx).2.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    have h1 : D k / u ∣ V := by
      rw [hDu_eq]
      refine (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (dvd_of_eq ?_)
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hV_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization]
    exact not_lt_of_ge (Nat.le_of_dvd hV_pos (hd.trans h1)) (hrComp_prime idx).1
  have hDu_ne : D k / u ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hD_pos huk) hu_pos).ne'
  rw [primeSignature_mul_of_coprime hDu_ne hR_pos.ne' hcop_DR, hDu_eq, hRcomp_def,
    primeSignature_prod_prime_pow _ (fun q => q) V.factorization
      (fun q hq => (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1)
      (fun _ _ _ _ h => h)
      (fun q hq => (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.factorization_pos_of_dvd
        hV_pos.ne' (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).2.1),
    primeSignature_prod_prime_pow _ rComp (fun idx => V.factorization idx.1.2)
      (fun idx _ => (hrComp_prime idx).2) (fun _ _ _ _ h => hrComp_inj h)
      (fun idx _ => (Nat.mem_primeFactors.mp (hinact idx).1).1.factorization_pos_of_dvd
        hV_pos.ne' (Nat.mem_primeFactors.mp (hinact idx).1).2.1)]
  have hR_map : (((univ : Finset {p // p ∈ inactSet}).filter (fun idx => idx.1.1 = k)).val.map
      fun idx => V.factorization idx.1.2) =
      (V.primeFactors.filter (fun q => ¬ active q k ∧ ¬ q ∣ u)).val.map V.factorization := by
    have hfeq : V.primeFactors.filter (fun q => ¬ active q k ∧ ¬ q ∣ u) =
        ((univ : Finset {p // p ∈ inactSet}).filter (fun idx => idx.1.1 = k)).image
          (fun idx => idx.1.2) := by
      ext q; simp only [mem_filter, mem_image, mem_univ, true_and]
      refine ⟨fun ⟨hqV, hna, _⟩ => ⟨⟨(k, q), by
        rw [hinact_eq]; exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ k, hqV⟩, hna⟩⟩, rfl, rfl⟩, ?_⟩
      rintro ⟨idx, rfl, rfl⟩
      exact ⟨(hinact idx).1, (hinact idx).2, fun hqu => (hinact idx).2 (hact_u _ (hinact idx).1 hqu)⟩
    have hinj_q : Set.InjOn (fun idx : {p // p ∈ inactSet} => idx.1.2)
        ↑((univ : Finset {p // p ∈ inactSet}).filter (fun idx => idx.1.1 = k)) := by
      intro ⟨⟨k₁, q₁⟩, h₁⟩ hm₁ ⟨⟨k₂, q₂⟩, h₂⟩ hm₂ hqeq
      have hk₁ : k₁ = k := (mem_filter.mp hm₁).2
      have hk₂ : k₂ = k := (mem_filter.mp hm₂).2
      cases hk₁; cases hk₂; cases hqeq; rfl
    rw [hfeq, Finset.image_val_of_injOn hinj_q, Multiset.map_map]; rfl
  rw [hR_map, ← Multiset.map_add]; congr 1
  have hdisj : Disjoint (V.primeFactors.filter (fun q => active q k ∧ ¬ q ∣ u))
      (V.primeFactors.filter (fun q => ¬ active q k ∧ ¬ q ∣ u)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  have hunion : V.primeFactors.filter (fun q => active q k ∧ ¬ q ∣ u) ∪
      V.primeFactors.filter (fun q => ¬ active q k ∧ ¬ q ∣ u) =
      V.primeFactors.filter (fun q => ¬ q ∣ u) := by
    ext q; simp only [mem_union, mem_filter]
    exact ⟨fun h => h.elim (fun x => ⟨x.1, x.2.2⟩) (fun x => ⟨x.1, x.2.2⟩),
      fun ⟨h1, h2⟩ => if h : active q k then Or.inl ⟨h1, h, h2⟩ else Or.inr ⟨h1, h, h2⟩⟩
  rw [← Finset.disjUnion_val _ _ hdisj, Finset.disjUnion_eq_union, hunion]

/-- Algebraic construction reducing `∃ x ≥ M' + 2` for `funnel_gap` to finding one `t ≥ 1`
where two of `K` admissible linear forms are squarefree with equal `ω` and a finite list of
funnel linear forms avoids `q ^ E₀` for all primes `q > p₀`. -/
lemma algebraic_setup (K M : ℕ) (_hK : 2 ≤ K) :
    ∃ (M' : ℕ) (A B : Fin K → ℕ) (Bad : Finset (ℕ × ℕ)) (p₀ E₀ : ℕ),
      M ≤ M' ∧ 2 ≤ M' ∧ 25 ≤ E₀ ∧
      (∀ k, 0 < A k) ∧ (∀ k, 0 < B k) ∧ (∀ k, Nat.Coprime (A k) (B k)) ∧
      (∀ i j, i ≠ j → A i * B j ≠ A j * B i) ∧
      (∀ k, ∀ q : ℕ, q.Prime → q ≤ K → q ∣ A k) ∧
      (∀ r ∈ Bad, 0 < r.1) ∧
      32 * (Bad.card + 1) ≤ p₀ ∧
      (∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → ¬ q ^ (E₀ - 3) ∣ r.1) ∧
      (∀ (t : ℕ) (i j : Fin K), 1 ≤ t → i ≠ j →
        Squarefree (A i * t + B i) → Squarefree (A j * t + B j) →
        (A i * t + B i).primeFactors.card = (A j * t + B j).primeFactors.card →
        (∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → ¬ q ^ E₀ ∣ r.1 * t + r.2) →
        ∃ x : ℕ, M' + 2 ≤ x ∧
          (∀ k : ℕ, 2 ≤ k → k ≤ M' → ¬ Nat.Coprime x (x + k)) ∧
          primeSignature (x + 1) = primeSignature x ∧
          (∀ l : ℕ, 1 ≤ l → l ≤ M' → primeSignature (x - l + 1) ≠ primeSignature (x - l))) := by
  -- Step 1: Exponent tuple `a : Fin K → ℕ`
  obtain ⟨expA, hexp_mono, hexp_good⟩ := exists_good_exponents K
  let lastK : Fin K := ⟨K - 1, by omega⟩
  let N : ℕ := expA lastK
  have hexp_le : ∀ k : Fin K, expA k ≤ N := fun k => hexp_mono.monotone (Fin.le_iff_val_le_val.mpr (by have := k.2; dsimp [lastK]; omega))
  let M' : ℕ := max M (max (K + 2) N)
  have hMM' : M ≤ M' := le_max_left _ _
  have hKM' : K + 2 ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have hNM' : N ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  have hM'2 : 2 ≤ M' := by omega
  -- Step 2: Primorial `P = ∏_{p ≤ M'} p` and matching product `S` of `m = ω(P)` larger primes
  let primesP : Finset ℕ := (Icc 1 M').filter Nat.Prime
  let mP : ℕ := primesP.card
  have h2_mem : 2 ∈ primesP := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have hmP_pos : 1 ≤ mP := card_pos.mpr ⟨2, h2_mem⟩
  let P : ℕ := ∏ p ∈ primesP, p
  have hP_pos : 0 < P := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hprimeP : ∀ q : ℕ, q ≤ M' → q.Prime → q ∣ P := fun q hq hqp =>
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le, hq⟩, hqp⟩)
  have hP_pf : P.primeFactors = primesP := Nat.primeFactors_prod fun p hp => (mem_filter.mp hp).2
  have hP_sq : Squarefree P := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hpp h2 => ?_
    have hpP : p ∈ primesP := hP_pf ▸ Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_mul_left p p).trans h2, hP_pos.ne'⟩
    have hcop_rest : Nat.Coprime p (∏ q ∈ primesP.erase p, q) :=
      Nat.Coprime.prod_right fun q hq => (hpp.coprime_iff_not_dvd.mpr fun hd =>
        (mem_erase.mp hq).1 (((mem_filter.mp (mem_erase.mp hq).2).2.dvd_iff_eq hpp.ne_one).mp hd))
    rw [show P = p * ∏ q ∈ primesP.erase p, q from (mul_prod_erase primesP id hpP).symm] at h2
    have hpd : p ∣ ∏ q ∈ primesP.erase p, q := Nat.dvd_of_mul_dvd_mul_left hpp.pos h2
    exact hpp.not_dvd_one (hcop_rest.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hpd)
  obtain ⟨qS, hqS, hqS_inj⟩ := exists_distinct_primes_gt (2 * (M' + 2) * P) mP
  let S : ℕ := ∏ i : Fin mP, qS i
  have hS_pos : 0 < S := prod_pos fun i _ => (hqS i).2.pos
  have hPS_big : 2 * (M' + 2) * P < S := by
    let i₀ : Fin mP := ⟨0, hmP_pos⟩
    have h1 : qS i₀ ∣ S := dvd_prod_of_mem _ (mem_univ i₀)
    exact (hqS i₀).1.trans_le (Nat.le_of_dvd hS_pos h1)
  have hPS : P < S := by nlinarith
  have hcop_PS : Nat.Coprime P S := by
    refine Nat.Coprime.prod_right fun i _ => (hqS i).2.coprime_iff_not_dvd.mpr (fun hd => ?_) |>.symm
    have hle := Nat.le_of_dvd hP_pos hd
    have hgt := (hqS i).1
    nlinarith
  have hS_pf : S.primeFactors = univ.image qS := by
    simpa [S] using (Nat.primeFactors_prod (s := univ.image qS)
      (fun q hq => by rcases mem_image.mp hq with ⟨i, _, rfl⟩; exact (hqS i).2)) |> fun h => by
      rwa [prod_image fun i _ j _ hij => hqS_inj hij] at h
  have hS_card : S.primeFactors.card = mP := by
    rw [hS_pf, card_image_of_injective _ hqS_inj, card_fin]
  have hS_sq : Squarefree S := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hpp h2 => ?_
    have hpS : p ∈ univ.image qS := hS_pf ▸ Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_mul_left p p).trans h2, hS_pos.ne'⟩
    rcases mem_image.mp hpS with ⟨i, _, rfl⟩
    rw [show S = qS i * ∏ j ∈ univ.erase i, qS j from (mul_prod_erase univ qS (mem_univ i)).symm] at h2
    have hpd : qS i ∣ ∏ j ∈ univ.erase i, qS j := Nat.dvd_of_mul_dvd_mul_left (hqS i).2.pos h2
    rw [Prime.dvd_finsetProd_iff (hqS i).2.prime] at hpd
    rcases hpd with ⟨j, hj, hdj⟩
    exact (mem_erase.mp hj).1 (hqS_inj (((hqS j).2.dvd_iff_eq (hqS i).2.ne_one).mp hdj))
  -- Step 3: Differences `u i j = S^(a j - a i) - P^(a j - a i)` and their lcm `V`
  let pairs : Finset (Fin K × Fin K) := univ.filter fun p => p.1 < p.2
  let u : Fin K → Fin K → ℕ := fun i j => S ^ (expA j - expA i) - P ^ (expA j - expA i)
  have hu_pos : ∀ i j : Fin K, i < j → 0 < u i j := fun i j hij =>
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hPS (Nat.sub_ne_zero_of_lt (hexp_mono hij)))
  have hu_cop_PS : ∀ i j : Fin K, i < j → Nat.Coprime (u i j) (P * S) := by
    intro i j hij
    have hc : 1 ≤ expA j - expA i := by have := hexp_mono hij; omega
    have hle : P ^ (expA j - expA i) ≤ S ^ (expA j - expA i) := Nat.pow_le_pow_left hPS.le _
    apply Nat.Coprime.mul_right
    · refine Nat.coprime_of_dvd' fun q hqp hqu hqP => ?_
      have h1 : q ∣ P ^ (expA j - expA i) := dvd_pow hqP (by omega)
      have h2 : q ∣ S ^ (expA j - expA i) := by simpa [u, Nat.sub_add_cancel hle] using Nat.dvd_add hqu h1
      exact hcop_PS.gcd_eq_one ▸ Nat.dvd_gcd hqP (hqp.dvd_of_dvd_pow h2)
    · refine Nat.coprime_of_dvd' fun q hqp hqu hqS' => ?_
      have h1 : q ∣ S ^ (expA j - expA i) := dvd_pow hqS' (by omega)
      have h2 : q ∣ P ^ (expA j - expA i) := (Nat.dvd_sub_iff_right hle h1).mp hqu
      exact hcop_PS.gcd_eq_one ▸ Nat.dvd_gcd (hqp.dvd_of_dvd_pow h2) hqS'
  let V : ℕ := pairs.lcm fun p => u p.1 p.2
  have hV_pos : 0 < V := by
    apply Nat.pos_of_ne_zero; intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨p, hp, hup⟩
    exact (hu_pos p.1 p.2 (mem_filter.mp hp).2).ne' hup
  have hV_cop_PS : Nat.Coprime V (P * S) := by
    refine Nat.coprime_of_dvd' fun q hqp hqV hqPS => ?_
    have hmem : ∃ p ∈ pairs, q ∣ u p.1 p.2 := by
      by_contra hall; push Not at hall
      have : V ∣ V / q := Finset.lcm_dvd fun p hp => by
        have hd : u p.1 p.2 ∣ V := Finset.dvd_lcm hp
        have hcq : Nat.Coprime (u p.1 p.2) q := (hqp.coprime_iff_not_dvd.mpr (hall p hp)).symm
        exact hcq.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hqV])
      exact absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hV_pos hqV) hqp.pos) this)
        (not_le.mpr (Nat.div_lt_self hV_pos hqp.one_lt))
    rcases hmem with ⟨p, hp, hqu⟩
    exact (hu_cop_PS p.1 p.2 (mem_filter.mp hp).2).gcd_eq_one ▸ Nat.dvd_gcd hqu hqPS
  have hV_prime_gt : ∀ q ∈ V.primeFactors, M' < q := by
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1
    by_contra hle; push Not at hle
    have hqP : q ∣ P * S := dvd_mul_of_dvd_left (hprimeP q hle hqp) S
    exact hqp.not_dvd_one (hV_cop_PS.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hq).2.1 hqP)
  -- Two-value property on V: if `q ∣ u i j`, then `(u i j).factorization q = V.factorization q`
  have hex_V_pair : ∀ q ∈ V.primeFactors, ∃ p ∈ pairs, q ∣ u p.1 p.2 ∧
      (u p.1 p.2).factorization q = V.factorization q := by
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hqe_pos : 1 ≤ V.factorization q :=
      hqp.factorization_pos_of_dvd hV_pos.ne' (Nat.mem_primeFactors.mp hq).2.1
    have hex : ∃ p ∈ pairs, V.factorization q ≤ (u p.1 p.2).factorization q := by
      by_contra hall; push Not at hall
      have hqd : q ∣ V := (Nat.mem_primeFactors.mp hq).2.1
      have hVq_ne : V / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hV_pos hqd) hqp.pos).ne'
      have hdvd : V ∣ V / q := Finset.lcm_dvd fun p hp => by
        have hup_ne : u p.1 p.2 ≠ 0 := (hu_pos p.1 p.2 (mem_filter.mp hp).2).ne'
        have hdp : u p.1 p.2 ∣ V := Finset.dvd_lcm hp
        rw [← Nat.factorization_le_iff_dvd hup_ne hVq_ne]; intro r
        have hmul : V = q * (V / q) := (Nat.mul_div_cancel' hqd).symm
        have hfr : V.factorization r = q.factorization r + (V / q).factorization r := by
          conv_lhs => rw [hmul]
          rw [Nat.factorization_mul hqp.ne_zero hVq_ne]; rfl
        by_cases hrq : r = q
        · subst hrq; simp only [hqp.factorization, Finsupp.single_eq_same] at hfr
          have := hall p hp; omega
        · simp only [hqp.factorization, Finsupp.single_eq_of_ne hrq, zero_add] at hfr
          rw [← hfr]; exact (Nat.factorization_le_iff_dvd hup_ne hV_pos.ne').mpr hdp r
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hVq_ne) hdvd)
        (not_le.mpr (Nat.div_lt_self hV_pos hqp.one_lt))
    rcases hex with ⟨p, hp, hge⟩
    have hup_ne : u p.1 p.2 ≠ 0 := (hu_pos p.1 p.2 (mem_filter.mp hp).2).ne'
    have hle : (u p.1 p.2).factorization q ≤ V.factorization q :=
      (Nat.factorization_le_iff_dvd hup_ne hV_pos.ne').mpr (Finset.dvd_lcm hp) q
    have hfeq : (u p.1 p.2).factorization q = V.factorization q := le_antisymm hle hge
    refine ⟨p, hp, ?_, hfeq⟩
    exact (dvd_pow_self q (by omega)).trans (hfeq ▸ Nat.ordProj_dvd (u p.1 p.2) q)
  have hu_two_val : ∀ q ∈ V.primeFactors, ∀ i j : Fin K, i < j → q ∣ u i j →
      (u i j).factorization q = V.factorization q := by
    intro q hq i j hij hqd
    have hqp := (Nat.mem_primeFactors.mp hq).1
    rcases hex_V_pair q hq with ⟨p, hp, hqdp, hfeq⟩
    have hpij : p.1 < p.2 := (mem_filter.mp hp).2
    have h1 := sub_pow_factorization_eq hP_pos hPS hcop_PS hprimeP
      (by have := hexp_mono hij; omega) (by have := hexp_le j; omega)
      (by have := hexp_mono hpij; omega) (by have := hexp_le p.2; omega)
      hqp hqd hqdp
    exact h1.trans hfeq
  -- Step 4: CRT for `s₀` so `D k ∣ L k s` and `Coprime (L k s / D k) (P * S * V)`
  let L : Fin K → ℕ → ℕ := fun k s => P ^ expA k * S ^ (N - expA k) * s + 1
  have hL_ident : ∀ (i j : Fin K) (s : ℕ), i < j →
      S ^ (expA j - expA i) * L j s = P ^ (expA j - expA i) * L i s + u i j := by
    intro i j s hij
    have hle_ij : expA i ≤ expA j := (hexp_mono hij).le
    have hle_jN : expA j ≤ N := hexp_le j
    have hP_eq : P ^ (expA j - expA i) * P ^ expA i = P ^ expA j := by
      rw [← pow_add, Nat.sub_add_cancel hle_ij]
    have hS_eq : S ^ (expA j - expA i) * S ^ (N - expA j) = S ^ (N - expA i) := by
      rw [← pow_add, show expA j - expA i + (N - expA j) = N - expA i by omega]
    have hu_le : P ^ (expA j - expA i) ≤ S ^ (expA j - expA i) := Nat.pow_le_pow_left hPS.le _
    dsimp only [L, u]
    zify [hu_le]
    have hPz : (P : ℤ) ^ (expA j - expA i) * (P : ℤ) ^ expA i = (P : ℤ) ^ expA j := by
      exact_mod_cast hP_eq
    have hSz : (S : ℤ) ^ (expA j - expA i) * (S : ℤ) ^ (N - expA j) = (S : ℤ) ^ (N - expA i) := by
      exact_mod_cast hS_eq
    linear_combination (s : ℤ) * (P : ℤ) ^ expA j * hSz -
      (s : ℤ) * (S : ℤ) ^ (N - expA i) * hPz
  let active : ℕ → Fin K → Prop := fun q k =>
    ∃ l : Fin K, (k < l ∧ q ∣ u k l) ∨ (l < k ∧ q ∣ u l k)
  classical
  have hs_local : ∀ q ∈ V.primeFactors,
      let e := V.factorization q
      ∃ r : ℕ, ∀ s : ℕ, s ≡ r [MOD q ^ (e + 1)] →
        ∀ k : Fin K,
          (active q k → q ^ e ∣ L k s ∧ ¬ q ^ (e + 1) ∣ L k s) ∧
          (¬ active q k → ¬ q ∣ L k s) := by
    intro q hq e
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hqM : M' < q := hV_prime_gt q hq
    have hqK : K < q := by omega
    have he_pos : 1 ≤ e := hqp.factorization_pos_of_dvd hV_pos.ne' (Nat.mem_primeFactors.mp hq).2.1
    have hq_cop_P : Nat.Coprime P q :=
      (hqp.coprime_iff_not_dvd.mpr fun hd => hqp.not_dvd_one
        (hV_cop_PS.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hq).2.1
          (dvd_mul_of_dvd_left hd S))).symm
    have hq_cop_S : Nat.Coprime S q :=
      (hqp.coprime_iff_not_dvd.mpr fun hd => hqp.not_dvd_one
        (hV_cop_PS.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hq).2.1
          (dvd_mul_of_dvd_right hd P))).symm
    rcases hex_V_pair q hq with ⟨p₀, hp₀, hq_p₀, _⟩
    have hp₀_lt : p₀.1 < p₀.2 := (mem_filter.mp hp₀).2
    -- Construct base root `r₀` with `q^e ∣ L p₀.2 r₀`
    have hcoeff_cop : ∀ k : Fin K, Nat.Coprime (P ^ expA k * S ^ (N - expA k)) q :=
      fun k => (hq_cop_P.pow_left _).mul_left (hq_cop_S.pow_left _)
    have hqe_pos : 0 < q ^ e := pow_pos hqp.pos e
    have : NeZero (q ^ e) := ⟨hqe_pos.ne'⟩
    let uP : (ZMod (q ^ e))ˣ := ((ZMod.isUnit_iff_coprime P (q ^ e)).mpr (hq_cop_P.pow_right e)).unit
    let uS : (ZMod (q ^ e))ˣ := ((ZMod.isUnit_iff_coprime S (q ^ e)).mpr (hq_cop_S.pow_right e)).unit
    let ratio : (ZMod (q ^ e))ˣ := uS * uP⁻¹
    have hratio_pow : ∀ i j : Fin K, i < j → q ∣ u i j → ratio ^ (expA j - expA i) = 1 := by
      intro i j hij hqd
      have hfeq := hu_two_val q hq i j hij hqd
      have hdvd : q ^ e ∣ u i j := by change q ^ V.factorization q ∣ u i j; rw [← hfeq]; exact Nat.ordProj_dvd (u i j) q
      have hz : ((u i j : ℕ) : ZMod (q ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hle : P ^ (expA j - expA i) ≤ S ^ (expA j - expA i) := Nat.pow_le_pow_left hPS.le _
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_eq_zero] at hz
      apply Units.ext
      simp only [ratio, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
      have huP_val : (↑uP : ZMod (q ^ e)) = (P : ZMod (q ^ e)) := rfl
      have huS_val : (↑uS : ZMod (q ^ e)) = (S : ZMod (q ^ e)) := rfl
      rw [huS_val, hz, ← huP_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
    let cUnit : Fin K → (ZMod (q ^ e))ˣ := fun k => uP ^ expA k * uS ^ (N - expA k)
    have hcUnit_eq : ∀ k : Fin K, active q k → cUnit k = cUnit p₀.2 := by
      intro k hk
      have hrat_eq : ratio ^ expA k = ratio ^ expA p₀.2 := by
        rcases hk with ⟨l, ⟨hkl, hqd⟩ | ⟨hlk, hqd⟩⟩
        · have h1 := units_pow_eq_of_common_prime_pow ratio
            (by have := hexp_mono hkl; omega)
            (hratio_pow k l hkl hqd) (hratio_pow p₀.1 p₀.2 hp₀_lt hq_p₀)
            (fun r f hrp => hexp_good r f hrp k l p₀.1 p₀.2 hkl hp₀_lt)
          have h2 : ratio ^ expA l = ratio ^ (expA l - expA k) * ratio ^ expA k := by
            rw [← pow_add, Nat.sub_add_cancel (hexp_mono hkl).le]
          rw [hratio_pow k l hkl hqd, one_mul] at h2
          exact h2.symm.trans h1
        · exact units_pow_eq_of_common_prime_pow ratio
            (by have := hexp_mono hlk; omega)
            (hratio_pow l k hlk hqd) (hratio_pow p₀.1 p₀.2 hp₀_lt hq_p₀)
            (fun r f hrp => hexp_good r f hrp l k p₀.1 p₀.2 hlk hp₀_lt)
      have hinv : ∀ j : Fin K, cUnit j = uS ^ N * (ratio ^ expA j)⁻¹ := by
        intro j
        have hN : uS ^ N = uS ^ (N - expA j) * uS ^ expA j := by
          rw [← pow_add, Nat.sub_add_cancel (hexp_le j)]
        have hr : (ratio ^ expA j)⁻¹ = (uS ^ expA j)⁻¹ * uP ^ expA j := by
          rw [← inv_pow]; dsimp only [ratio]
          rw [mul_inv_rev, inv_inv, mul_comm uP uS⁻¹, mul_pow, inv_pow]
        simp only [cUnit, hN, hr, mul_assoc, mul_inv_cancel_left]
        exact mul_comm _ _
      rw [hinv k, hinv p₀.2, hrat_eq]
    let r₀ : ℕ := (-(cUnit p₀.2)⁻¹ : ZMod (q ^ e)).val
    have hr₀_dvd : ∀ k : Fin K, active q k → ∀ z : ℕ, q ^ e ∣ L k (r₀ + q ^ e * z) := by
      intro k hk z
      rw [← ZMod.natCast_eq_zero_iff]
      dsimp only [L]
      push_cast
      have hqe0 : ((q : ZMod (q ^ e)) ^ e) = 0 := by
        rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
      rw [hqe0, zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hcv : (P : ZMod (q ^ e)) ^ expA k * (S : ZMod (q ^ e)) ^ (N - expA k) = ↑(cUnit k) := rfl
      rw [hcv, hcUnit_eq k hk, mul_neg, Units.mul_inv, neg_add_cancel]
    -- Choose `z ∈ range q` so `¬ q^(e+1) ∣ L k (r₀ + q^e * z)` for every active `k`
    have hex_z : ∃ z ∈ range q, ∀ k : Fin K, active q k → ¬ q ^ (e + 1) ∣ L k (r₀ + q ^ e * z) := by
      let bad : Finset ℕ := (univ.filter (active q)).biUnion fun k =>
        (range q).filter fun z => q ^ (e + 1) ∣ L k (r₀ + q ^ e * z)
      have hbad_card : bad.card < (range q).card := by
        refine (card_biUnion_le).trans_lt ?_
        have hle1 : ∀ k ∈ univ.filter (active q),
            ((range q).filter fun z => q ^ (e + 1) ∣ L k (r₀ + q ^ e * z)).card ≤ 1 := by
          intro k _
          refine card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
          have hd₁ := (mem_filter.mp hz₁).2
          have hd₂ := (mem_filter.mp hz₂).2
          have hdiff : ((q ^ (e + 1) : ℕ) : ℤ) ∣
              ((L k (r₀ + q ^ e * z₁) : ℕ) : ℤ) - (L k (r₀ + q ^ e * z₂) : ℕ) :=
            dvd_sub (Int.natCast_dvd_natCast.mpr hd₁) (Int.natCast_dvd_natCast.mpr hd₂)
          have hsimp : ((L k (r₀ + q ^ e * z₁) : ℕ) : ℤ) - (L k (r₀ + q ^ e * z₂) : ℕ) =
              (q ^ e : ℤ) * ((P ^ expA k * S ^ (N - expA k) : ℕ) * ((z₁ : ℤ) - z₂)) := by
            dsimp only [L]; push_cast; ring
          rw [hsimp, Nat.cast_pow, pow_succ] at hdiff
          have hqd' : (q : ℤ) ∣ ((P ^ expA k * S ^ (N - expA k) : ℕ) : ℤ) * ((z₁ : ℤ) - z₂) :=
            (mul_dvd_mul_iff_left (pow_ne_zero e (Nat.cast_ne_zero.mpr hqp.ne_zero))).mp hdiff
          have hqabs : q ∣ (P ^ expA k * S ^ (N - expA k)) * Int.natAbs ((z₁ : ℤ) - z₂) := by
            rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Int.natCast_natAbs]
            rw [← abs_of_nonneg (Int.natCast_nonneg (P ^ expA k * S ^ (N - expA k))), ← abs_mul, dvd_abs]; exact hqd'
          have hqz : q ∣ Int.natAbs ((z₁ : ℤ) - z₂) := (hcoeff_cop k).symm.dvd_of_dvd_mul_left hqabs
          have hl₁ : z₁ < q := mem_range.mp (mem_filter.mp hz₁).1
          have hl₂ : z₂ < q := mem_range.mp (mem_filter.mp hz₂).1
          by_contra hne
          have hpos : 0 < Int.natAbs ((z₁ : ℤ) - z₂) := Int.natAbs_pos.mpr (by omega)
          have := Nat.le_of_dvd hpos hqz
          omega
        calc ∑ k ∈ univ.filter (active q),
              ((range q).filter fun z => q ^ (e + 1) ∣ L k (r₀ + q ^ e * z)).card
            ≤ ∑ _k ∈ univ.filter (active q), 1 := sum_le_sum hle1
          _ = (univ.filter (active q)).card := by simp
          _ ≤ (univ : Finset (Fin K)).card := card_le_card (subset_univ _)
          _ = K := card_fin K
          _ < (range q).card := by simpa using hqK
      obtain ⟨z, hzq, hzb⟩ := exists_mem_notMem_of_card_lt_card hbad_card
      refine ⟨z, hzq, fun k hk hd => hzb ?_⟩
      exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩, mem_filter.mpr ⟨hzq, hd⟩⟩
    rcases hex_z with ⟨z₀, _, hz₀⟩
    refine ⟨r₀ + q ^ e * z₀, fun s hs k => ?_⟩
    have hL_mod : ∀ m : ℕ, m ∣ q ^ (e + 1) → (m ∣ L k s ↔ m ∣ L k (r₀ + q ^ e * z₀)) := by
      intro m hm
      have h1 : L k s ≡ L k (r₀ + q ^ e * z₀) [MOD m] :=
        ((hs.of_dvd hm).mul_left _).add_right 1
      exact ⟨fun h => Nat.dvd_of_mod_eq_zero (h1.symm.trans h.modEq_zero_nat),
        fun h => Nat.dvd_of_mod_eq_zero (h1.trans h.modEq_zero_nat)⟩
    constructor
    · intro hk
      exact ⟨(hL_mod (q ^ e) (pow_dvd_pow q (Nat.le_succ e))).mpr (hr₀_dvd k hk z₀),
        fun hd => hz₀ k hk ((hL_mod (q ^ (e + 1)) (dvd_refl _)).mp hd)⟩
    · intro hnk hqd
      have hact_p : active q p₀.2 := ⟨p₀.1, Or.inr ⟨hp₀_lt, hq_p₀⟩⟩
      have hq_Lp' : q ∣ L p₀.2 s := by
        have h1 : L p₀.2 s ≡ L p₀.2 (r₀ + q ^ e * z₀) [MOD q] :=
          ((hs.of_dvd (dvd_pow_self q (by omega))).mul_left _).add_right 1
        have h2 : q ∣ L p₀.2 (r₀ + q ^ e * z₀) :=
          (dvd_pow_self q (by omega)).trans (hr₀_dvd p₀.2 hact_p z₀)
        exact Nat.dvd_of_mod_eq_zero (h1.trans h2.modEq_zero_nat)
      rcases lt_trichotomy k p₀.2 with hlt | rfl | hgt
      · have hid := hL_ident k p₀.2 s hlt
        have hqu : q ∣ u k p₀.2 :=
          (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hqd _)).mpr
            (hid ▸ dvd_mul_of_dvd_right hq_Lp' _)
        exact hnk ⟨p₀.2, Or.inl ⟨hlt, hqu⟩⟩
      · exact hnk hact_p
      · have hid := hL_ident p₀.2 k s hgt
        have hqu : q ∣ u p₀.2 k :=
          (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hq_Lp' _)).mpr
            (hid ▸ dvd_mul_of_dvd_right hqd _)
        exact hnk ⟨p₀.2, Or.inr ⟨hgt, hqu⟩⟩
  let rV : ℕ → ℕ := fun q => if hq : q ∈ V.primeFactors then Classical.choose (hs_local q hq) else 0
  let mV : ℕ → ℕ := fun q => q ^ (V.factorization q + 1)
  obtain ⟨s₀_raw, hs₀_raw⟩ := exists_crt_finset V.primeFactors mV rV
    (fun q hq => pow_pos (Nat.mem_primeFactors.mp hq).1.pos _)
    (fun q₁ hq₁ q₂ hq₂ hne =>
      (((Nat.mem_primeFactors.mp hq₁).1.coprime_iff_not_dvd.mpr fun hd =>
        hne (((Nat.mem_primeFactors.mp hq₂).1.dvd_iff_eq
          (Nat.mem_primeFactors.mp hq₁).1.ne_one).mp hd).symm).pow _ _))
  -- Require `s₀ ≡ 0 [MOD P * S]` so `L k s ≡ 1 [MOD P * S]` for all `k`
  let prodMV : ℕ := ∏ q ∈ V.primeFactors, mV q
  have hcop_PS_MV : Nat.Coprime (P * S) prodMV :=
    Nat.Coprime.prod_right fun q hq =>
      (hV_cop_PS.symm.coprime_dvd_right (Nat.mem_primeFactors.mp hq).2.1).pow_right _
  let solS := Nat.chineseRemainder hcop_PS_MV 0 s₀_raw
  let Q₀ : ℕ := P * S * prodMV
  have hQ₀_pos : 0 < Q₀ := mul_pos (mul_pos hP_pos hS_pos)
    (prod_pos fun q hq => pow_pos (Nat.mem_primeFactors.mp hq).1.pos _)
  let s₀ : ℕ := solS.val + Q₀
  have hs₀_dvd_PS : ∀ t : ℕ, P * S ∣ Q₀ * t + s₀ := fun t => by
    have hd1 : P * S ∣ solS.val := Nat.dvd_of_mod_eq_zero solS.property.1
    have hd2 : P * S ∣ Q₀ := dvd_mul_right (P * S) prodMV
    exact Nat.dvd_add (dvd_mul_of_dvd_left hd2 t) (Nat.dvd_add hd1 hd2)
  have hs₀_spec : ∀ (t : ℕ) (q : ℕ), q ∈ V.primeFactors →
      ∀ k : Fin K,
        (active q k → q ^ V.factorization q ∣ L k (Q₀ * t + s₀) ∧
          ¬ q ^ (V.factorization q + 1) ∣ L k (Q₀ * t + s₀)) ∧
        (¬ active q k → ¬ q ∣ L k (Q₀ * t + s₀)) := by
    intro t q hq k
    have hspec := Classical.choose_spec (hs_local q hq)
    have hmq : mV q ∣ Q₀ := dvd_mul_of_dvd_right (dvd_prod_of_mem mV hq) (P * S)
    have hmod : Q₀ * t + s₀ ≡ Classical.choose (hs_local q hq) [MOD mV q] := by
      have h1 : Q₀ * t + s₀ ≡ solS.val [MOD mV q] := by
        rcases hmq with ⟨c, hc⟩
        exact Nat.modEq_iff_dvd.mpr ⟨-(c * (t + 1) : ℤ), by dsimp only [s₀]; rw [hc]; push_cast; ring⟩
      have h2 : solS.val ≡ s₀_raw [MOD mV q] := solS.property.2.of_dvd (dvd_prod_of_mem mV hq)
      have h3 := (h1.trans h2).trans (hs₀_raw q hq)
      dsimp only [rV] at h3; rwa [dif_pos hq] at h3
    exact hspec (Q₀ * t + s₀) hmod k
  let D : Fin K → ℕ := fun k => ∏ q ∈ V.primeFactors.filter (fun q => active q k), q ^ V.factorization q
  have hD_pos : ∀ k, 0 < D k := fun k =>
    prod_pos fun q hq => pow_pos (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.pos _
  have hD_dvd_Q₀ : ∀ k, D k ∣ Q₀ := fun k => by
    refine dvd_mul_of_dvd_right ?_ (P * S)
    calc ∏ q ∈ V.primeFactors.filter (fun q => active q k), q ^ V.factorization q
        ∣ ∏ q ∈ V.primeFactors.filter (fun q => active q k), mV q :=
          prod_dvd_prod_of_dvd _ _ fun q _ => pow_dvd_pow q (Nat.le_succ _)
      _ ∣ ∏ q ∈ V.primeFactors, mV q := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hD_cop_PS : ∀ k, Nat.Coprime (D k) (P * S) := fun k =>
    Nat.Coprime.prod_left fun q hq =>
      (hV_cop_PS.coprime_dvd_left (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).2.1).pow_left _
  have hD_dvd_L : ∀ k t, D k ∣ L k (Q₀ * t + s₀) := fun k t => by
    apply prod_dvd_of_nat_coprime
    · intro q₁ hq₁ q₂ hq₂ hne
      have hp₁ := (Nat.mem_primeFactors.mp (mem_filter.mp hq₁).1).1
      have hp₂ := (Nat.mem_primeFactors.mp (mem_filter.mp hq₂).1).1
      exact ((hp₁.coprime_iff_not_dvd.mpr fun hd =>
        hne ((hp₂.dvd_iff_eq hp₁.ne_one).mp hd).symm).pow _ _)
    · intro q hq
      rcases mem_filter.mp hq with ⟨hqV, hact⟩
      exact ((hs₀_spec t q hqV k).1 hact).1
  have hu_dvd_D : ∀ i j : Fin K, i < j → u i j ∣ D i ∧ u i j ∣ D j := by
    intro i j hij
    have hu_eq : u i j = ∏ q ∈ (u i j).primeFactors, q ^ V.factorization q := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (hu_pos i j hij).ne']
      rw [Finsupp.prod, Nat.support_factorization]
      apply prod_congr rfl; intro q hq
      have hqd : q ∣ u i j := (Nat.mem_primeFactors.mp hq).2.1
      have hqV : q ∈ V.primeFactors := Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hq).1,
          hqd.trans (Finset.dvd_lcm (mem_filter.mpr ⟨mem_univ (i, j), hij⟩)), hV_pos.ne'⟩
      rw [hu_two_val q hqV i j hij hqd]
    rw [hu_eq]
    constructor
    · refine prod_dvd_prod_of_subset _ _ _ fun q hq => ?_
      have hqd := (Nat.mem_primeFactors.mp hq).2.1
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
        hqd.trans (Finset.dvd_lcm (mem_filter.mpr ⟨mem_univ (i, j), hij⟩)), hV_pos.ne'⟩,
        ⟨j, Or.inl ⟨hij, hqd⟩⟩⟩
    · refine prod_dvd_prod_of_subset _ _ _ fun q hq => ?_
      have hqd := (Nat.mem_primeFactors.mp hq).2.1
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
        hqd.trans (Finset.dvd_lcm (mem_filter.mpr ⟨mem_univ (i, j), hij⟩)), hV_pos.ne'⟩,
        ⟨i, Or.inr ⟨hij, hqd⟩⟩⟩
  let A₀ : Fin K → ℕ := fun k => P ^ expA k * S ^ (N - expA k) * (Q₀ / D k)
  let B₀ : Fin K → ℕ := fun k => L k s₀ / D k
  have hH₀_mul : ∀ k t, D k * (A₀ k * t + B₀ k) = L k (Q₀ * t + s₀) := by
    intro k t
    have h1 : D k * (Q₀ / D k) = Q₀ := Nat.mul_div_cancel' (hD_dvd_Q₀ k)
    have h2 : D k * B₀ k = L k s₀ := Nat.mul_div_cancel' (by simpa using hD_dvd_L k 0)
    calc D k * (A₀ k * t + B₀ k)
        = P ^ expA k * S ^ (N - expA k) * (D k * (Q₀ / D k)) * t + D k * B₀ k := by
          dsimp only [A₀]; ring
      _ = L k (Q₀ * t + s₀) := by rw [h1, h2]; dsimp only [L]; ring
  have hA₀_pos : ∀ k, 0 < A₀ k := fun k => mul_pos (mul_pos (pow_pos hP_pos _) (pow_pos hS_pos _))
    (Nat.div_pos (Nat.le_of_dvd hQ₀_pos (hD_dvd_Q₀ k)) (hD_pos k))
  have hB₀_pos : ∀ k, 0 < B₀ k := fun k => by
    have : 0 < L k s₀ := by dsimp only [L]; omega
    exact Nat.div_pos (Nat.le_of_dvd this (by simpa using hD_dvd_L k 0)) (hD_pos k)
  have hP_dvd_A₀ : ∀ k, P ∣ A₀ k := fun k => by
    have hPQ : P ∣ Q₀ := (dvd_mul_right P S).trans (dvd_mul_right (P * S) prodMV)
    have hPQD : P ∣ Q₀ / D k := ((hD_cop_PS k).coprime_mul_right_right).symm.dvd_of_dvd_mul_left
      (by rwa [Nat.mul_div_cancel' (hD_dvd_Q₀ k)])
    exact dvd_mul_of_dvd_right hPQD _
  have hH₀_cop_PSV : ∀ k t, Nat.Coprime (A₀ k * t + B₀ k) (P * S * V) := by
    intro k t
    refine Nat.coprime_of_dvd' fun q hqp hqH hqPSV => ?_
    have hqL : q ∣ L k (Q₀ * t + s₀) := hH₀_mul k t ▸ dvd_mul_of_dvd_right hqH (D k)
    rcases hqp.dvd_mul.mp hqPSV with hqPS | hqV
    · have hq0 : q ∣ P ^ expA k * S ^ (N - expA k) * (Q₀ * t + s₀) :=
        dvd_mul_of_dvd_right (hqPS.trans (hs₀_dvd_PS t)) _
      exact (Nat.dvd_add_iff_right hq0).mpr hqL
    · have hqVf : q ∈ V.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqV, hV_pos.ne'⟩
      by_cases hact : active q k
      · have hqD : q ^ V.factorization q ∣ D k :=
          dvd_prod_of_mem _ (mem_filter.mpr ⟨hqVf, hact⟩)
        have hqe1 : q ^ (V.factorization q + 1) ∣ L k (Q₀ * t + s₀) := by
          rw [← hH₀_mul k t, pow_succ]; exact mul_dvd_mul hqD hqH
        exact absurd hqe1 ((hs₀_spec t q hqVf k).1 hact).2
      · exact absurd hqL ((hs₀_spec t q hqVf k).2 hact)
  have hA₀_det : ∀ i j : Fin K, i ≠ j → (A₀ i : ℤ) * B₀ j - (A₀ j : ℤ) * B₀ i ≠ 0 := by
    intro i j hij h0
    have hmul : (D i : ℤ) * (D j : ℤ) * ((A₀ i : ℤ) * B₀ j - (A₀ j : ℤ) * B₀ i) =
        (Q₀ : ℤ) * ((P : ℤ) ^ expA i * (S : ℤ) ^ (N - expA i) -
          (P : ℤ) ^ expA j * (S : ℤ) ^ (N - expA j)) := by
      have hBi : (D i : ℤ) * B₀ i = (L i s₀ : ℕ) := by
        exact_mod_cast Nat.mul_div_cancel' (by simpa using hD_dvd_L i 0)
      have hBj : (D j : ℤ) * B₀ j = (L j s₀ : ℕ) := by
        exact_mod_cast Nat.mul_div_cancel' (by simpa using hD_dvd_L j 0)
      have hQi : (D i : ℤ) * ((Q₀ / D i : ℕ) : ℤ) = Q₀ := by
        exact_mod_cast Nat.mul_div_cancel' (hD_dvd_Q₀ i)
      have hQj : (D j : ℤ) * ((Q₀ / D j : ℕ) : ℤ) = Q₀ := by
        exact_mod_cast Nat.mul_div_cancel' (hD_dvd_Q₀ j)
      have hAi : (D i : ℤ) * A₀ i = (P : ℤ) ^ expA i * (S : ℤ) ^ (N - expA i) * Q₀ := by
        have : D i * A₀ i = P ^ expA i * S ^ (N - expA i) * Q₀ := by
          dsimp only [A₀]; rw [← mul_assoc, mul_comm (D i), mul_assoc, Nat.mul_div_cancel' (hD_dvd_Q₀ i)]
        exact_mod_cast this
      have hAj : (D j : ℤ) * A₀ j = (P : ℤ) ^ expA j * (S : ℤ) ^ (N - expA j) * Q₀ := by
        have : D j * A₀ j = P ^ expA j * S ^ (N - expA j) * Q₀ := by
          dsimp only [A₀]; rw [← mul_assoc, mul_comm (D j), mul_assoc, Nat.mul_div_cancel' (hD_dvd_Q₀ j)]
        exact_mod_cast this
      calc (D i : ℤ) * (D j : ℤ) * ((A₀ i : ℤ) * B₀ j - (A₀ j : ℤ) * B₀ i)
          = ((D i : ℤ) * A₀ i) * ((D j : ℤ) * B₀ j) - ((D j : ℤ) * A₀ j) * ((D i : ℤ) * B₀ i) := by ring
        _ = _ := by rw [hAi, hAj, hBi, hBj]; dsimp only [L]; push_cast; ring
    rw [h0, mul_zero] at hmul
    have hdiff0 := (mul_eq_zero.mp hmul.symm).resolve_left (Nat.cast_ne_zero.mpr hQ₀_pos.ne')
    have heq_nat : P ^ expA i * S ^ (N - expA i) = P ^ expA j * S ^ (N - expA j) := by
      exact_mod_cast sub_eq_zero.mp hdiff0
    have h2P : 2 ∣ P := hprimeP 2 hM'2 Nat.prime_two
    have h2nS : ¬ 2 ∣ S := fun h => Nat.prime_two.not_dvd_one (hcop_PS.gcd_eq_one ▸ Nat.dvd_gcd h2P h)
    have h2S0 : S.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2nS
    have h2P_pos : 1 ≤ P.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hP_pos.ne' h2P
    have hfv := congr_arg (fun n : ℕ => n.factorization 2) heq_nat
    simp only [Nat.factorization_mul (pow_ne_zero _ hP_pos.ne') (pow_ne_zero _ hS_pos.ne'),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h2S0,
      mul_zero, add_zero] at hfv
    exact hij (hexp_mono.injective (Nat.eq_of_mul_eq_mul_right h2P_pos hfv))
  -- Step 5: Compensating prime powers `rComp (k, q)` for inactive `(k, q)`
  let inactSet : Finset (Fin K × ℕ) := (univ ×ˢ V.primeFactors).filter fun p => ¬ active p.2 p.1
  let InactIdx := { p : Fin K × ℕ // p ∈ inactSet }
  have hinact : ∀ idx : InactIdx, idx.1.2 ∈ V.primeFactors ∧ ¬ active idx.1.2 idx.1.1 := fun idx =>
    ⟨(mem_product.mp (mem_filter.mp idx.2).1).2, (mem_filter.mp idx.2).2⟩
  let det0Max : ℕ := (univ : Finset (Fin K × Fin K)).sup fun p =>
    Int.natAbs ((A₀ p.1 : ℤ) * B₀ p.2 - (A₀ p.2 : ℤ) * B₀ p.1)
  let bound1 : ℕ := max (P * S * V) (max (univ.sup A₀) det0Max)
  obtain ⟨rComp, hrComp, hrComp_inj⟩ := exists_distinct_primes_fintype (α := InactIdx) bound1
  have hrComp_local : ∀ idx : InactIdx,
      ∃ r : ℕ, ∀ t : ℕ, t ≡ r [MOD rComp idx ^ (V.factorization idx.1.2 + 1)] →
        rComp idx ^ V.factorization idx.1.2 ∣ A₀ idx.1.1 * t + B₀ idx.1.1 ∧
        ¬ rComp idx ^ (V.factorization idx.1.2 + 1) ∣ A₀ idx.1.1 * t + B₀ idx.1.1 := by
    intro idx
    have hp := (hrComp idx).2
    have hgt : A₀ idx.1.1 < rComp idx :=
      ((le_sup (mem_univ idx.1.1)).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt
        (hrComp idx).1
    exact exists_exact_prime_pow_root hp fun hd =>
      absurd (Nat.le_of_dvd (hA₀_pos idx.1.1) hd) (not_le.mpr hgt)
  let mC : InactIdx → ℕ := fun idx => rComp idx ^ (V.factorization idx.1.2 + 1)
  let rC : InactIdx → ℕ := fun idx => Classical.choose (hrComp_local idx)
  obtain ⟨t₁, ht₁⟩ := exists_crt_finset (univ : Finset InactIdx) mC rC
    (fun idx _ => pow_pos (hrComp idx).2.pos _)
    (fun i₁ _ i₂ _ hne => (((hrComp i₁).2.coprime_iff_not_dvd.mpr fun hd =>
      hne (hrComp_inj (((hrComp i₂).2.dvd_iff_eq (hrComp i₁).2.ne_one).mp hd).symm)).pow _ _))
  let Q₁ : ℕ := ∏ idx : InactIdx, mC idx
  have hQ₁_pos : 0 < Q₁ := prod_pos fun idx _ => pow_pos (hrComp idx).2.pos _
  have ht₁_spec : ∀ (t : ℕ) (idx : InactIdx),
      rComp idx ^ V.factorization idx.1.2 ∣ A₀ idx.1.1 * (Q₁ * t + t₁) + B₀ idx.1.1 ∧
      ¬ rComp idx ^ (V.factorization idx.1.2 + 1) ∣ A₀ idx.1.1 * (Q₁ * t + t₁) + B₀ idx.1.1 ∧
      (∀ k : Fin K, k ≠ idx.1.1 → ¬ rComp idx ∣ A₀ k * (Q₁ * t + t₁) + B₀ k) := by
    intro t idx
    have hmod : Q₁ * t + t₁ ≡ rC idx [MOD mC idx] := by
      rcases dvd_prod_of_mem mC (mem_univ idx) with ⟨c, hc⟩
      have h1 : Q₁ * t + t₁ ≡ t₁ [MOD mC idx] :=
        Nat.modEq_iff_dvd.mpr ⟨-(c * t : ℤ), by dsimp only [Q₁]; rw [hc]; push_cast; ring⟩
      exact h1.trans (ht₁ idx (mem_univ idx))
    obtain ⟨hd1, hnd1⟩ := Classical.choose_spec (hrComp_local idx) (Q₁ * t + t₁) hmod
    refine ⟨hd1, hnd1, fun k hk => ?_⟩
    have he_pos : 1 ≤ V.factorization idx.1.2 :=
      (Nat.mem_primeFactors.mp (hinact idx).1).1.factorization_pos_of_dvd hV_pos.ne'
        (Nat.mem_primeFactors.mp (hinact idx).1).2.1
    have hpd : rComp idx ∣ A₀ idx.1.1 * (Q₁ * t + t₁) + B₀ idx.1.1 :=
      (dvd_pow_self _ (by omega)).trans hd1
    have hgt : Int.natAbs ((A₀ idx.1.1 : ℤ) * B₀ k - (A₀ k : ℤ) * B₀ idx.1.1) < rComp idx :=
      ((le_sup (f := fun p : Fin K × Fin K => Int.natAbs ((A₀ p.1 : ℤ) * B₀ p.2 - (A₀ p.2 : ℤ) * B₀ p.1))
        (mem_univ (idx.1.1, k))).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
        (hrComp idx).1
    exact not_dvd_of_cross_det hpd hgt (hA₀_det idx.1.1 k hk.symm)
  let Rcomp : Fin K → ℕ := fun k =>
    ∏ idx ∈ (univ : Finset InactIdx).filter (fun idx => idx.1.1 = k),
      rComp idx ^ V.factorization idx.1.2
  have hRcomp_pos : ∀ k, 0 < Rcomp k := fun k =>
    prod_pos fun idx _ => pow_pos (hrComp idx).2.pos _
  have hRcomp_dvd_Q₁ : ∀ k, Rcomp k ∣ Q₁ := fun k =>
    calc Rcomp k ∣ ∏ idx ∈ univ.filter (fun idx : InactIdx => idx.1.1 = k), mC idx :=
          prod_dvd_prod_of_dvd _ _ fun idx _ => pow_dvd_pow _ (Nat.le_succ _)
      _ ∣ Q₁ := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hRcomp_dvd_H₀ : ∀ k t, Rcomp k ∣ A₀ k * (Q₁ * t + t₁) + B₀ k := fun k t => by
    apply prod_dvd_of_nat_coprime
    · intro i₁ _ i₂ _ hne
      exact ((((hrComp i₁).2.coprime_iff_not_dvd.mpr fun hd =>
        hne (hrComp_inj (((hrComp i₂).2.dvd_iff_eq (hrComp i₁).2.ne_one).mp hd).symm)).pow _ _))
    · intro idx hidx
      have hk : idx.1.1 = k := (mem_filter.mp hidx).2
      simpa [hk] using (ht₁_spec t idx).1
  let A₁ : Fin K → ℕ := fun k => A₀ k * (Q₁ / Rcomp k)
  let B₁ : Fin K → ℕ := fun k => (A₀ k * t₁ + B₀ k) / Rcomp k
  have hH₁_mul : ∀ k t, Rcomp k * (A₁ k * t + B₁ k) = A₀ k * (Q₁ * t + t₁) + B₀ k := by
    intro k t
    have h1 : Rcomp k * (Q₁ / Rcomp k) = Q₁ := Nat.mul_div_cancel' (hRcomp_dvd_Q₁ k)
    have h2 : Rcomp k * B₁ k = A₀ k * t₁ + B₀ k :=
      Nat.mul_div_cancel' (by simpa using hRcomp_dvd_H₀ k 0)
    calc Rcomp k * (A₁ k * t + B₁ k)
        = A₀ k * (Rcomp k * (Q₁ / Rcomp k)) * t + Rcomp k * B₁ k := by dsimp only [A₁]; ring
      _ = A₀ k * (Q₁ * t + t₁) + B₀ k := by rw [h1, h2]; ring
  have hA₁_pos : ∀ k, 0 < A₁ k := fun k => mul_pos (hA₀_pos k)
    (Nat.div_pos (Nat.le_of_dvd hQ₁_pos (hRcomp_dvd_Q₁ k)) (hRcomp_pos k))
  have hB₁_pos : ∀ k, 0 < B₁ k := fun k =>
    Nat.div_pos (Nat.le_of_dvd (by have := hB₀_pos k; omega) (by simpa using hRcomp_dvd_H₀ k 0))
      (hRcomp_pos k)
  have hP_dvd_A₁ : ∀ k, P ∣ A₁ k := fun k => dvd_mul_of_dvd_left (hP_dvd_A₀ k) _
  have hH₁_cop_R : ∀ k t, Nat.Coprime (A₁ k * t + B₁ k) (Rcomp k) := by
    intro k t
    refine Nat.Coprime.prod_right fun idx hidx => ?_
    have hk : idx.1.1 = k := (mem_filter.mp hidx).2
    refine (((hrComp idx).2.coprime_iff_not_dvd.mpr fun hd => ?_).symm).pow_right _
    have h1 : rComp idx ^ V.factorization idx.1.2 ∣ Rcomp k := dvd_prod_of_mem _ hidx
    have h2 : rComp idx ^ (V.factorization idx.1.2 + 1) ∣ A₀ k * (Q₁ * t + t₁) + B₀ k := by
      rw [← hH₁_mul k t, pow_succ]; exact mul_dvd_mul h1 hd
    exact (ht₁_spec t idx).2.1 (by simpa [hk] using h2)
  have hA₁_cop_B₁ : ∀ k, Nat.Coprime (A₁ k) (B₁ k) := by
    intro k
    refine Nat.coprime_of_dvd' fun q hqp hqA hqB => ?_
    have hqH₀ : q ∣ A₀ k * (Q₁ * 0 + t₁) + B₀ k := by
      rw [← hH₁_mul k 0]; simp; exact dvd_mul_of_dvd_right hqB _
    rcases hqp.dvd_mul.mp hqA with hqA₀ | hqQ₁
    · have hqPSV : q ∣ P * S * V := by
        have hqA₀' : q ∣ P ^ expA k * S ^ (N - expA k) * Q₀ :=
          hqA₀.trans (mul_dvd_mul_left _ (Nat.div_dvd_of_dvd (hD_dvd_Q₀ k)))
        rcases hqp.dvd_mul.mp hqA₀' with hqPS | hqQ
        · rcases hqp.dvd_mul.mp hqPS with h1 | h2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hqp.dvd_of_dvd_pow h1) S) V
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hqp.dvd_of_dvd_pow h2) P) V
        · rcases hqp.dvd_mul.mp hqQ with hPS | hMV
          · exact dvd_mul_of_dvd_left hPS V
          · rw [Prime.dvd_finsetProd_iff hqp.prime] at hMV
            rcases hMV with ⟨r, hr, hdr⟩
            have hqr : q = r := (((Nat.mem_primeFactors.mp hr).1.dvd_iff_eq hqp.ne_one).mp
              (hqp.dvd_of_dvd_pow hdr)).symm
            exact dvd_mul_of_dvd_right (hqr ▸ (Nat.mem_primeFactors.mp hr).2.1) _
      exact (hH₀_cop_PSV k t₁).gcd_eq_one ▸ Nat.dvd_gcd (by simpa using hqH₀) hqPSV
    · have hqQ₁' : q ∣ Q₁ := hqQ₁.trans (Nat.div_dvd_of_dvd (hRcomp_dvd_Q₁ k))
      rw [Prime.dvd_finsetProd_iff hqp.prime] at hqQ₁'
      rcases hqQ₁' with ⟨idx, _, hd⟩
      have hqeq : q = rComp idx :=
        (((hrComp idx).2.dvd_iff_eq hqp.ne_one).mp (hqp.dvd_of_dvd_pow hd)).symm
      subst hqeq
      by_cases hk : idx.1.1 = k
      · have hmem : idx ∈ univ.filter (fun idx : InactIdx => idx.1.1 = k) :=
          mem_filter.mpr ⟨mem_univ idx, hk⟩
        have h1 : rComp idx ∣ Rcomp k :=
          (dvd_pow_self _ (Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp (hinact idx).1).1
            hV_pos.ne' (Nat.mem_primeFactors.mp (hinact idx).1).2.1).ne').trans (dvd_prod_of_mem _ hmem)
        have hcop' := hH₁_cop_R k 0
        simp only [mul_zero, zero_add] at hcop'
        exact hcop'.gcd_eq_one ▸ Nat.dvd_gcd hqB h1
      · exact absurd hqH₀ ((ht₁_spec 0 idx).2.2 k (Ne.symm hk))
  have hA₁_det : ∀ i j : Fin K, i ≠ j → (A₁ i : ℤ) * B₁ j - (A₁ j : ℤ) * B₁ i ≠ 0 := by
    intro i j hij h0
    have hmul : (Rcomp i : ℤ) * (Rcomp j : ℤ) * ((A₁ i : ℤ) * B₁ j - (A₁ j : ℤ) * B₁ i) =
        (Q₁ : ℤ) * ((A₀ i : ℤ) * B₀ j - (A₀ j : ℤ) * B₀ i) := by
      have hRi : (Rcomp i : ℤ) * A₁ i = (A₀ i : ℤ) * Q₁ := by
        have := Nat.mul_div_cancel' (hRcomp_dvd_Q₁ i)
        dsimp only [A₁]; exact_mod_cast (show Rcomp i * (A₀ i * (Q₁ / Rcomp i)) = A₀ i * Q₁ by
          rw [← mul_assoc, mul_comm (Rcomp i), mul_assoc, this])
      have hRj : (Rcomp j : ℤ) * A₁ j = (A₀ j : ℤ) * Q₁ := by
        have := Nat.mul_div_cancel' (hRcomp_dvd_Q₁ j)
        dsimp only [A₁]; exact_mod_cast (show Rcomp j * (A₀ j * (Q₁ / Rcomp j)) = A₀ j * Q₁ by
          rw [← mul_assoc, mul_comm (Rcomp j), mul_assoc, this])
      have hBi : (Rcomp i : ℤ) * B₁ i = (A₀ i : ℤ) * t₁ + B₀ i := by
        have := hH₁_mul i 0; simp at this; exact_mod_cast this
      have hBj : (Rcomp j : ℤ) * B₁ j = (A₀ j : ℤ) * t₁ + B₀ j := by
        have := hH₁_mul j 0; simp at this; exact_mod_cast this
      calc (Rcomp i : ℤ) * (Rcomp j : ℤ) * ((A₁ i : ℤ) * B₁ j - (A₁ j : ℤ) * B₁ i)
          = ((Rcomp i : ℤ) * A₁ i) * ((Rcomp j : ℤ) * B₁ j) -
            ((Rcomp j : ℤ) * A₁ j) * ((Rcomp i : ℤ) * B₁ i) := by ring
        _ = _ := by rw [hRi, hRj, hBi, hBj]; ring
    rw [h0, mul_zero] at hmul
    exact hA₀_det i j hij ((mul_eq_zero.mp hmul.symm).resolve_left (Nat.cast_ne_zero.mpr hQ₁_pos.ne'))
  -- Step 6: Candidate `x(i, j, t) = C(i, j) * t + X₀(i, j)` and Funnel CRT
  let αMul : Fin K → Fin K → ℕ := fun i j => P ^ (expA j - expA i) * (D i / u i j) * Rcomp i
  let Cij : Fin K → Fin K → ℕ := fun i j => αMul i j * A₁ i
  let X₀ : Fin K → Fin K → ℕ := fun i j => αMul i j * B₁ i
  have hCij_pos : ∀ i j : Fin K, i < j → 0 < Cij i j := fun i j hij =>
    mul_pos (mul_pos (mul_pos (pow_pos hP_pos _)
      (Nat.div_pos (Nat.le_of_dvd (hD_pos i) (hu_dvd_D i j hij).1) (hu_pos i j hij)))
      (hRcomp_pos i)) (hA₁_pos i)
  have hX₀_gt : ∀ i j : Fin K, i < j → M' + 2 ≤ X₀ i j := fun i j hij => by
    have hP_gt : M' + 2 ≤ P ^ (expA j - expA i) := by
      have hc1 : 1 ≤ expA j - expA i := by have := hexp_mono hij; omega
      have hP_ge : M' + 2 ≤ P := by
        -- `P = ∏_{p ≤ M'} p` and `M' ≥ 4` (since `K ≥ 2`, `M' ≥ K + 2 ≥ 4`)
        have h23 : 2 * 3 ∣ P := by
          have h2 : 2 ∣ P := hprimeP 2 (by omega) Nat.prime_two
          have h3 : 3 ∣ P := hprimeP 3 (by omega) Nat.prime_three
          exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
        by_cases hM'4 : M' = 4
        · have := Nat.le_of_dvd hP_pos h23; omega
        · obtain ⟨r, hrp, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (M' / 2) (by omega)
          have hrP : r ∣ P := hprimeP r (by omega) hrp
          have hr_gt : 3 ≤ r := by omega
          by_cases hr3 : r = 3
          · have : M' = 5 := by omega
            have h5 : 5 ∣ P := hprimeP 5 (by omega) (by decide)
            have h30 : 6 * 5 ∣ P := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h23 h5
            have := Nat.le_of_dvd hP_pos h30; omega
          · have hcop6 : Nat.Coprime 6 r := by
              refine Nat.Coprime.mul_left (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => ?_)
                (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => ?_)
              · have := (hrp.dvd_iff_eq Nat.prime_two.ne_one).mp h; omega
              · exact hr3 ((hrp.dvd_iff_eq Nat.prime_three.ne_one).mp h)
            have := Nat.le_of_dvd hP_pos (hcop6.mul_dvd_of_dvd_of_dvd h23 hrP)
            omega
      exact hP_ge.trans (Nat.le_self_pow (by omega) P)
    have hrest : 1 ≤ (D i / u i j) * Rcomp i * B₁ i :=
      mul_pos (mul_pos (Nat.div_pos (Nat.le_of_dvd (hD_pos i) (hu_dvd_D i j hij).1)
        (hu_pos i j hij)) (hRcomp_pos i)) (hB₁_pos i)
    calc M' + 2 ≤ P ^ (expA j - expA i) * 1 := by omega
      _ ≤ P ^ (expA j - expA i) * ((D i / u i j) * Rcomp i * B₁ i) :=
          Nat.mul_le_mul_left _ hrest
      _ = X₀ i j := by dsimp only [X₀, αMul]; ring
  have hx_eq_L : ∀ (i j : Fin K) (t : ℕ), i < j →
      u i j * (Cij i j * t + X₀ i j) =
        P ^ (expA j - expA i) * L i (Q₀ * (Q₁ * t + t₁) + s₀) := by
    intro i j t hij
    have hD_eq : u i j * (D i / u i j) = D i := Nat.mul_div_cancel' (hu_dvd_D i j hij).1
    calc u i j * (Cij i j * t + X₀ i j)
        = P ^ (expA j - expA i) * (u i j * (D i / u i j)) * (Rcomp i * (A₁ i * t + B₁ i)) := by
          dsimp only [Cij, X₀, αMul]; ring
      _ = P ^ (expA j - expA i) * (D i * (A₀ i * (Q₁ * t + t₁) + B₀ i)) := by
          rw [hD_eq, hH₁_mul]; ring
      _ = P ^ (expA j - expA i) * L i (Q₀ * (Q₁ * t + t₁) + s₀) := by rw [hH₀_mul]
  -- Cross-determinant `(Cij i j) * B₁ k - A₁ k * (X₀ i j - l) ≠ 0` for all `i < j`, `1 ≤ l ≤ M'`, `k`
  have hfunnel_H₁_det : ∀ (i j k : Fin K) (l : ℕ), i < j → 1 ≤ l → l ≤ M' →
      (Cij i j : ℤ) * B₁ k - (A₁ k : ℤ) * ((X₀ i j - l : ℕ) : ℤ) ≠ 0 := by
    intro i j k l hij hl1 hlM h0
    have hl_le : l ≤ X₀ i j := by have := hX₀_gt i j hij; omega
    have hmul : (u i j : ℤ) * (D k : ℤ) * (Rcomp k : ℤ) *
          ((Cij i j : ℤ) * B₁ k - (A₁ k : ℤ) * ((X₀ i j - l : ℕ) : ℤ)) =
        (Q₀ : ℤ) * (Q₁ : ℤ) *
          ((P : ℤ) ^ expA j * (S : ℤ) ^ (N - expA i) +
            ((l : ℤ) * (u i j : ℤ) - (P : ℤ) ^ (expA j - expA i)) *
              (P : ℤ) ^ expA k * (S : ℤ) ^ (N - expA k)) := by
      have hRkA : (D k : ℤ) * ((Rcomp k : ℤ) * A₁ k) =
          (P : ℤ) ^ expA k * (S : ℤ) ^ (N - expA k) * Q₀ * Q₁ := by
        have h1 : Rcomp k * A₁ k = A₀ k * Q₁ := by
          dsimp only [A₁]
          rw [← mul_assoc, mul_comm (Rcomp k), mul_assoc, Nat.mul_div_cancel' (hRcomp_dvd_Q₁ k)]
        have h2 : D k * A₀ k = P ^ expA k * S ^ (N - expA k) * Q₀ := by
          dsimp only [A₀]
          rw [← mul_assoc, mul_comm (D k), mul_assoc, Nat.mul_div_cancel' (hD_dvd_Q₀ k)]
        have h3 : D k * (Rcomp k * A₁ k) = P ^ expA k * S ^ (N - expA k) * Q₀ * Q₁ := by
          rw [h1, ← mul_assoc, h2]
        exact_mod_cast h3
      have hRkB : (D k : ℤ) * ((Rcomp k : ℤ) * B₁ k) =
          (P : ℤ) ^ expA k * (S : ℤ) ^ (N - expA k) * (Q₀ * t₁ + s₀) + 1 := by
        have h1 := hH₁_mul k 0; simp only [mul_zero, zero_add] at h1
        have h2 := hH₀_mul k t₁
        have h3 : D k * (Rcomp k * B₁ k) = L k (Q₀ * t₁ + s₀) := by rw [h1, h2]
        dsimp only [L] at h3; exact_mod_cast h3
      have huC : (u i j : ℤ) * Cij i j =
          (P : ℤ) ^ expA j * (S : ℤ) ^ (N - expA i) * Q₀ * Q₁ := by
        have h1 := hx_eq_L i j 1 hij
        have h0' := hx_eq_L i j 0 hij
        simp only [mul_one, mul_zero, zero_add] at h1 h0'
        have hsub : u i j * Cij i j =
            P ^ (expA j - expA i) * (P ^ expA i * S ^ (N - expA i) * (Q₀ * Q₁)) := by
          have hz1 : (u i j : ℤ) * (Cij i j + X₀ i j) =
              (P : ℤ) ^ (expA j - expA i) * ((L i (Q₀ * (Q₁ + t₁) + s₀) : ℕ) : ℤ) := by
            exact_mod_cast h1
          have hz0 : (u i j : ℤ) * X₀ i j =
              (P : ℤ) ^ (expA j - expA i) * ((L i (Q₀ * t₁ + s₀) : ℕ) : ℤ) := by
            exact_mod_cast h0'
          have hzd : (u i j : ℤ) * Cij i j =
              (P : ℤ) ^ (expA j - expA i) * ((P : ℤ) ^ expA i * (S : ℤ) ^ (N - expA i) * (Q₀ * Q₁)) := by
            dsimp only [L] at hz1 hz0; push_cast at hz1 hz0; linear_combination hz1 - hz0
          exact_mod_cast hzd
        have hpe : P ^ (expA j - expA i) * P ^ expA i = P ^ expA j := by
          rw [← pow_add, Nat.sub_add_cancel (hexp_mono hij).le]
        have hfin : u i j * Cij i j = P ^ expA j * S ^ (N - expA i) * Q₀ * Q₁ := by
          calc u i j * Cij i j
              = (P ^ (expA j - expA i) * P ^ expA i) * S ^ (N - expA i) * Q₀ * Q₁ := by rw [hsub]; ring
            _ = _ := by rw [hpe]
        exact_mod_cast hfin
      have huX : (u i j : ℤ) * X₀ i j =
          (P : ℤ) ^ expA j * (S : ℤ) ^ (N - expA i) * (Q₀ * t₁ + s₀) +
            (P : ℤ) ^ (expA j - expA i) := by
        have h0' := hx_eq_L i j 0 hij; simp only [mul_zero, zero_add] at h0'
        have hpe : P ^ (expA j - expA i) * P ^ expA i = P ^ expA j := by
          rw [← pow_add, Nat.sub_add_cancel (hexp_mono hij).le]
        dsimp only [L] at h0'
        have hfin : u i j * X₀ i j =
            P ^ expA j * S ^ (N - expA i) * (Q₀ * t₁ + s₀) + P ^ (expA j - expA i) := by
          calc u i j * X₀ i j
              = (P ^ (expA j - expA i) * P ^ expA i) * S ^ (N - expA i) * (Q₀ * t₁ + s₀) +
                P ^ (expA j - expA i) := by rw [h0']; ring
            _ = _ := by rw [hpe]
        exact_mod_cast hfin
      rw [Nat.cast_sub hl_le]
      calc (u i j : ℤ) * (D k : ℤ) * (Rcomp k : ℤ) *
            ((Cij i j : ℤ) * B₁ k - (A₁ k : ℤ) * ((X₀ i j : ℤ) - l))
          = ((u i j : ℤ) * Cij i j) * ((D k : ℤ) * ((Rcomp k : ℤ) * B₁ k)) -
            ((D k : ℤ) * ((Rcomp k : ℤ) * A₁ k)) * ((u i j : ℤ) * X₀ i j - (l : ℤ) * u i j) := by ring
        _ = _ := by rw [huC, hRkB, hRkA, huX]; ring
    rw [h0, mul_zero] at hmul
    -- Show RHS is strictly positive since `S > 2 * (M' + 2) * P`!
    have hlu_pos : (P : ℤ) ^ (expA j - expA i) < (l : ℤ) * (u i j : ℤ) := by
      set c := expA j - expA i
      have hc1 : 1 ≤ c := by have := hexp_mono hij; omega
      have hSc : (2 * (M' + 2)) * P ^ c < S ^ c := by
        calc 2 * (M' + 2) * P ^ c
            ≤ (2 * (M' + 2)) ^ c * P ^ c :=
              Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
          _ = (2 * (M' + 2) * P) ^ c := (Nat.mul_pow _ _ _).symm
          _ < S ^ c := Nat.pow_lt_pow_left hPS_big (by omega)
      have hu_gt : (M' + 2) * P ^ c < u i j := by
        have h1 : (M' + 2) * P ^ c + P ^ c < S ^ c := by
          refine lt_of_le_of_lt ?_ hSc
          rw [show (M' + 2) * P ^ c + P ^ c = (M' + 3) * P ^ c by ring]
          exact Nat.mul_le_mul_right _ (by omega)
        exact Nat.lt_sub_of_add_lt h1
      have hnat : P ^ c < l * u i j := by
        calc P ^ c < (M' + 2) * P ^ c := lt_mul_of_one_lt_left (pow_pos hP_pos c) (by omega)
          _ < 1 * u i j := by simpa using hu_gt
          _ ≤ l * u i j := Nat.mul_le_mul_right _ hl1
      exact_mod_cast hnat
    have hPpos_z : (0 : ℤ) < (P : ℤ) := Nat.cast_pos.mpr hP_pos
    have hSpos_z : (0 : ℤ) < (S : ℤ) := Nat.cast_pos.mpr hS_pos
    have hterm1 : (0 : ℤ) < (P : ℤ) ^ expA j * (S : ℤ) ^ (N - expA i) := by positivity
    have hterm2 : (0 : ℤ) < ((l : ℤ) * (u i j : ℤ) - (P : ℤ) ^ (expA j - expA i)) *
        (P : ℤ) ^ expA k * (S : ℤ) ^ (N - expA k) :=
      mul_pos (mul_pos (by linarith) (by positivity)) (by positivity)
    have hrhs_pos : (0 : ℤ) < (Q₀ : ℤ) * (Q₁ : ℤ) *
        ((P : ℤ) ^ expA j * (S : ℤ) ^ (N - expA i) +
          ((l : ℤ) * (u i j : ℤ) - (P : ℤ) ^ (expA j - expA i)) *
            (P : ℤ) ^ expA k * (S : ℤ) ^ (N - expA k)) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hQ₀_pos) (Nat.cast_pos.mpr hQ₁_pos)) (by linarith)
    linarith
  -- Step 6b: Choose funnel primes `πF` (independent of `E₀`!), then `E₀`, then single CRT!
  let funSet : Finset (Fin K × Fin K × ℕ) := (univ ×ˢ (univ ×ˢ Icc 1 M')).filter fun x => x.1 < x.2.1
  let funSet0 : Finset (Fin K × Fin K × ℕ) := (univ ×ˢ (univ ×ˢ Icc 0 M')).filter fun x => x.1 < x.2.1
  let FunIdx := { x : Fin K × Fin K × ℕ // x ∈ funSet }
  let FunIdx0 := { x : Fin K × Fin K × ℕ // x ∈ funSet0 }
  have hfun : ∀ f : FunIdx, f.1.1 < f.1.2.1 ∧ 1 ≤ f.1.2.2 ∧ f.1.2.2 ≤ M' := fun f => by
    rcases mem_filter.mp f.2 with ⟨hp, hlt⟩
    rcases mem_Icc.mp (mem_product.mp (mem_product.mp hp).2).2 with ⟨h1, h2⟩
    exact ⟨hlt, h1, h2⟩
  have hfun0 : ∀ f0 : FunIdx0, f0.1.1 < f0.1.2.1 ∧ f0.1.2.2 ≤ M' := fun f0 => by
    rcases mem_filter.mp f0.2 with ⟨hp, hlt⟩
    exact ⟨hlt, (mem_Icc.mp (mem_product.mp (mem_product.mp hp).2).2).2⟩
  let dFun : FunIdx0 → ℕ := fun x => X₀ x.1.1 x.1.2.1 - x.1.2.2
  let cFun : FunIdx0 → ℕ := fun x => Cij x.1.1 x.1.2.1
  let maxCA : ℕ := max (univ.sup A₁) ((univ : Finset FunIdx0).sup cFun)
  let maxDet1 : ℕ := (univ : Finset (Fin K × Fin K)).sup fun p =>
    Int.natAbs ((A₁ p.1 : ℤ) * B₁ p.2 - (A₁ p.2 : ℤ) * B₁ p.1)
  let maxDetFH : ℕ := (univ : Finset (FunIdx × Fin K)).sup fun p =>
    Int.natAbs ((Cij p.1.1.1 p.1.1.2.1 : ℤ) * B₁ p.2 -
      (A₁ p.2 : ℤ) * ((X₀ p.1.1.1 p.1.1.2.1 - p.1.1.2.2 : ℕ) : ℤ))
  let maxDetFF : ℕ := (univ : Finset (FunIdx × FunIdx0)).sup fun p =>
    Int.natAbs ((Cij p.1.1.1 p.1.1.2.1 : ℤ) * (dFun p.2 : ℤ) -
      (cFun p.2 : ℤ) * ((X₀ p.1.1.1 p.1.1.2.1 - p.1.1.2.2 : ℕ) : ℤ))
  let bound2 : ℕ := max (max (max (P * S * V) (32 * (Fintype.card FunIdx0 + 1))) maxCA) (max maxDet1 (max maxDetFH maxDetFF))
  obtain ⟨piF, hpiF, hpiF_inj⟩ := exists_distinct_primes_fintype (α := FunIdx) bound2
  let p₀ : ℕ := max bound2 ((univ : Finset FunIdx).sup piF)
  -- Choose `E₀ ≥ 25` with `2^H > maxCA` and `2^(H - 1) > |FunIdx0|`, `E₀ = 2 * H + 2`
  let Hexp : ℕ := max 25 (max (maxCA + 1) (Fintype.card FunIdx0 + 2))
  let E₀ : ℕ := 2 * Hexp + 2
  have hE₀_25 : 25 ≤ E₀ := by omega
  have hpowH_gt_CA : ∀ q : ℕ, 2 ≤ q → maxCA < q ^ Hexp := fun q hq =>
    calc maxCA < Hexp := by omega
      _ < 2 ^ Hexp := Nat.lt_two_pow_self
      _ ≤ q ^ Hexp := Nat.pow_le_pow_left hq Hexp
  have hpowH_gt_card : ∀ q : ℕ, 2 ≤ q → Fintype.card FunIdx0 < q ^ (Hexp + 1) := fun q hq =>
    calc Fintype.card FunIdx0 < Hexp + 1 := by omega
      _ < 2 ^ (Hexp + 1) := Nat.lt_two_pow_self
      _ ≤ q ^ (Hexp + 1) := Nat.pow_le_pow_left hq (Hexp + 1)
  let idxEquiv := Fintype.equivFin FunIdx
  let expF : FunIdx → ℕ := fun f => E₀ + idxEquiv f
  -- First CRT layer: for each `f : FunIdx`, modulo `piF f ^ (expF f + 1)`
  have hpiF_local : ∀ f : FunIdx,
      ∃ r : ℕ, ∀ t : ℕ, t ≡ r [MOD piF f ^ (expF f + 1)] →
        piF f ^ expF f ∣ Cij f.1.1 f.1.2.1 * t + (X₀ f.1.1 f.1.2.1 - f.1.2.2) ∧
        ¬ piF f ^ (expF f + 1) ∣ Cij f.1.1 f.1.2.1 * t + (X₀ f.1.1 f.1.2.1 - f.1.2.2) := by
    intro f
    let f0 : FunIdx0 := ⟨f.1, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨Nat.zero_le _, (hfun f).2.2⟩⟩⟩, (hfun f).1⟩⟩
    have hgt : Cij f.1.1 f.1.2.1 < piF f :=
      ((le_sup (f := cFun) (mem_univ f0)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans_lt
        (hpiF f).1
    exact exists_exact_prime_pow_root (hpiF f).2 fun hd =>
      absurd (Nat.le_of_dvd (hCij_pos f.1.1 f.1.2.1 (hfun f).1) hd) (not_le.mpr hgt)
  -- Second CRT layer: every prime `q ≤ p₀` NOT in `range piF`, modulo `q ^ E₀`
  let smallQ : Finset ℕ := ((Icc 1 p₀).filter Nat.Prime).filter
    fun q => ∀ f : FunIdx, piF f ≠ q
  have hsmallQ_local : ∀ q ∈ smallQ,
      ∃ r : ℕ, ∀ t : ℕ, t ≡ r [MOD q ^ E₀] →
        (∀ k : Fin K, ¬ q ∣ A₁ k * t + B₁ k) ∧
        (∀ f0 : FunIdx0, ¬ q ^ E₀ ∣ cFun f0 * t + dFun f0) := by
    intro q hq
    have hqp : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2
    have hq2 : 2 ≤ q := hqp.two_le
    by_cases hqA : q ≤ M'
    · have hqAll : ∀ (k : Fin K) (t : ℕ), ¬ q ∣ A₁ k * t + B₁ k := fun k t hd => by
        have hqAk : q ∣ A₁ k := (hprimeP q hqA hqp).trans (hP_dvd_A₁ k)
        have hqBk : q ∣ B₁ k := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hqAk t)).mpr hd
        exact hqp.not_dvd_one ((hA₁_cop_B₁ k).gcd_eq_one ▸ Nat.dvd_gcd hqAk hqBk)
      let bad : Finset ℕ := (univ : Finset FunIdx0).biUnion fun f0 =>
        (range (q ^ E₀)).filter fun r => q ^ E₀ ∣ cFun f0 * r + dFun f0
      have hcard_lt : bad.card < (range (q ^ E₀)).card := by
        refine card_biUnion_le.trans_lt ?_
        have h1 : ∀ f0 ∈ (univ : Finset FunIdx0),
            ((range (q ^ E₀)).filter fun r => q ^ E₀ ∣ cFun f0 * r + dFun f0).card ≤ q ^ Hexp := by
          intro f0 _
          have hc_pos : 0 < cFun f0 := hCij_pos f0.1.1 f0.1.2.1 (hfun0 f0).1
          have hc_lt : cFun f0 < q ^ Hexp :=
            (le_sup (f := cFun) (mem_univ f0)).trans (le_max_right _ _) |>.trans_lt
              (hpowH_gt_CA q hq2)
          exact card_mod_prime_pow_le hqp hc_pos hc_lt (by omega)
        calc ∑ f0 ∈ (univ : Finset FunIdx0),
              ((range (q ^ E₀)).filter fun r => q ^ E₀ ∣ cFun f0 * r + dFun f0).card
            ≤ ∑ _f0 ∈ (univ : Finset FunIdx0), q ^ Hexp := sum_le_sum h1
          _ = Fintype.card FunIdx0 * q ^ Hexp := by simp
          _ < q ^ (Hexp + 1) * q ^ Hexp :=
              Nat.mul_lt_mul_of_pos_right (hpowH_gt_card q hq2) (pow_pos hqp.pos Hexp)
          _ ≤ q ^ E₀ := by rw [← pow_add]; exact Nat.pow_le_pow_right hqp.pos (by omega)
          _ = (range (q ^ E₀)).card := (card_range _).symm
      obtain ⟨r, hr_mem, hr_not⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨r, fun t ht => ⟨fun k => hqAll k t, fun f0 hd => hr_not ?_⟩⟩
      have hmod : cFun f0 * t + dFun f0 ≡ cFun f0 * r + dFun f0 [MOD q ^ E₀] :=
        (ht.mul_left _).add_right _
      have hdr : q ^ E₀ ∣ cFun f0 * r + dFun f0 :=
        Nat.dvd_of_mod_eq_zero (hmod.symm.trans hd.modEq_zero_nat)
      exact mem_biUnion.mpr ⟨f0, mem_univ f0, mem_filter.mpr ⟨hr_mem, hdr⟩⟩
    · -- `¬ q ∣ prodA₁`: then `q > M' > K`, pick `r₀ ∈ range q` avoiding all `k : Fin K`,
      -- then pick lift `r = r₀ + q * z` with `z ∈ range (q ^ (E₀ - 1))` avoiding all `f0`!
      push Not at hqA
      have hqK : K < q := by omega
      have hex_r₀ : ∃ r₀ ∈ range q, ∀ k : Fin K, ¬ q ∣ A₁ k * r₀ + B₁ k := by
        let bad0 : Finset ℕ := (univ : Finset (Fin K)).biUnion fun k =>
          (range q).filter fun r₀ => q ∣ A₁ k * r₀ + B₁ k
        have hlt : bad0.card < (range q).card := by
          refine card_biUnion_le.trans_lt ?_
          have hle1 : ∀ k ∈ (univ : Finset (Fin K)),
              ((range q).filter fun r₀ => q ∣ A₁ k * r₀ + B₁ k).card ≤ 1 := by
            intro k _
            refine card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
            have hd₁ := (mem_filter.mp hr₁).2
            by_cases hqAk : q ∣ A₁ k
            · have hqBk : q ∣ B₁ k := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hqAk r₁)).mpr hd₁
              exact absurd ((hA₁_cop_B₁ k).gcd_eq_one ▸ Nat.dvd_gcd hqAk hqBk) hqp.not_dvd_one
            · have hcop : Nat.Coprime (A₁ k) q := (hqp.coprime_iff_not_dvd.mpr hqAk).symm
              have hd₂ := (mem_filter.mp hr₂).2
              have hdiff : (q : ℤ) ∣ (A₁ k : ℤ) * ((r₁ : ℤ) - r₂) := by
                have := dvd_sub (Int.natCast_dvd_natCast.mpr hd₁) (Int.natCast_dvd_natCast.mpr hd₂)
                rwa [show ((A₁ k * r₁ + B₁ k : ℕ) : ℤ) - (A₁ k * r₂ + B₁ k : ℕ) =
                  (A₁ k : ℤ) * ((r₁ : ℤ) - r₂) by push_cast; ring] at this
              have hdn : q ∣ A₁ k * Int.natAbs ((r₁ : ℤ) - r₂) := by
                rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Int.natCast_natAbs]
                rw [← abs_of_nonneg (Int.natCast_nonneg (A₁ k)), ← abs_mul, dvd_abs]; exact hdiff
              have hqr : q ∣ Int.natAbs ((r₁ : ℤ) - r₂) := hcop.symm.dvd_of_dvd_mul_left hdn
              have hl₁ := mem_range.mp (mem_filter.mp hr₁).1
              have hl₂ := mem_range.mp (mem_filter.mp hr₂).1
              by_contra hne
              exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hqr) (by omega)
          calc ∑ k : Fin K, ((range q).filter fun r₀ => q ∣ A₁ k * r₀ + B₁ k).card
              ≤ ∑ _k : Fin K, 1 := sum_le_sum hle1
            _ = K := by simp
            _ < (range q).card := by simpa using hqK
        obtain ⟨r₀, hr₀, hnb⟩ := exists_mem_notMem_of_card_lt_card hlt
        exact ⟨r₀, hr₀, fun k hd => hnb (mem_biUnion.mpr ⟨k, mem_univ k, mem_filter.mpr ⟨hr₀, hd⟩⟩)⟩
      rcases hex_r₀ with ⟨r₀, hr₀_lt, hr₀_ok⟩
      have hr₀_q : r₀ < q := mem_range.mp hr₀_lt
      let badZ : Finset ℕ := (univ : Finset FunIdx0).biUnion fun f0 =>
        (range (q ^ (E₀ - 1))).filter fun z => q ^ E₀ ∣ cFun f0 * (r₀ + q * z) + dFun f0
      have hcardZ : badZ.card < (range (q ^ (E₀ - 1))).card := by
        refine card_biUnion_le.trans_lt ?_
        have h1 : ∀ f0 ∈ (univ : Finset FunIdx0),
            ((range (q ^ (E₀ - 1))).filter fun z =>
              q ^ E₀ ∣ cFun f0 * (r₀ + q * z) + dFun f0).card ≤ q ^ Hexp := by
          intro f0 _
          have hc_pos : 0 < cFun f0 := hCij_pos f0.1.1 f0.1.2.1 (hfun0 f0).1
          have hc_lt : cFun f0 < q ^ Hexp :=
            ((le_sup (f := cFun) (mem_univ f0)).trans (le_max_right _ _)).trans_lt
              (hpowH_gt_CA q hq2)
          calc ((range (q ^ (E₀ - 1))).filter fun z =>
                q ^ E₀ ∣ cFun f0 * (r₀ + q * z) + dFun f0).card
              ≤ ((range (q ^ E₀)).filter fun t => q ^ E₀ ∣ cFun f0 * t + dFun f0).card := by
                refine card_le_card_of_injOn (fun z => r₀ + q * z) ?_ ?_
                · intro z hz
                  rcases mem_filter.mp hz with ⟨hzr, hzd⟩
                  have hzl : z < q ^ (E₀ - 1) := mem_range.mp hzr
                  have hlt : r₀ + q * z < q ^ E₀ := by
                    have : q ^ E₀ = q * q ^ (E₀ - 1) := by
                      conv_lhs => rw [show E₀ = (E₀ - 1) + 1 by omega, pow_succ']
                    have hmul_le : q * (z + 1) ≤ q * q ^ (E₀ - 1) := Nat.mul_le_mul_left q hzl
                    rw [this]; rw [mul_add, mul_one] at hmul_le; omega
                  exact mem_filter.mpr ⟨mem_range.mpr hlt, hzd⟩
                · intro z₁ _ z₂ _ heq; dsimp at heq
                  exact Nat.eq_of_mul_eq_mul_left hqp.pos (by omega)
            _ ≤ q ^ Hexp := card_mod_prime_pow_le hqp hc_pos hc_lt (by omega)
        calc ∑ f0 : FunIdx0, ((range (q ^ (E₀ - 1))).filter fun z =>
              q ^ E₀ ∣ cFun f0 * (r₀ + q * z) + dFun f0).card
            ≤ ∑ _f0 : FunIdx0, q ^ Hexp := sum_le_sum h1
          _ = Fintype.card FunIdx0 * q ^ Hexp := by simp
          _ < q ^ (Hexp + 1) * q ^ Hexp :=
              Nat.mul_lt_mul_of_pos_right (hpowH_gt_card q hq2) (pow_pos hqp.pos Hexp)
          _ = q ^ (E₀ - 1) := by rw [← pow_add, show Hexp + 1 + Hexp = E₀ - 1 by omega]
          _ = (range (q ^ (E₀ - 1))).card := (card_range _).symm
      obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := exists_mem_notMem_of_card_lt_card hcardZ
      refine ⟨r₀ + q * z₀, fun t ht => ⟨fun k hd => ?_, fun f0 hd => hz₀_not ?_⟩⟩
      · have htr : t ≡ r₀ [MOD q] :=
          (ht.of_dvd (dvd_pow_self q (by omega))).trans
            (Nat.modEq_iff_dvd.mpr ⟨-(z₀ : ℤ), by push_cast; ring⟩)
        have hmod : A₁ k * t + B₁ k ≡ A₁ k * r₀ + B₁ k [MOD q] := (htr.mul_left _).add_right _
        exact hr₀_ok k (Nat.dvd_of_mod_eq_zero (hmod.symm.trans hd.modEq_zero_nat))
      · have hmod : cFun f0 * t + dFun f0 ≡ cFun f0 * (r₀ + q * z₀) + dFun f0 [MOD q ^ E₀] :=
          (ht.mul_left _).add_right _
        exact mem_biUnion.mpr ⟨f0, mem_univ f0, mem_filter.mpr ⟨hz₀_mem,
          Nat.dvd_of_mod_eq_zero (hmod.symm.trans hd.modEq_zero_nat)⟩⟩
  -- Combine `FunIdx` CRT and `smallQ` CRT (their primes are completely disjoint!)
  let mF : FunIdx → ℕ := fun f => piF f ^ (expF f + 1)
  let rF : FunIdx → ℕ := fun f => Classical.choose (hpiF_local f)
  obtain ⟨tF, htF⟩ := exists_crt_finset (univ : Finset FunIdx) mF rF
    (fun f _ => pow_pos (hpiF f).2.pos _)
    (fun f₁ _ f₂ _ hne => (((hpiF f₁).2.coprime_iff_not_dvd.mpr fun hd =>
      hne (hpiF_inj (((hpiF f₂).2.dvd_iff_eq (hpiF f₁).2.ne_one).mp hd).symm)).pow _ _))
  let mSQ : ℕ → ℕ := fun q => q ^ E₀
  let rSQ : ℕ → ℕ := fun q => if hq : q ∈ smallQ then Classical.choose (hsmallQ_local q hq) else 0
  obtain ⟨tSQ, htSQ⟩ := exists_crt_finset smallQ mSQ rSQ
    (fun q hq => pow_pos (mem_filter.mp (mem_filter.mp hq).1).2.pos E₀)
    (fun q₁ hq₁ q₂ hq₂ hne =>
      (((mem_filter.mp (mem_filter.mp hq₁).1).2.coprime_iff_not_dvd.mpr fun hd =>
        hne (((mem_filter.mp (mem_filter.mp hq₂).1).2.dvd_iff_eq
          (mem_filter.mp (mem_filter.mp hq₁).1).2.ne_one).mp hd).symm).pow _ _))
  let QF : ℕ := ∏ f : FunIdx, mF f
  let QSQ : ℕ := ∏ q ∈ smallQ, mSQ q
  have hcop_FSQ : Nat.Coprime QF QSQ :=
    Nat.Coprime.prod_left fun f _ => Nat.Coprime.prod_right fun q hq =>
      (((hpiF f).2.coprime_iff_not_dvd.mpr fun hd =>
        (mem_filter.mp hq).2 f (((mem_filter.mp (mem_filter.mp hq).1).2.dvd_iff_eq
          (hpiF f).2.ne_one).mp hd).symm).pow _ _)
  let t₂ : ℕ := (Nat.chineseRemainder hcop_FSQ tF tSQ).val
  let Q₂ : ℕ := QF * QSQ
  have hQ₂_pos : 0 < Q₂ := mul_pos (prod_pos fun f _ => pow_pos (hpiF f).2.pos _)
    (prod_pos fun q hq => pow_pos (mem_filter.mp (mem_filter.mp hq).1).2.pos _)
  have ht₂_F : ∀ (t : ℕ) (f : FunIdx),
      piF f ^ expF f ∣ Cij f.1.1 f.1.2.1 * (Q₂ * t + t₂) + (X₀ f.1.1 f.1.2.1 - f.1.2.2) ∧
      ¬ piF f ^ (expF f + 1) ∣ Cij f.1.1 f.1.2.1 * (Q₂ * t + t₂) + (X₀ f.1.1 f.1.2.1 - f.1.2.2) := by
    intro t f
    have hmf : mF f ∣ Q₂ := (dvd_prod_of_mem mF (mem_univ f)).trans (dvd_mul_right QF QSQ)
    have hmod : Q₂ * t + t₂ ≡ rF f [MOD mF f] := by
      rcases hmf with ⟨c, hc⟩
      have h1 : Q₂ * t + t₂ ≡ t₂ [MOD mF f] :=
        Nat.modEq_iff_dvd.mpr ⟨-(c * t : ℤ), by rw [hc]; push_cast; ring⟩
      have h2 : t₂ ≡ tF [MOD mF f] :=
        (Nat.chineseRemainder hcop_FSQ tF tSQ).property.1.of_dvd (dvd_prod_of_mem mF (mem_univ f))
      exact (h1.trans h2).trans (htF f (mem_univ f))
    exact Classical.choose_spec (hpiF_local f) (Q₂ * t + t₂) hmod
  have ht₂_SQ : ∀ (t : ℕ) (q : ℕ), q ∈ smallQ →
      (∀ k : Fin K, ¬ q ∣ A₁ k * (Q₂ * t + t₂) + B₁ k) ∧
      (∀ f0 : FunIdx0, ¬ q ^ E₀ ∣ cFun f0 * (Q₂ * t + t₂) + dFun f0) := by
    intro t q hq
    have hmq : mSQ q ∣ Q₂ := (dvd_prod_of_mem mSQ hq).trans (dvd_mul_left QSQ QF)
    have hmod : Q₂ * t + t₂ ≡ rSQ q [MOD mSQ q] := by
      rcases hmq with ⟨c, hc⟩
      have h1 : Q₂ * t + t₂ ≡ t₂ [MOD mSQ q] :=
        Nat.modEq_iff_dvd.mpr ⟨-(c * t : ℤ), by rw [hc]; push_cast; ring⟩
      have h2 : t₂ ≡ tSQ [MOD mSQ q] :=
        (Nat.chineseRemainder hcop_FSQ tF tSQ).property.2.of_dvd (dvd_prod_of_mem mSQ hq)
      exact (h1.trans h2).trans (htSQ q hq)
    dsimp only [rSQ] at hmod; rw [dif_pos hq] at hmod
    exact Classical.choose_spec (hsmallQ_local q hq) (Q₂ * t + t₂) hmod
  -- Final linear forms `A k = A₁ k * Q₂`, `B k = A₁ k * t₂ + B₁ k`, and `Bad`
  let A : Fin K → ℕ := fun k => A₁ k * Q₂
  let B : Fin K → ℕ := fun k => A₁ k * t₂ + B₁ k
  let Bad : Finset (ℕ × ℕ) := (univ : Finset FunIdx0).image
    fun f0 => (cFun f0 * Q₂, cFun f0 * t₂ + dFun f0)
  refine ⟨M', A, B, Bad, p₀, E₀, hMM', hM'2, hE₀_25, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k => mul_pos (hA₁_pos k) hQ₂_pos
  · exact fun k => Nat.add_pos_right _ (hB₁_pos k)
  · -- `Nat.Coprime (A k) (B k)`
    intro k
    refine Nat.Coprime.mul_left ?_ ?_
    · simpa [B, Nat.coprime_mul_left_add_right] using hA₁_cop_B₁ k
    · refine Nat.coprime_of_dvd' fun q hqp hqQ₂ hqB => ?_
      rcases hqp.dvd_mul.mp hqQ₂ with hqQF | hqQSQ
      · rw [Prime.dvd_finsetProd_iff hqp.prime] at hqQF
        rcases hqQF with ⟨f, _, hdf⟩
        have hqeq : q = piF f :=
          (((hpiF f).2.dvd_iff_eq hqp.ne_one).mp (hqp.dvd_of_dvd_pow hdf)).symm
        subst hqeq
        have hexpF_ne : expF f ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.add_pos_left (by omega) _)
        have hdF : piF f ∣ Cij f.1.1 f.1.2.1 * t₂ + (X₀ f.1.1 f.1.2.1 - f.1.2.2) :=
          (dvd_pow_self _ hexpF_ne).trans (by simpa using (ht₂_F 0 f).1)
        have hgt : Int.natAbs ((Cij f.1.1 f.1.2.1 : ℤ) * B₁ k -
            (A₁ k : ℤ) * ((X₀ f.1.1 f.1.2.1 - f.1.2.2 : ℕ) : ℤ)) < piF f :=
          ((le_sup (f := fun p : FunIdx × Fin K =>
              Int.natAbs ((Cij p.1.1.1 p.1.1.2.1 : ℤ) * B₁ p.2 -
                (A₁ p.2 : ℤ) * ((X₀ p.1.1.1 p.1.1.2.1 - p.1.1.2.2 : ℕ) : ℤ)))
            (mem_univ (f, k))).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt
            (hpiF f).1
        exact absurd hqB (not_dvd_of_cross_det hdF hgt
          (hfunnel_H₁_det f.1.1 f.1.2.1 k f.1.2.2 (hfun f).1 (hfun f).2.1 (hfun f).2.2))
      · rw [Prime.dvd_finsetProd_iff hqp.prime] at hqQSQ
        rcases hqQSQ with ⟨r, hr, hdr⟩
        have hqeq : q = r :=
          (((mem_filter.mp (mem_filter.mp hr).1).2.dvd_iff_eq hqp.ne_one).mp (hqp.dvd_of_dvd_pow hdr)).symm
        subst hqeq
        exact absurd (by simpa using hqB) ((ht₂_SQ 0 q hr).1 k)
  · -- `A i * B j ≠ A j * B i`
    intro i j hij heq
    have hz : (Q₂ : ℤ) * ((A₁ i : ℤ) * B₁ j - (A₁ j : ℤ) * B₁ i) = 0 := by
      have : (A i : ℤ) * B j - (A j : ℤ) * B i = 0 := by
        rw [show (A i : ℤ) * B j = ((A i * B j : ℕ) : ℤ) by push_cast; rfl,
          show (A j : ℤ) * B i = ((A j * B i : ℕ) : ℤ) by push_cast; rfl, heq, sub_self]
      dsimp only [A, B] at this; push_cast at this; linear_combination this
    exact hA₁_det i j hij ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hQ₂_pos.ne'))
  · -- `q ≤ K → q.Prime → q ∣ A k`
    intro k q hqp hqK
    exact (hprimeP q (by omega) hqp).trans ((hP_dvd_A₁ k).trans (dvd_mul_right _ Q₂))
  · intro r hr
    rcases mem_image.mp hr with ⟨f0, _, rfl⟩
    exact mul_pos (hCij_pos f0.1.1 f0.1.2.1 (hfun0 f0).1) hQ₂_pos
  · have hbc : Bad.card ≤ Fintype.card FunIdx0 := card_image_le.trans (by simp)
    have hb2 : 32 * (Fintype.card FunIdx0 + 1) ≤ p₀ :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _))))
    omega
  · intro r hr q hqp hqp₀ hdvd
    rcases mem_image.mp hr with ⟨f0, _, rfl⟩
    have hq_cop_Q₂ : Nat.Coprime (q ^ (E₀ - 3)) Q₂ := by
      refine (Nat.Coprime.mul_right ?_ ?_).pow_left _
      · refine Nat.Coprime.prod_right fun f _ => (hqp.coprime_iff_not_dvd.mpr fun hd => ?_).pow_right _
        have heq := ((hpiF f).2.dvd_iff_eq hqp.ne_one).mp hd
        have hle : piF f ≤ p₀ := (le_sup (mem_univ f)).trans (le_max_right _ _)
        omega
      · refine Nat.Coprime.prod_right fun s hs => (hqp.coprime_iff_not_dvd.mpr fun hd => ?_).pow_right _
        have hsp := (mem_filter.mp (mem_filter.mp hs).1).2
        have heq := (hsp.dvd_iff_eq hqp.ne_one).mp hd
        have hle : s ≤ p₀ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs).1).1).2
        omega
    have hdc : q ^ Hexp ∣ cFun f0 :=
      (pow_dvd_pow q (by omega : Hexp ≤ E₀ - 3)).trans (hq_cop_Q₂.dvd_of_dvd_mul_right hdvd)
    have hc_lt : cFun f0 < q ^ Hexp :=
      ((le_sup (f := cFun) (mem_univ f0)).trans (le_max_right _ _)).trans_lt
        (hpowH_gt_CA q hqp.two_le)
    exact absurd (Nat.le_of_dvd (hCij_pos f0.1.1 f0.1.2.1 (hfun0 f0).1) hdc) (not_le.mpr hc_lt)
  · -- Main verification: given `t ≥ 1` and `i ≠ j`, exhibit `x`!
    intro t i₀ j₀ ht hij₀ hsq_i₀ hsq_j₀ hcard₀ hbad
    -- Order `i < j`
    obtain ⟨i, j, hij, hsq_i, hsq_j, hcard⟩ :
        ∃ i j : Fin K, i < j ∧ Squarefree (A i * t + B i) ∧ Squarefree (A j * t + B j) ∧
          (A i * t + B i).primeFactors.card = (A j * t + B j).primeFactors.card := by
      rcases lt_or_gt_of_ne hij₀ with h | h
      · exact ⟨i₀, j₀, h, hsq_i₀, hsq_j₀, hcard₀⟩
      · exact ⟨j₀, i₀, h, hsq_j₀, hsq_i₀, hcard₀.symm⟩
    set t₂' : ℕ := Q₂ * t + t₂
    have hHi_eq : A i * t + B i = A₁ i * t₂' + B₁ i := by dsimp only [A, B, t₂']; ring
    have hHj_eq : A j * t + B j = A₁ j * t₂' + B₁ j := by dsimp only [A, B, t₂']; ring
    set x : ℕ := Cij i j * t₂' + X₀ i j
    have hx_ge : M' + 2 ≤ x := (hX₀_gt i j hij).trans (Nat.le_add_left _ _)
    have hx_fact : x = P ^ (expA j - expA i) * ((D i / u i j) * Rcomp i) * (A i * t + B i) := by
      rw [hHi_eq]; dsimp only [x, Cij, X₀, αMul]; ring
    have hy_fact : x + 1 = S ^ (expA j - expA i) * ((D j / u i j) * Rcomp j) * (A j * t + B j) := by
      have hu_pos' := hu_pos i j hij
      apply Nat.eq_of_mul_eq_mul_left hu_pos'
      have hlhs : u i j * (x + 1) =
          P ^ (expA j - expA i) * L i (Q₀ * (Q₁ * t₂' + t₁) + s₀) + u i j := by
        rw [mul_add, mul_one, hx_eq_L i j t₂' hij]
      rw [hlhs, ← hL_ident i j _ hij]
      have hDj_eq : u i j * (D j / u i j) = D j := Nat.mul_div_cancel' (hu_dvd_D i j hij).2
      rw [hHj_eq, ← hH₀_mul j (Q₁ * t₂' + t₁), ← hH₁_mul j t₂']
      calc S ^ (expA j - expA i) * (D j * (Rcomp j * (A₁ j * t₂' + B₁ j)))
          = S ^ (expA j - expA i) * ((u i j * (D j / u i j)) * (Rcomp j * (A₁ j * t₂' + B₁ j))) := by
            rw [hDj_eq]
        _ = u i j * (S ^ (expA j - expA i) * (D j / u i j * Rcomp j) * (A₁ j * t₂' + B₁ j)) := by ring
    refine ⟨x, hx_ge, ?_, ?_, ?_⟩
    · -- Condition (A): `∀ k ∈ [2, M'], ¬ Coprime x (x + k)`
      intro k hk2 hkM hcop
      obtain ⟨p, hpp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
      have hpP : p ∣ P := hprimeP p ((Nat.le_of_dvd (by omega) hpk).trans hkM) hpp
      have hpx : p ∣ x := by
        rw [hx_fact]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow hpP (Nat.sub_ne_zero_of_lt (hexp_mono hij))) _) _
      exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx (Nat.dvd_add hpx hpk))
    · -- Condition (B): `primeSignature (x + 1) = primeSignature x`
      have hc1 : 1 ≤ expA j - expA i := by have := hexp_mono hij; omega
      have hsig_PS : primeSignature (S ^ (expA j - expA i)) =
          primeSignature (P ^ (expA j - expA i)) := by
        rw [primeSignature_pow_of_squarefree hS_sq hc1,
          primeSignature_pow_of_squarefree hP_sq hc1, hS_card, hP_pf]
      have hsig_H : primeSignature (A j * t + B j) = primeSignature (A i * t + B i) := by
        rw [primeSignature_of_squarefree hsq_j, primeSignature_of_squarefree hsq_i, hcard]
      -- Compute `primeSignature ((D k / u i j) * Rcomp k)` for `k ∈ {i, j}`
      have hmid_sig : ∀ k : Fin K, u i j ∣ D k →
          (∀ q ∈ V.primeFactors, q ∣ u i j → active q k) →
          primeSignature ((D k / u i j) * Rcomp k) =
            (V.primeFactors.filter (fun q => ¬ q ∣ u i j)).val.map V.factorization :=
        mid_primeSignature_eq V (u i j) hV_pos (hu_pos i j hij) active D (fun _ => rfl)
          inactSet rfl rComp
          (fun idx => ⟨(Nat.le_mul_of_pos_left V (mul_pos hP_pos hS_pos)).trans_lt
            ((le_max_left _ _).trans_lt (hrComp idx).1), (hrComp idx).2⟩)
          hrComp_inj Rcomp (fun _ => rfl)
          (fun q hq hqd => hu_two_val q hq i j hij hqd)
          (fun _ hq => Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
            (Nat.mem_primeFactors.mp hq).2.1.trans
              (Finset.dvd_lcm (f := fun p : Fin K × Fin K => u p.1 p.2)
                (mem_filter.mpr ⟨mem_univ (i, j), hij⟩)), hV_pos.ne'⟩)
      have hDu_dvd_V : ∀ k : Fin K, u i j ∣ D k → D k / u i j ∣ V := fun k huk => by
        refine (Nat.div_dvd_of_dvd huk).trans ?_
        calc D k ∣ ∏ q ∈ V.primeFactors, q ^ V.factorization q :=
              prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
          _ = V := by
              conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hV_pos.ne']
              rw [Finsupp.prod, Nat.support_factorization]
      have hR_cop_PS : ∀ k : Fin K, Nat.Coprime (P * S) (Rcomp k) := fun k =>
        Nat.Coprime.prod_right fun idx _ =>
          (((hrComp idx).2.coprime_iff_not_dvd.mpr fun hd => by
            have hle : rComp idx ≤ P * S * V :=
              (Nat.le_of_dvd (mul_pos hP_pos hS_pos) hd).trans
                (Nat.le_mul_of_pos_right (P * S) hV_pos)
            have hgt : P * S * V < rComp idx := (le_max_left _ _).trans_lt (hrComp idx).1
            exact not_lt_of_ge hle hgt).symm).pow_right _
      have hH_cop_PSV : ∀ k : Fin K, Nat.Coprime (A₁ k * t₂' + B₁ k) (P * S * V) := fun k =>
        (hH₀_cop_PSV k (Q₁ * t₂' + t₁)).coprime_dvd_left
          (hH₁_mul k t₂' ▸ dvd_mul_left _ (Rcomp k))
      have hcop_xi1 : Nat.Coprime (P ^ (expA j - expA i)) ((D i / u i j) * Rcomp i) :=
        Nat.Coprime.mul_right
          (((hV_cop_PS.coprime_mul_right_right).coprime_dvd_left
            (hDu_dvd_V i (hu_dvd_D i j hij).1)).symm.pow_left _)
          ((Nat.Coprime.coprime_mul_right_right (Nat.Coprime.symm (hR_cop_PS i))).symm.pow_left _)
      have hcop_xi2 : Nat.Coprime (P ^ (expA j - expA i) * ((D i / u i j) * Rcomp i))
          (A i * t + B i) := by
        rw [hHi_eq]; apply Nat.Coprime.symm
        refine Nat.Coprime.mul_right ?_ (Nat.Coprime.mul_right ?_ (hH₁_cop_R i t₂'))
        · exact (((hH_cop_PSV i).coprime_mul_right_right).coprime_mul_right_right).pow_right _
        · exact ((hH_cop_PSV i).coprime_mul_left_right).coprime_dvd_right
            (hDu_dvd_V i (hu_dvd_D i j hij).1)
      have hcop_yj1 : Nat.Coprime (S ^ (expA j - expA i)) ((D j / u i j) * Rcomp j) :=
        Nat.Coprime.mul_right
          (((hV_cop_PS.coprime_mul_left_right).coprime_dvd_left
            (hDu_dvd_V j (hu_dvd_D i j hij).2)).symm.pow_left _)
          ((Nat.Coprime.coprime_mul_left_right (Nat.Coprime.symm (hR_cop_PS j))).symm.pow_left _)
      have hcop_yj2 : Nat.Coprime (S ^ (expA j - expA i) * ((D j / u i j) * Rcomp j))
          (A j * t + B j) := by
        rw [hHj_eq]; apply Nat.Coprime.symm
        refine Nat.Coprime.mul_right ?_ (Nat.Coprime.mul_right ?_ (hH₁_cop_R j t₂'))
        · exact (((hH_cop_PSV j).coprime_mul_right_right).coprime_mul_left_right).pow_right _
        · exact ((hH_cop_PSV j).coprime_mul_left_right).coprime_dvd_right
            (hDu_dvd_V j (hu_dvd_D i j hij).2)
      have hDui_ne : (D i / u i j) * Rcomp i ≠ 0 :=
        (mul_pos (Nat.div_pos (Nat.le_of_dvd (hD_pos i) (hu_dvd_D i j hij).1) (hu_pos i j hij))
          (hRcomp_pos i)).ne'
      have hDuj_ne : (D j / u i j) * Rcomp j ≠ 0 :=
        (mul_pos (Nat.div_pos (Nat.le_of_dvd (hD_pos j) (hu_dvd_D i j hij).2) (hu_pos i j hij))
          (hRcomp_pos j)).ne'
      rw [hy_fact, hx_fact,
        primeSignature_mul_of_coprime (mul_ne_zero (pow_ne_zero _ hS_pos.ne') hDuj_ne)
          hsq_j.ne_zero hcop_yj2,
        primeSignature_mul_of_coprime (pow_ne_zero _ hS_pos.ne') hDuj_ne hcop_yj1,
        primeSignature_mul_of_coprime (mul_ne_zero (pow_ne_zero _ hP_pos.ne') hDui_ne)
          hsq_i.ne_zero hcop_xi2,
        primeSignature_mul_of_coprime (pow_ne_zero _ hP_pos.ne') hDui_ne hcop_xi1,
        hsig_PS, hsig_H,
        hmid_sig i (hu_dvd_D i j hij).1 (fun q _ hq => ⟨j, Or.inl ⟨hij, hq⟩⟩),
        hmid_sig j (hu_dvd_D i j hij).2 (fun q _ hq => ⟨i, Or.inr ⟨hij, hq⟩⟩)]
    · -- Condition (C): `∀ l ∈ [1, M'], primeSignature (x - l + 1) ≠ primeSignature (x - l)`
      intro l hl1 hlM heq_sig
      let f : FunIdx := ⟨(i, j, l), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨hl1, hlM⟩⟩⟩, hij⟩⟩
      let f0 : FunIdx0 := ⟨(i, j, l - 1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨Nat.zero_le _, (Nat.sub_le l 1).trans hlM⟩⟩⟩, hij⟩⟩
      have hxl_eq : x - l = Cij i j * t₂' + (X₀ i j - l) := by
        have := hX₀_gt i j hij; dsimp only [x]; omega
      have hxl1_eq : x - l + 1 = cFun f0 * t₂' + dFun f0 := by
        have := hX₀_gt i j hij; dsimp only [x, cFun, dFun, f0]; omega
      have hxl_ne : x - l ≠ 0 := by omega
      have hxl1_ne : x - l + 1 ≠ 0 := by omega
      -- `expF f ∈ primeSignature (x - l)` via `piF f`
      have hmem_l : expF f ∈ primeSignature (x - l) := by
        obtain ⟨hd1, hnd1⟩ := ht₂_F t f
        change piF f ^ expF f ∣ Cij i j * t₂' + (X₀ i j - l) at hd1
        change ¬ piF f ^ (expF f + 1) ∣ Cij i j * t₂' + (X₀ i j - l) at hnd1
        rw [← hxl_eq] at hd1 hnd1
        have hpp := (hpiF f).2
        have hge : expF f ≤ (x - l).factorization (piF f) :=
          (hpp.pow_dvd_iff_le_factorization hxl_ne).mp hd1
        have hlt : (x - l).factorization (piF f) < expF f + 1 := by
          by_contra hc; push Not at hc
          exact hnd1 ((hpp.pow_dvd_iff_le_factorization hxl_ne).mpr hc)
        have hfeq : (x - l).factorization (piF f) = expF f := by omega
        have hpf : piF f ∈ (x - l).primeFactors.val := Nat.mem_primeFactors.mpr
          ⟨hpp, (dvd_pow_self _ (by dsimp only [expF]; omega)).trans hd1, hxl_ne⟩
        exact Multiset.mem_map.mpr ⟨piF f, hpf, hfeq⟩
      rw [← heq_sig] at hmem_l
      rcases Multiset.mem_map.mp hmem_l with ⟨q, hq_pf, hq_fac⟩
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hq_pf).1
      have hq_ge : E₀ ≤ (x - l + 1).factorization q := by rw [hq_fac]; dsimp only [expF]; omega
      have hq_pow : q ^ E₀ ∣ x - l + 1 :=
        (pow_dvd_pow q hq_ge).trans (Nat.ordProj_dvd (x - l + 1) q)
      by_cases hqp₀ : p₀ < q
      · -- Excluded by sieve hypothesis `hbad`!
        have hmem_bad : (cFun f0 * Q₂, cFun f0 * t₂ + dFun f0) ∈ Bad :=
          mem_image.mpr ⟨f0, mem_univ f0, rfl⟩
        have hrew : cFun f0 * Q₂ * t + (cFun f0 * t₂ + dFun f0) = x - l + 1 := by
          rw [hxl1_eq]; dsimp only [t₂']; ring
        exact hbad _ hmem_bad q hqp hqp₀ (hrew ▸ hq_pow)
      · push Not at hqp₀
        by_cases hq_in : ∃ f' : FunIdx, piF f' = q
        · rcases hq_in with ⟨f', rfl⟩
          have hf'_ne : f' ≠ f := by
            intro h; subst h
            have hexp_ne : expF f ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.add_pos_left (by omega) _)
            have hd1 : piF f ∣ x - l :=
              hxl_eq ▸ (dvd_pow_self _ hexp_ne).trans (ht₂_F t f).1
            have hd2 : piF f ∣ x - l + 1 := (dvd_pow_self _ (by omega)).trans hq_pow
            exact (hpiF f).2.not_dvd_one ((Nat.dvd_add_iff_right hd1).mpr hd2)
          set Δ : ℤ := (Cij f'.1.1 f'.1.2.1 : ℤ) * (dFun f0 : ℤ) -
            (cFun f0 : ℤ) * ((X₀ f'.1.1 f'.1.2.1 - f'.1.2.2 : ℕ) : ℤ)
          obtain ⟨hdf'1, hndf'1⟩ := ht₂_F t f'
          by_cases hΔ : Δ = 0
          · -- `Cij f' * (x - l + 1) = cFun f0 * (x(f') - l')`, so `v_q = expF f' ≠ expF f`!
            have heq_lin : Cij f'.1.1 f'.1.2.1 * (x - l + 1) =
                cFun f0 * (Cij f'.1.1 f'.1.2.1 * t₂' + (X₀ f'.1.1 f'.1.2.1 - f'.1.2.2)) := by
              rw [hxl1_eq]
              have hz : (Cij f'.1.1 f'.1.2.1 : ℤ) * ((cFun f0 : ℤ) * t₂' + dFun f0) =
                  (cFun f0 : ℤ) * ((Cij f'.1.1 f'.1.2.1 : ℤ) * t₂' +
                    ((X₀ f'.1.1 f'.1.2.1 - f'.1.2.2 : ℕ) : ℤ)) := by
                linear_combination hΔ
              exact_mod_cast hz
            have hC1_lt : Cij f'.1.1 f'.1.2.1 < piF f' := by
              let f'0 : FunIdx0 := ⟨f'.1, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨Nat.zero_le _, (hfun f').2.2⟩⟩⟩, (hfun f').1⟩⟩
              exact ((le_sup (f := cFun) (mem_univ f'0)).trans
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans_lt
                (hpiF f').1
            have hC2_lt : cFun f0 < piF f' :=
              ((le_sup (f := cFun) (mem_univ f0)).trans
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans_lt
                (hpiF f').1
            have hC1_pos := hCij_pos f'.1.1 f'.1.2.1 (hfun f').1
            have hC2_pos := hCij_pos i j hij
            have hC1_f0 : (Cij f'.1.1 f'.1.2.1).factorization (piF f') = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                absurd (Nat.le_of_dvd hC1_pos hd) (not_le.mpr hC1_lt)
            have hC2_f0 : (cFun f0).factorization (piF f') = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                absurd (Nat.le_of_dvd hC2_pos hd) (not_le.mpr hC2_lt)
            set rhs_v := Cij f'.1.1 f'.1.2.1 * t₂' + (X₀ f'.1.1 f'.1.2.1 - f'.1.2.2)
            have hrhs_ne : rhs_v ≠ 0 := by
              have := hX₀_gt f'.1.1 f'.1.2.1 (hfun f').1; have := (hfun f').2.2; dsimp only [rhs_v]; omega
            have hrhs_fac : rhs_v.factorization (piF f') = expF f' := by
              have h1 := ((hpiF f').2.pow_dvd_iff_le_factorization hrhs_ne).mp hdf'1
              have h2 : rhs_v.factorization (piF f') < expF f' + 1 := by
                by_contra hc; push Not at hc
                exact hndf'1 (((hpiF f').2.pow_dvd_iff_le_factorization hrhs_ne).mpr hc)
              omega
            have hfv := congr_arg (fun n : ℕ => n.factorization (piF f')) heq_lin
            rw [Nat.factorization_mul hC1_pos.ne' hxl1_ne,
              Nat.factorization_mul hC2_pos.ne' hrhs_ne,
              Finsupp.add_apply, Finsupp.add_apply, hC1_f0, hC2_f0, zero_add, zero_add,
              hq_fac, hrhs_fac] at hfv
            dsimp only [expF] at hfv
            exact hf'_ne (idxEquiv.injective (Fin.ext (by omega)))
          · -- `Δ ≠ 0`: `piF f' > |Δ|` forbids `piF f' ∣ x - l + 1`!
            have hgt : Δ.natAbs < piF f' :=
              ((le_sup (f := fun p : FunIdx × FunIdx0 =>
                  Int.natAbs ((Cij p.1.1.1 p.1.1.2.1 : ℤ) * (dFun p.2 : ℤ) -
                    (cFun p.2 : ℤ) * ((X₀ p.1.1.1 p.1.1.2.1 - p.1.1.2.2 : ℕ) : ℤ)))
                (mem_univ (f', f0))).trans
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt
                (hpiF f').1
            have hpd1 : piF f' ∣ Cij f'.1.1 f'.1.2.1 * t₂' + (X₀ f'.1.1 f'.1.2.1 - f'.1.2.2) :=
              (dvd_pow_self _ (by dsimp only [expF]; omega)).trans hdf'1
            have hpd2 : piF f' ∣ cFun f0 * t₂' + dFun f0 :=
              hxl1_eq ▸ (dvd_pow_self _ (by omega)).trans hq_pow
            exact not_dvd_of_cross_det hpd1 hgt hΔ hpd2
        · -- `q ∈ smallQ`: excluded by `ht₂_SQ`!
          push Not at hq_in
          have hq_sq : q ∈ smallQ :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le, hqp₀⟩, hqp⟩, hq_in⟩
          exact (ht₂_SQ t q hq_sq).2 f0 (hxl1_eq ▸ hq_pow)

/-! ### Part 2: Elementary Chebyshev and Coprime Divisor Sum Estimates -/

lemma sum_prime_log_le (n : ℕ) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p ≤ (n : ℝ) * Real.log 4 := by
  have hprod : (∏ p ∈ (Icc 1 n).filter Nat.Prime, p : ℕ) ≤ 4 ^ n := by
    have hsub : (Icc 1 n).filter Nat.Prime ⊆ (range (n + 1)).filter Nat.Prime := by
      intro p hp
      simp only [mem_filter, mem_Icc, mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hpos : ∀ p ∈ (range (n + 1)).filter Nat.Prime, 0 < p := by
      intro p hp; exact (mem_filter.mp hp).2.pos
    exact (Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => hpos p hp)).trans
      (primorial_le_four_pow n)
  have hpos : ∀ p ∈ (Icc 1 n).filter Nat.Prime, (p : ℝ) ≠ 0 := by
    intro p hp; exact Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Icc 1 n).filter Nat.Prime, (p : ℝ) :=
    prod_pos (fun p hp => Nat.cast_pos.mpr (mem_filter.mp hp).2.pos)
  rw [← Real.log_prod hpos, ← Real.log_pow]
  refine Real.log_le_log hprod_pos ?_
  rw [← Nat.cast_prod]; exact_mod_cast hprod

lemma pow_div_dvd_factorial {p n : ℕ} (hp : p.Prime) : p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    by_cases hpn : p ∣ m + 1
    · rcases hpn with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by by_contra h; simp [show k = 0 by omega] at hk
      have heq : (m + 1) / p = m / p + 1 := by
        cases k with
        | zero => omega
        | succ k' =>
          have hm : m = p * k' + (p - 1) := by have := hp.pos; rw [mul_add, mul_one] at hk; omega
          rw [hk, Nat.mul_div_cancel_left _ hp.pos, hm, Nat.mul_add_div hp.pos,
            Nat.div_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one), add_zero]
      rw [heq, pow_succ', hk]
      exact mul_dvd_mul (dvd_mul_right p k) ih
    · have heq : (m + 1) / p = m / p := by
        have hdm := (Nat.div_add_mod (m + 1) p).symm
        have hpos : 1 ≤ (m + 1) % p := by
          by_contra h0; exact hpn (Nat.dvd_of_mod_eq_zero (by omega))
        have hm : m = p * ((m + 1) / p) + ((m + 1) % p - 1) := by omega
        conv_rhs => rw [hm, Nat.mul_add_div hp.pos,
          Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hp.pos)), add_zero]
      rw [heq]
      exact dvd_mul_of_dvd_right ih (m + 1)

lemma prod_prime_pow_div_dvd_factorial (n : ℕ) :
    (∏ p ∈ (Icc 1 n).filter Nat.Prime, p ^ (n / p)) ∣ n.factorial := by
  apply prod_dvd_of_nat_coprime
  · intro p hp q hq hpq
    exact ((mem_filter.mp hp).2.coprime_iff_not_dvd.mpr fun h =>
      hpq (((mem_filter.mp hq).2.dvd_iff_eq (mem_filter.mp hp).2.ne_one).mp h).symm).pow _ _
  · intro p hp
    exact pow_div_dvd_factorial (mem_filter.mp hp).2

lemma sum_prime_log_div_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / p ≤ 3 * Real.log n := by
  have hdvd := prod_prime_pow_div_dvd_factorial n
  have hle_nat : (∏ p ∈ (Icc 1 n).filter Nat.Prime, p ^ (n / p)) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) hdvd).trans (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Icc 1 n).filter Nat.Prime, ((p : ℝ) ^ (n / p)) :=
    prod_pos (fun p hp => pow_pos (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos) _)
  have hlog : ∑ p ∈ (Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p ≤
      (n : ℝ) * Real.log n := by
    have h1 : Real.log (∏ p ∈ (Icc 1 n).filter Nat.Prime, ((p : ℝ) ^ (n / p))) ≤
        Real.log ((n : ℝ) ^ n) := by
      apply Real.log_le_log hprod_pos
      exact_mod_cast hle_nat
    rw [Real.log_prod (fun p hp => ne_of_gt (pow_pos (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos) _)),
      Real.log_pow] at h1
    simpa [Real.log_pow] using h1
  have hstep : (n : ℝ) * ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / p -
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p ≤
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hpp : p.Prime := (mem_filter.mp hp).2
    have hplog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have hdiv : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hppos]
      have hmod : n < (n / p + 1) * p := by
        rw [add_mul, one_mul, mul_comm (n / p) p]
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hpp.pos
        omega
      have : (n : ℝ) ≤ ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hmod.le
      linarith
    have := mul_le_mul_of_nonneg_right hdiv hplog
    linarith [show (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p by ring]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog4 : Real.log 4 ≤ 2 * Real.log n := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]
    push_cast
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have htot : (n : ℝ) * ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / p ≤
      (n : ℝ) * (3 * Real.log n) := by
    have hs := sum_prime_log_le n
    have : (n : ℝ) * Real.log 4 ≤ (n : ℝ) * (2 * Real.log n) :=
      mul_le_mul_of_nonneg_left hlog4 hn_pos.le
    linarith
  exact le_of_mul_le_mul_left htot hn_pos

lemma sum_prime_log_div_le_real {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p ≤ 3 * Real.log x := by
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  refine (sum_prime_log_div_le hn).trans ?_
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  linarith [Real.log_le_log hpos hle]

lemma sum_prime_inv_sq_step {x : ℝ} (_hx : 2 ≤ x) :
    ∑ p ∈ (Icc 1 ⌊x ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / p ≤ 6 := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  have h1 : ∑ p ∈ (Icc 1 ⌊x ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / p ≤
      (1 / Real.log x) * ∑ p ∈ (Icc 1 ⌊x ^ 2⌋₊).filter Nat.Prime, Real.log p / p := by
    rw [mul_sum]
    calc ∑ p ∈ (Icc 1 ⌊x ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / p
        ≤ ∑ p ∈ (Icc 1 ⌊x ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)),
            (1 / Real.log x) * (Real.log p / p) := by
          apply sum_le_sum
          intro p hp
          have hcond := (mem_filter.mp hp).2
          have hlogp : Real.log x ≤ Real.log p := Real.log_le_log (by linarith) hcond.2.le
          have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hcond.1.pos
          have h1 : (1 : ℝ) ≤ Real.log p / Real.log x := (one_le_div hlogx).mpr hlogp
          calc (1 : ℝ) / p ≤ (Real.log p / Real.log x) / p :=
                div_le_div_of_nonneg_right h1 hppos.le
            _ = 1 / Real.log x * (Real.log p / p) := by ring
      _ ≤ ∑ p ∈ (Icc 1 ⌊x ^ 2⌋₊).filter Nat.Prime, (1 / Real.log x) * (Real.log p / p) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter] at hp ⊢
            exact ⟨hp.1, hp.2.1⟩
          · intro p hp _
            have hpp := (mem_filter.mp hp).2
            have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
            positivity
  refine h1.trans ?_
  have h2 := sum_prime_log_div_le_real hx2
  have h3 : (1 / Real.log x) * ∑ p ∈ (Icc 1 ⌊x ^ 2⌋₊).filter Nat.Prime, Real.log p / p ≤
      (1 / Real.log x) * (3 * Real.log (x ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  refine h3.trans ?_
  rw [Real.log_pow]
  push_cast
  field_simp [hlogx.ne']
  norm_num

lemma sum_prime_inv_pow_two_pow : ∀ (m : ℕ) {a b : ℝ}, 2 ≤ a → b ≤ a ^ (2 ^ m) →
    ∑ p ∈ (Icc 1 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / p ≤ 6 * m
  | 0, a, b, ha, hba => by
    simp only [pow_zero] at hba
    have hemp : (Icc 1 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p hp ⟨_, hap⟩
      have hpb : (p : ℝ) ≤ b := by
        have := (mem_Icc.mp hp).2
        have hb_nn : 0 ≤ b := by by_contra h; push Not at h; have := Nat.floor_of_nonpos h.le; have := (mem_Icc.mp hp).1; omega
        exact (Nat.le_floor_iff hb_nn).mp this
      linarith
    simp [hemp]
  | m + 1, a, b, ha, hba => by
    set c : ℝ := a ^ (2 ^ m)
    have hc : 2 ≤ c := by
      calc (2 : ℝ) ≤ a ^ 1 := by simpa using ha
        _ ≤ a ^ (2 ^ m) := pow_le_pow_right₀ (by linarith) (Nat.one_le_two_pow)
    have hc2 : b ≤ c ^ 2 := by
      have : c ^ 2 = a ^ (2 ^ (m + 1)) := by rw [← pow_mul, ← pow_succ]
      linarith
    have hsplit : ∑ p ∈ (Icc 1 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / p ≤
        ∑ p ∈ (Icc 1 ⌊c⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / p +
        ∑ p ∈ (Icc 1 ⌊c ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ c < (p : ℝ)), (1 : ℝ) / p := by
      rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) ≤ c)]
      apply add_le_add
      · apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1.1, Nat.le_floor hp.2⟩, hp.1.2⟩
        · intro p _ _; positivity
      · apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_Icc, not_le] at hp ⊢
          have hb_nn : 0 ≤ b := by by_contra h; push Not at h; have := Nat.floor_of_nonpos h.le; omega
          have hpb : (p : ℝ) ≤ b := (Nat.le_floor_iff hb_nn).mp hp.1.1.2
          exact ⟨⟨hp.1.1.1, Nat.le_floor (hpb.trans hc2)⟩, hp.1.2.1, hp.2⟩
        · intro p _ _; positivity
    have hih := sum_prime_inv_pow_two_pow m ha (le_refl c)
    have hst := sum_prime_inv_sq_step hc
    have : (6 : ℝ) * ((m + 1 : ℕ) : ℝ) = 6 * (m : ℝ) + 6 := by push_cast; ring
    linarith

lemma sum_prime_inv_Ioc_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Icc 1 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / p ≤
      9 * Real.log (Real.log b / Real.log a) + 6 := by
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hratio : 1 ≤ Real.log b / Real.log a := (one_le_div hloga).mpr hlogb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := Real.log (Real.log b / Real.log a) / Real.log 2
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hratio) hlog2.le
  set m : ℕ := ⌈t⌉₊
  have htm : t ≤ m := Nat.le_ceil t
  have hba : b ≤ a ^ (2 ^ m) := by
    have h1 : Real.log (Real.log b / Real.log a) ≤ (m : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2).mp htm
    have h2 : Real.log b / Real.log a ≤ (2 : ℝ) ^ m := by
      have := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity), mul_comm, Real.exp_mul, Real.exp_log (by norm_num),
        Real.rpow_natCast] at this
      exact this
    have h3 : Real.log b ≤ (2 ^ m : ℕ) * Real.log a := by
      push_cast
      exact (div_le_iff₀ hloga).mp h2
    rw [← Real.log_pow] at h3
    exact (Real.log_le_log_iff (by linarith) (pow_pos (by linarith) _)).mp h3
  have hm_bound : (m : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht).le
  have hlog2_lb : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h6t : 6 * t ≤ 9 * Real.log (Real.log b / Real.log a) := by
    have hnn : 0 ≤ Real.log (Real.log b / Real.log a) := Real.log_nonneg hratio
    dsimp only [t]
    rw [mul_div_assoc', div_le_iff₀ hlog2]
    nlinarith
  calc ∑ p ∈ (Icc 1 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / p
      ≤ 6 * m := sum_prime_inv_pow_two_pow m ha hba
    _ ≤ 6 * (t + 1) := by linarith
    _ ≤ 9 * Real.log (Real.log b / Real.log a) + 6 := by linarith

lemma sum_sq_mul_two_thirds_le (N : ℕ) :
    ∑ j ∈ range N, ((j : ℝ) + 1) ^ 2 * ((2 : ℝ) / 3) ^ j ≤ 45 := by
  let F : ℕ → ℝ := fun n => (3 * (n : ℝ) ^ 2 + 18 * n + 45) * ((2 : ℝ) / 3) ^ n
  have htel : ∀ j : ℕ, ((j : ℝ) + 1) ^ 2 * ((2 : ℝ) / 3) ^ j = F j - F (j + 1) := by
    intro j; dsimp only [F]; rw [pow_succ]; push_cast; ring
  have hsum : ∑ j ∈ range N, ((j : ℝ) + 1) ^ 2 * ((2 : ℝ) / 3) ^ j = F 0 - F N := by
    induction N with
    | zero => simp [F]
    | succ k ih =>
      rw [sum_range_succ, ih, htel k]
      ring
  rw [hsum]
  have hF0 : F 0 = 45 := by simp [F]
  have hFN : 0 ≤ F N := by simp only [F]; positivity
  linarith

lemma sum_prime_log_sq_pow_le {K : ℕ} (hK : 2 ≤ K) {R : ℝ} (_hR : 2 ≤ R) :
    ∑ p ∈ (Icc 1 ⌊R⌋₊).filter Nat.Prime,
      (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K ≤
      135 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 := by
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let block : ℕ → Finset ℕ := fun j =>
    ((Icc 1 ⌊R⌋₊).filter Nat.Prime).filter fun p =>
      (j : ℝ) / (K + 1) ≤ Real.log p / Real.log R ∧
        Real.log p / Real.log R < ((j : ℝ) + 1) / (K + 1)
  let top : Finset ℕ := ((Icc 1 ⌊R⌋₊).filter Nat.Prime).filter fun p => (p : ℝ) = R
  have htop_zero : ∑ p ∈ top, (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K = 0 := by
    apply sum_eq_zero
    intro p hp
    have hpR : (p : ℝ) = R := (mem_filter.mp hp).2
    rw [hpR, div_self hlogR.ne', sub_self, zero_pow (by omega), mul_zero]
  have hcover : ∑ p ∈ (Icc 1 ⌊R⌋₊).filter Nat.Prime,
      (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K ≤
      ∑ j ∈ range (K + 1),
        ∑ p ∈ block j, (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K := by
    rw [← sum_biUnion]
    · rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) = R)]
      change ∑ p ∈ top, _ + _ ≤ _
      rw [htop_zero, zero_add]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_Icc, mem_biUnion, mem_range] at hp ⊢
        have hpp := hp.1.2
        have hpR_le : (p : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp hp.1.1.2
        have hpR_lt : (p : ℝ) < R := lt_of_le_of_ne hpR_le hp.2
        have hu_nn : 0 ≤ Real.log p / Real.log R :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) hlogR.le
        have hu_lt : Real.log p / Real.log R < 1 :=
          (div_lt_one hlogR).mpr (Real.log_lt_log (Nat.cast_pos.mpr hpp.pos) hpR_lt)
        set j : ℕ := ⌊Real.log p / Real.log R * ((K : ℝ) + 1)⌋₊
        refine ⟨j, ?_, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr hp.1.1, hp.1.2⟩, ?_, ?_⟩⟩
        · exact (Nat.floor_lt (by positivity)).mpr (by push_cast; nlinarith)
        · exact (div_le_iff₀ hK1).mpr (Nat.floor_le (by positivity))
        · exact (lt_div_iff₀ hK1).mpr (Nat.lt_floor_add_one _)
      · intro p hp _
        simp only [mem_biUnion, mem_range, block, mem_filter] at hp
        rcases hp with ⟨j, hj, ⟨hpI, hpp⟩, _, hub⟩
        have h1 : Real.log p / Real.log R ≤ 1 := by
          refine hub.le.trans ?_
          rw [div_le_one hK1]
          exact_mod_cast hj
        have hnn : 0 ≤ 1 - Real.log p / Real.log R := by linarith
        positivity
    · intro i _ j _ hij
      change Disjoint (block i) (block j); rw [Finset.disjoint_left]
      intro p hpi hpj
      simp only [block, mem_filter] at hpi hpj
      rcases lt_or_gt_of_ne hij with h | h
      · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast h
        have : ((i : ℝ) + 1) / (K + 1) ≤ (j : ℝ) / (K + 1) :=
          div_le_div_of_nonneg_right this hK1.le
        linarith [hpi.2.2, hpj.2.1]
      · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast h
        have : ((j : ℝ) + 1) / (K + 1) ≤ (i : ℝ) / (K + 1) :=
          div_le_div_of_nonneg_right this hK1.le
        linarith [hpj.2.2, hpi.2.1]
  refine hcover.trans ?_
  have hblock : ∀ j ∈ range (K + 1),
      ∑ p ∈ block j, (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K ≤
        3 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 *
          (((j : ℝ) + 1) ^ 2 * ((2 : ℝ) / 3) ^ j) := by
    intro j hj
    have hjlt : j < K + 1 := mem_range.mp hj
    have hpow_bound : ∀ p ∈ block j, (1 - Real.log p / Real.log R) ^ K ≤ ((2 : ℝ) / 3) ^ j := by
      intro p hp
      have hcond := (mem_filter.mp hp).2
      have hpR_le : (p : ℝ) ≤ R :=
        (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
      have hu_le : Real.log p / Real.log R ≤ 1 :=
        (div_le_one hlogR).mpr (Real.log_le_log (Nat.cast_pos.mpr hpp.pos) hpR_le)
      calc (1 - Real.log p / Real.log R) ^ K
          ≤ (1 - (j : ℝ) / (K + 1)) ^ K :=
            pow_le_pow_left₀ (by linarith) (by linarith [hcond.1]) K
        _ ≤ Real.exp (- ((j : ℝ) / (K + 1))) ^ K := by
            apply pow_le_pow_left₀
            · have : (j : ℝ) / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by exact_mod_cast hjlt.le)
              linarith
            · linarith [Real.add_one_le_exp (- ((j : ℝ) / (K + 1)))]
        _ = Real.exp (- ((K : ℝ) / (K + 1)) * j) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (- ((1 : ℝ) / 2) * j) := by
            apply Real.exp_le_exp.mpr
            have hK2 : (1 : ℝ) / 2 ≤ (K : ℝ) / (K + 1) := by
              rw [div_le_div_iff₀ (by norm_num) hK1]
              have : (2 : ℝ) ≤ K := by exact_mod_cast hK
              linarith
            have hjnn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            nlinarith
        _ = (Real.exp (- ((1 : ℝ) / 2))) ^ j := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ((2 : ℝ) / 3) ^ j := by
            apply pow_le_pow_left₀ (Real.exp_nonneg _)
            have : (9 : ℝ) / 4 ≤ Real.exp 1 := by
              have := Real.add_one_le_exp (1 : ℝ)
              have h2 := Real.exp_one_gt_d9
              linarith
            have hsq : (Real.exp (- ((1 : ℝ) / 2))) ^ 2 ≤ ((2 : ℝ) / 3) ^ 2 := by
              rw [← Real.exp_nat_mul]
              have : ((2 : ℕ) : ℝ) * (- (1 / 2 : ℝ)) = -1 := by norm_num
              rw [this, Real.exp_neg]
              rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
              nlinarith
            nlinarith [Real.exp_pos (- ((1 : ℝ) / 2))]
    by_cases hemp : block j = ∅
    · rw [hemp, sum_empty]; positivity
    · set Y : ℝ := Real.exp (((j : ℝ) + 1) / (K + 1) * Real.log R)
      obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp₀_prime : p₀.Prime := (mem_filter.mp (mem_filter.mp hp₀).1).2
      have hp₀_lt : Real.log p₀ < ((j : ℝ) + 1) / (K + 1) * Real.log R :=
        (div_lt_iff₀ hlogR).mp (mem_filter.mp hp₀).2.2
      have hY2 : 2 ≤ Y := by
        calc (2 : ℝ) ≤ p₀ := by exact_mod_cast hp₀_prime.two_le
          _ = Real.exp (Real.log p₀) := (Real.exp_log (Nat.cast_pos.mpr hp₀_prime.pos)).symm
          _ ≤ Y := Real.exp_le_exp.mpr hp₀_lt.le
      calc ∑ p ∈ block j, (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K
          ≤ ∑ p ∈ block j,
              (((j : ℝ) + 1) / (K + 1) * Real.log R) * ((2 : ℝ) / 3) ^ j *
                (Real.log p / p) := by
            apply sum_le_sum
            intro p hp
            have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
            have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
            have hlp_le : Real.log p ≤ ((j : ℝ) + 1) / (K + 1) * Real.log R :=
              ((div_lt_iff₀ hlogR).mp (mem_filter.mp hp).2.2).le
            have hpb := hpow_bound p hp
            have h1 : (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K =
                (Real.log p * (1 - Real.log p / Real.log R) ^ K) * (Real.log p / p) := by ring
            rw [h1]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hpR_le : (p : ℝ) ≤ R :=
              (Nat.le_floor_iff (by linarith)).mp
                (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
            have hu_le : Real.log p / Real.log R ≤ 1 :=
              (div_le_one hlogR).mpr (Real.log_le_log (Nat.cast_pos.mpr hpp.pos) hpR_le)
            exact mul_le_mul hlp_le hpb (pow_nonneg (by linarith) _) (by positivity)
        _ = (((j : ℝ) + 1) / (K + 1) * Real.log R) * ((2 : ℝ) / 3) ^ j *
              ∑ p ∈ block j, Real.log p / p := by rw [← mul_sum]
        _ ≤ (((j : ℝ) + 1) / (K + 1) * Real.log R) * ((2 : ℝ) / 3) ^ j *
              (3 * Real.log Y) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (sum_prime_log_div_le_real hY2)
            · intro p hp
              have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
              have hlt : Real.log p < Real.log Y := by
                rw [Real.log_exp]; exact (div_lt_iff₀ hlogR).mp (mem_filter.mp hp).2.2
              have hpY : (p : ℝ) ≤ Y :=
                ((Real.log_lt_log_iff (Nat.cast_pos.mpr hpp.pos) (Real.exp_pos _)).mp hlt).le
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, Nat.le_floor hpY⟩, hpp⟩
            · intro p hp _
              have hpp := (mem_filter.mp hp).2
              exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by positivity)
        _ = 3 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 *
              (((j : ℝ) + 1) ^ 2 * ((2 : ℝ) / 3) ^ j) := by
            have hK1ne : ((K : ℝ) + 1) ≠ 0 := hK1.ne'
            dsimp only [Y]; rw [Real.log_exp]; field_simp [hK1ne]
  calc ∑ j ∈ range (K + 1),
        ∑ p ∈ block j, (Real.log p) ^ 2 / p * (1 - Real.log p / Real.log R) ^ K
      ≤ ∑ j ∈ range (K + 1),
          3 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 *
            (((j : ℝ) + 1) ^ 2 * ((2 : ℝ) / 3) ^ j) := sum_le_sum hblock
    _ = 3 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 *
          ∑ j ∈ range (K + 1), ((j : ℝ) + 1) ^ 2 * ((2 : ℝ) / 3) ^ j := by rw [← mul_sum]
    _ ≤ 3 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 * 45 :=
        mul_le_mul_of_nonneg_left (sum_sq_mul_two_thirds_le (K + 1)) (by positivity)
    _ = 135 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 := by ring

/-! ### Coprime harmonic & K-fold divisor sum asymptotics -/

lemma abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have h1 : Real.log (b / a) ≤ b / a - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le ha hab) ha)
    exact this
  rw [Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne'] at h1
  have : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
  linarith

lemma log_sub_log_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
  linarith

lemma sum_arith_prog_inv_approx {M r : ℕ} (hM : 0 < M) (hr : 1 ≤ r) (hrM : r ≤ M) :
    ∀ N : ℕ, 1 ≤ N →
      |(∑ q ∈ range N, (1 : ℝ) / (M * q + r)) - Real.log N / M| ≤ 2 := by
  intro N hN
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrp : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrMp : (r : ℝ) ≤ M := by exact_mod_cast hrM
  have htel_prev : ∀ n : ℕ, 2 ≤ n →
      ∑ q ∈ Ico 2 n, (Real.log q - Real.log ((q : ℝ) - 1)) = Real.log ((n : ℝ) - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; norm_num
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ih]
      push_cast; ring
  have htel_next : ∀ n : ℕ,
      ∑ q ∈ range n, (Real.log ((q : ℝ) + 2) - Real.log ((q : ℝ) + 1)) =
        Real.log ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      push_cast; ring
  rw [abs_le]
  constructor
  · have hlow : Real.log ((N : ℝ) + 1) / M ≤ ∑ q ∈ range N, (1 : ℝ) / (M * q + r) := by
      rw [div_eq_mul_inv, mul_comm, ← htel_next N, mul_sum]
      apply sum_le_sum; intro q _
      have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hlog : Real.log ((q : ℝ) + 2) - Real.log ((q : ℝ) + 1) ≤ 1 / ((q : ℝ) + 1) := by
        have h := abs_log_sub_log_le (a := (q : ℝ) + 1) (b := (q : ℝ) + 2) hq1 (by linarith)
        rwa [show ((q : ℝ) + 2) - ((q : ℝ) + 1) = 1 by ring] at h
      calc (M : ℝ)⁻¹ * (Real.log ((q : ℝ) + 2) - Real.log ((q : ℝ) + 1))
          ≤ (M : ℝ)⁻¹ * (1 / ((q : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 1 / ((M : ℝ) * ((q : ℝ) + 1)) := by field_simp
        _ ≤ 1 / ((M : ℝ) * q + r) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
    have hln : Real.log N ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith)
    have : Real.log N / M ≤ Real.log ((N : ℝ) + 1) / M :=
      div_le_div_of_nonneg_right hln hMp.le
    linarith
  · rcases eq_or_lt_of_le hN with rfl | hN2
    · simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one,
        Real.log_one, zero_div, sub_zero]
      exact (div_le_one_of_le₀ hrp (by positivity)).trans (by norm_num)
    · have hsplit : ∑ q ∈ range N, (1 : ℝ) / (M * q + r) =
          1 / (r : ℝ) + 1 / ((M : ℝ) + r) + ∑ q ∈ Ico 2 N, (1 : ℝ) / (M * q + r) := by
        have h2 : 2 ≤ N := hN2
        rw [← sum_range_add_sum_Ico _ h2]
        simp [sum_range_succ, add_assoc]
      rw [hsplit]
      have h0 : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hrp (by positivity)
      have h1 : 1 / ((M : ℝ) + r) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h2 : ∑ q ∈ Ico 2 N, (1 : ℝ) / (M * q + r) ≤ Real.log N / M := by
        calc ∑ q ∈ Ico 2 N, (1 : ℝ) / (M * q + r)
            ≤ ∑ q ∈ Ico 2 N, (1 : ℝ) / (M * q) := by
              apply sum_le_sum; intro q hq
              have : (0 : ℝ) < q := Nat.cast_pos.mpr (by have := (mem_Ico.mp hq).1; omega)
              exact one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = (1 / (M : ℝ)) * ∑ q ∈ Ico 2 N, (1 : ℝ) / q := by
              rw [mul_sum]; apply sum_congr rfl; intro q _; ring
          _ ≤ (1 / (M : ℝ)) * ∑ q ∈ Ico 2 N, (Real.log q - Real.log ((q : ℝ) - 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply sum_le_sum; intro q hq
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp hq).1
              have hlg := log_sub_log_ge (a := (q : ℝ) - 1) (b := (q : ℝ)) (by linarith) (by linarith)
              simpa using hlg
          _ = Real.log ((N : ℝ) - 1) / M := by rw [htel_prev N hN2]; ring
          _ ≤ Real.log N / M := by
              apply div_le_div_of_nonneg_right _ hMp.le
              apply Real.log_le_log
              · have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
                linarith
              · linarith
      linarith

lemma sum_coprime_inv_approx {M : ℕ} (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m) -
        ((Nat.totient M : ℝ) / M) * Real.log x| ≤ C := by
  refine ⟨4 * (M : ℝ) + Real.log M, by positivity, ?_⟩
  intro x hx
  have hMpos : 0 < M := by omega
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  let res : Finset ℕ := (Icc 1 (M - 1)).filter (fun r => Nat.Coprime r M)
  have hres_card : res.card = Nat.totient M := by
    rw [Nat.totient_eq_card_coprime]
    apply congr_arg Finset.card
    ext r
    simp only [res, mem_filter, mem_Icc, mem_range, Nat.coprime_comm]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩; exact ⟨by omega, hc⟩
    · rintro ⟨h1, hc⟩
      refine ⟨⟨?_, by omega⟩, hc⟩
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.coprime_zero_right] at hc
      omega
  by_cases hsmall : x < 2 * (M : ℝ)
  · have hsum_le : ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m ≤
        2 * (M : ℝ) := by
      calc ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m
          ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
            refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => by positivity)).trans ?_
            apply sum_le_sum; intro m hm
            have : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
            exact div_le_one_of_le₀ this (by positivity)
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le (by linarith)
        _ ≤ 2 * (M : ℝ) := hsmall.le
    have hsum_nn : 0 ≤ ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m :=
      sum_nonneg (fun _ _ => by positivity)
    have htot_le : (Nat.totient M : ℝ) / M ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le M) hMp.le
    have hlog_le : ((Nat.totient M : ℝ) / M) * Real.log x ≤ Real.log (2 * M) := by
      calc ((Nat.totient M : ℝ) / M) * Real.log x
          ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right htot_le (Real.log_nonneg hx)
        _ ≤ Real.log (2 * M) := by rw [one_mul]; exact Real.log_le_log (by linarith) hsmall.le
    have hlog2M : Real.log (2 * (M : ℝ)) ≤ 2 * (M : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog_nn : 0 ≤ ((Nat.totient M : ℝ) / M) * Real.log x :=
      mul_nonneg (by positivity) (Real.log_nonneg hx)
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    rw [abs_le]; constructor <;> linarith
  · push Not at hsmall
    set Q : ℕ := ⌊x⌋₊ / M
    have hQ1 : 1 ≤ Q := by
      rw [Nat.one_le_div_iff hMpos]
      have : M ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
      exact this
    have hsub1 : res.biUnion (fun r => (range Q).image (fun q => M * q + r)) ⊆
        (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M) := by
      intro m hm
      simp only [mem_biUnion, mem_image, mem_range, res, mem_filter, mem_Icc] at hm ⊢
      rcases hm with ⟨r, ⟨⟨hr1, hr2⟩, hrc⟩, q, hq, rfl⟩
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hQM : M * Q ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ M
        have h1 : M * (q + 1) ≤ M * Q := Nat.mul_le_mul_left M hq
        have h2 : M * q + r ≤ M * (q + 1) := by rw [mul_add, mul_one]; omega
        omega
      · simpa [Nat.coprime_mul_left_add_left] using hrc
    have hsub2 : (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M) ⊆
        res.biUnion (fun r => (range (Q + 1)).image (fun q => M * q + r)) := by
      intro m hm
      simp only [mem_filter, mem_Icc, mem_biUnion, mem_image, mem_range, res] at hm ⊢
      refine ⟨m % M, ⟨⟨?_, ?_⟩, ?_⟩, m / M, ?_, Nat.div_add_mod m M⟩
      · have hne : m % M ≠ 0 := by
          intro h0
          have hdvd : M ∣ m := Nat.dvd_of_mod_eq_zero h0
          have := Nat.eq_one_of_dvd_coprimes hm.2 hdvd (dvd_refl M)
          omega
        omega
      · have := Nat.mod_lt m hMpos; omega
      · exact (Nat.gcd_rec M m).symm.trans hm.2.symm
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)
    have hdisj : ∀ N : ℕ, (res : Set ℕ).PairwiseDisjoint
        (fun r => (range N).image (fun q => M * q + r)) := by
      intro N r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      simp only [mem_image, mem_range] at hm₁ hm₂
      rcases hm₁ with ⟨q₁, _, rfl⟩
      rcases hm₂ with ⟨q₂, _, heq⟩
      have hr₁b : r₁ < M := by have := (mem_Icc.mp (mem_filter.mp hr₁).1).2; omega
      have hr₂b : r₂ < M := by have := (mem_Icc.mp (mem_filter.mp hr₂).1).2; omega
      have : (M * q₁ + r₁) % M = (M * q₂ + r₂) % M := congr_arg (· % M) heq.symm
      simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₁b, Nat.mod_eq_of_lt hr₂b] at this
      exact hne this
    have hinj : ∀ r : ℕ, Set.InjOn (fun q : ℕ => M * q + r) ↑(range (Q + 1)) := by
      intro r q₁ _ q₂ _ h; dsimp at h; nlinarith
    have hinjQ : ∀ r : ℕ, Set.InjOn (fun q : ℕ => M * q + r) ↑(range Q) := by
      intro r q₁ _ q₂ _ h; dsimp at h; nlinarith
    have hS_ge : ∑ r ∈ res, ∑ q ∈ range Q, (1 : ℝ) / (M * q + r) ≤
        ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m := by
      calc ∑ r ∈ res, ∑ q ∈ range Q, (1 : ℝ) / (M * q + r)
          = ∑ m ∈ res.biUnion (fun r => (range Q).image (fun q => M * q + r)), (1 : ℝ) / m := by
            rw [sum_biUnion (hdisj Q)]
            apply sum_congr rfl; intro r _
            rw [sum_image (hinjQ r)]; simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
    have hS_le : ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m ≤
        ∑ r ∈ res, ∑ q ∈ range (Q + 1), (1 : ℝ) / (M * q + r) := by
      refine (sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)).trans ?_
      rw [sum_biUnion (hdisj (Q + 1))]
      apply le_of_eq; apply sum_congr rfl; intro r _
      rw [sum_image (hinj r)]; simp
    have hQ_ub : (M : ℝ) * Q ≤ x := by
      have h1 : M * Q ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ M
      exact (show (M : ℝ) * Q ≤ ⌊x⌋₊ by exact_mod_cast h1).trans (Nat.floor_le (by linarith))
    have hx_ub : x ≤ (M : ℝ) * (Q + 2) := by
      have h1 : ⌊x⌋₊ < M * (Q + 1) := by
        have hdm := Nat.div_add_mod ⌊x⌋₊ M
        have hlt := Nat.mod_lt ⌊x⌋₊ hMpos
        have hqeq : ⌊x⌋₊ / M = Q := rfl
        rw [hqeq] at hdm
        linarith
      have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h3 : (⌊x⌋₊ : ℝ) ≤ (M : ℝ) * ((Q : ℝ) + 1) := by exact_mod_cast h1.le
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
      linarith
    have hQp : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ1
    have hlog_Q_le : Real.log Q ≤ Real.log x - Real.log M := by
      rw [← Real.log_div (by linarith) hMp.ne']
      exact Real.log_le_log hQp ((le_div_iff₀ hMp).mpr (by linarith))
    have hlog_x_le : Real.log x ≤ Real.log M + Real.log Q + 2 := by
      have h1 : Real.log x ≤ Real.log ((M : ℝ) * (Q + 2)) :=
        Real.log_le_log (by linarith) hx_ub
      rw [Real.log_mul hMp.ne' (by positivity)] at h1
      have h2 : Real.log ((Q : ℝ) + 2) - Real.log Q ≤ 2 := by
        refine (abs_log_sub_log_le hQp (by linarith)).trans ?_
        have hQ1r : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
        rw [div_le_iff₀ hQp]; linarith
      linarith
    have hlog_Q1_le : Real.log ((Q : ℝ) + 1) ≤ Real.log x - Real.log M + 1 := by
      have h1 : Real.log ((Q : ℝ) + 1) - Real.log Q ≤ 1 := by
        refine (abs_log_sub_log_le hQp (by linarith)).trans ?_
        have hQ1r : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
        rw [div_le_iff₀ hQp]; linarith
      linarith
    have hres_le : (res.card : ℝ) ≤ M := by
      rw [hres_card]; exact_mod_cast Nat.totient_le M
    have htot_le : (Nat.totient M : ℝ) / M ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le M) hMp.le
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    rw [abs_le]; constructor
    · have hlb : ∑ r ∈ res, (Real.log Q / M - 2) ≤
          ∑ r ∈ res, ∑ q ∈ range Q, (1 : ℝ) / (M * q + r) := by
        apply sum_le_sum; intro r hr
        have hri := (mem_Icc.mp (mem_filter.mp hr).1)
        have ha := (abs_le.mp (sum_arith_prog_inv_approx hMpos hri.1 (by omega) Q hQ1)).1
        linarith
      simp only [sum_const, nsmul_eq_mul, hres_card] at hlb
      have h1 : ((Nat.totient M : ℝ) / M) * (Real.log x - Real.log M - 2) ≤
          (Nat.totient M : ℝ) * (Real.log Q / M) := by
        rw [show (Nat.totient M : ℝ) * (Real.log Q / M) =
          ((Nat.totient M : ℝ) / M) * Real.log Q by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (Nat.totient M : ℝ) * 2 ≤ 2 * (M : ℝ) := by
        have : (Nat.totient M : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
        linarith
      have h3 : ((Nat.totient M : ℝ) / M) * (Real.log M + 2) ≤ Real.log M + 2 :=
        mul_le_of_le_one_left (by linarith) htot_le
      have hMp2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    · have hub : ∑ r ∈ res, ∑ q ∈ range (Q + 1), (1 : ℝ) / (M * q + r) ≤
          ∑ r ∈ res, (Real.log ((Q : ℝ) + 1) / M + 2) := by
        apply sum_le_sum; intro r hr
        have hri := (mem_Icc.mp (mem_filter.mp hr).1)
        have ha := (abs_le.mp (sum_arith_prog_inv_approx hMpos hri.1 (by omega)
          (Q + 1) (by omega))).2
        push_cast at ha; linarith
      simp only [sum_const, nsmul_eq_mul, hres_card] at hub
      have h1 : (Nat.totient M : ℝ) * (Real.log ((Q : ℝ) + 1) / M) ≤
          ((Nat.totient M : ℝ) / M) * (Real.log x + 1) := by
        rw [show (Nat.totient M : ℝ) * (Real.log ((Q : ℝ) + 1) / M) =
          ((Nat.totient M : ℝ) / M) * Real.log ((Q : ℝ) + 1) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (Nat.totient M : ℝ) * 2 ≤ 2 * (M : ℝ) := by
        have : (Nat.totient M : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
        linarith
      have h3 : ((Nat.totient M : ℝ) / M) * 1 ≤ 1 := by linarith
      have hMp2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith

/-- Abel summation giving `∑_{m ≤ x, (m, M)=1} (log m)^j / m = α (log x)^(j+1)/(j+1) + O((1+log x)^j)`. -/
lemma sum_coprime_log_pow_approx {M : ℕ} (hM : 2 ≤ M) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M),
          (Real.log m) ^ j / m) -
        ((Nat.totient M : ℝ) / M) * (Real.log x) ^ (j + 1) / (j + 1)| ≤
        C * (1 + Real.log x) ^ j := by
  obtain ⟨C₀, hC₀, hS₀⟩ := sum_coprime_inv_approx hM
  cases j with
  | zero =>
    refine ⟨C₀, hC₀, fun x hx => ?_⟩
    simpa using hS₀ x hx
  | succ j =>
    set α : ℝ := (Nat.totient M : ℝ) / M
    have hα_nn : 0 ≤ α := by positivity
    refine ⟨2 * C₀ + 4 * α + 2, by positivity, ?_⟩
    intro x hx
    let a : ℕ → ℝ := fun m => if 1 ≤ m ∧ Nat.Coprime m M then (1 : ℝ) / m else 0
    let S : ℕ → ℝ := fun n => ∑ m ∈ Icc 1 n, a m
    have hS_bound : ∀ n : ℕ, 1 ≤ n → |S n - α * Real.log n| ≤ C₀ := by
      intro n hn
      have h1 := hS₀ (n : ℝ) (by exact_mod_cast hn)
      have heq : S n = ∑ m ∈ (Icc 1 n).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m := by
        simp only [S, a, ← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext m; simp only [mem_filter, mem_Icc]; tauto
      simpa [Nat.floor_natCast, heq] using h1
    set N : ℕ := ⌊x⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlogN_le : Real.log N ≤ Real.log x :=
      Real.log_le_log hNp (Nat.floor_le (by linarith))
    -- Discrete summation by parts on `1..N`
    have hbyparts : ∀ n : ℕ, 1 ≤ n →
        ∑ m ∈ Icc 1 n, a m * (Real.log m) ^ (j + 1) =
          S n * (Real.log n) ^ (j + 1) -
            ∑ q ∈ Ico 1 n, S q * ((Real.log ((q : ℝ) + 1)) ^ (j + 1) -
              (Real.log q) ^ (j + 1)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp [S]
      | succ k hk ih =>
        have hSk : S (k + 1) = S k + a (k + 1) := by
          simp only [S]; rw [sum_Icc_succ_top (by omega)]
        rw [sum_Icc_succ_top (by omega), ih, sum_Ico_succ_top hk, hSk]
        push_cast; ring
    have hlhs : ∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m M),
          (Real.log m) ^ (j + 1) / m =
        ∑ m ∈ Icc 1 N, a m * (Real.log m) ^ (j + 1) := by
      simp only [a, ite_mul, zero_mul, ← sum_filter]
      refine (sum_congr ?_ fun m _ => by ring).symm
      ext m; simp only [mem_filter, mem_Icc]; tauto
    -- Fundamental theorem of calculus for `(log u)^r` on `[q, q+1]`
    have hftc : ∀ (r : ℕ) (q : ℕ), 1 ≤ q →
        ∫ t in (q : ℝ)..((q : ℝ) + 1), ((r : ℝ) + 1) * (Real.log t) ^ r / t =
          (Real.log ((q : ℝ) + 1)) ^ (r + 1) - (Real.log q) ^ (r + 1) := by
      intro r q hq
      have hqp : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hle : (q : ℝ) ≤ (q : ℝ) + 1 := by linarith
      have hderiv : ∀ t ∈ Set.uIcc (q : ℝ) ((q : ℝ) + 1),
          HasDerivAt (fun u : ℝ => (Real.log u) ^ (r + 1))
            (((r : ℝ) + 1) * (Real.log t) ^ r / t) t := by
        intro t ht
        rw [Set.uIcc_of_le hle] at ht
        have htpos : 0 < t := by linarith [ht.1]
        have hd : HasDerivAt (fun u : ℝ => (Real.log u) ^ (r + 1))
            (((r + 1 : ℕ) : ℝ) * (Real.log t) ^ (r + 1 - 1) * t⁻¹) t :=
          (Real.hasDerivAt_log htpos.ne').pow (r + 1)
        have heq : ((r + 1 : ℕ) : ℝ) * (Real.log t) ^ (r + 1 - 1) * t⁻¹ =
            ((r : ℝ) + 1) * (Real.log t) ^ r / t := by
          simp only [Nat.add_sub_cancel, div_eq_mul_inv]; push_cast; ring
        rwa [heq] at hd
      have hcont : ContinuousOn (fun t : ℝ => ((r : ℝ) + 1) * (Real.log t) ^ r / t)
          (Set.uIcc (q : ℝ) ((q : ℝ) + 1)) := by
        rw [Set.uIcc_of_le hle]
        intro t ht
        have htpos : 0 < t := by linarith [ht.1]
        exact ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) continuousAt_id htpos.ne')
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hstep_err : ∀ q ∈ Ico 1 N,
        |S q * ((Real.log ((q : ℝ) + 1)) ^ (j + 1) - (Real.log q) ^ (j + 1)) -
          α * (((j : ℝ) + 1) / ((j : ℝ) + 2)) *
            ((Real.log ((q : ℝ) + 1)) ^ (j + 2) - (Real.log q) ^ (j + 2))| ≤
          (C₀ + α) * ((Real.log ((q : ℝ) + 1)) ^ (j + 1) - (Real.log q) ^ (j + 1)) := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Ico.mp hq).1
      have hqp : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hle : (q : ℝ) ≤ (q : ℝ) + 1 := by linarith
      let g : ℝ → ℝ := fun t => ((j : ℝ) + 1) * (Real.log t) ^ j / t
      have hg_at : ∀ t : ℝ, 0 < t → ContinuousAt g t := fun t htpos =>
        ContinuousAt.div (ContinuousAt.mul continuousAt_const
          ((Real.continuousAt_log htpos.ne').pow j)) continuousAt_id htpos.ne'
      have hg_cont : ContinuousOn g (Set.uIcc (q : ℝ) ((q : ℝ) + 1)) := by
        rw [Set.uIcc_of_le hle]; intro t ht
        exact (hg_at t (by linarith [ht.1])).continuousWithinAt
      have h1 : S q * ((Real.log ((q : ℝ) + 1)) ^ (j + 1) - (Real.log q) ^ (j + 1)) =
          ∫ t in (q : ℝ)..((q : ℝ) + 1), S q * g t := by
        rw [intervalIntegral.integral_const_mul, hftc j q hq1]
      have h2 : α * (((j : ℝ) + 1) / ((j : ℝ) + 2)) *
            ((Real.log ((q : ℝ) + 1)) ^ (j + 2) - (Real.log q) ^ (j + 2)) =
          ∫ t in (q : ℝ)..((q : ℝ) + 1), (α * Real.log t) * g t := by
        rw [← hftc (j + 1) q hq1, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        simp only [g, pow_succ]
        have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
        push_cast; field_simp [hj2]; ring
      rw [h1, h2]
      have hi1 : IntervalIntegrable (fun t => S q * g t) MeasureTheory.volume q (q + 1) :=
        hg_cont.intervalIntegrable.const_mul _
      have hi2 : IntervalIntegrable (fun t => (α * Real.log t) * g t)
          MeasureTheory.volume q (q + 1) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hle]; intro t ht
        have htpos : 0 < t := by linarith [ht.1]
        exact (ContinuousAt.mul (ContinuousAt.mul continuousAt_const
          (Real.continuousAt_log htpos.ne')) (hg_at t htpos)).continuousWithinAt
      rw [← intervalIntegral.integral_sub hi1 hi2,
        ← hftc j q hq1, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      rw [← Real.norm_eq_abs]; refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      apply MeasureTheory.setIntegral_mono_on
      · exact (hi1.sub hi2).1.norm
      · exact (hg_cont.intervalIntegrable.const_mul _).1
      · exact measurableSet_Ioc
      · intro t ht
        have ht1 : 1 ≤ t := by linarith [ht.1]
        have hg_nn : 0 ≤ g t := by
          simp only [g]
          have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
          positivity
        rw [Real.norm_eq_abs, show S q * g t - α * Real.log t * g t =
          (S q - α * Real.log t) * g t by ring, abs_mul, abs_of_nonneg hg_nn]
        apply mul_le_mul_of_nonneg_right _ hg_nn
        have hlog_diff : |Real.log t - Real.log q| ≤ 1 := by
          rw [abs_of_nonneg (Real.log_le_log (by linarith) ht.1.le |> sub_nonneg.mpr)]
          refine (abs_log_sub_log_le (by linarith) ht.1.le).trans ?_
          rw [div_le_one (by linarith)]; linarith [ht.2]
        have hSq := hS_bound q hq1
        have : |S q - α * Real.log t| ≤ |S q - α * Real.log q| + α * |Real.log t - Real.log q| := by
          calc |S q - α * Real.log t|
              = |(S q - α * Real.log q) - α * (Real.log t - Real.log q)| := congr_arg abs (by ring)
            _ ≤ |S q - α * Real.log q| + |α * (Real.log t - Real.log q)| := abs_sub _ _
            _ = |S q - α * Real.log q| + α * |Real.log t - Real.log q| := by
                rw [abs_mul, abs_of_nonneg hα_nn]
        nlinarith
    have htel_aux : ∀ (r n : ℕ), 1 ≤ n →
        ∑ q ∈ Ico 1 n, ((Real.log ((q : ℝ) + 1)) ^ (r + 1) - (Real.log q) ^ (r + 1)) =
          (Real.log n) ^ (r + 1) := by
      intro r n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [sum_Ico_succ_top hk, ih]; push_cast; ring
    have htel : ∀ r : ℕ,
        ∑ q ∈ Ico 1 N, ((Real.log ((q : ℝ) + 1)) ^ (r + 1) - (Real.log q) ^ (r + 1)) =
          (Real.log N) ^ (r + 1) := fun r => htel_aux r N hN1
    have hsum_err : |(∑ q ∈ Ico 1 N, S q *
          ((Real.log ((q : ℝ) + 1)) ^ (j + 1) - (Real.log q) ^ (j + 1))) -
        α * (((j : ℝ) + 1) / ((j : ℝ) + 2)) * (Real.log N) ^ (j + 2)| ≤
        (C₀ + α) * (Real.log N) ^ (j + 1) := by
      rw [← htel (j + 1), mul_sum, ← sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa [← mul_sum, htel j] using sum_le_sum hstep_err
    have htop_err : |S N * (Real.log N) ^ (j + 1) - α * (Real.log N) ^ (j + 2)| ≤
        C₀ * (Real.log N) ^ (j + 1) := by
      rw [show S N * (Real.log N) ^ (j + 1) - α * (Real.log N) ^ (j + 2) =
        (S N - α * Real.log N) * (Real.log N) ^ (j + 1) by rw [pow_succ']; ring,
        abs_mul, abs_of_nonneg (pow_nonneg hlogN_nn _)]
      exact mul_le_mul_of_nonneg_right (hS_bound N hN1) (pow_nonneg hlogN_nn _)
    have hmain_N : |(∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m M),
          (Real.log m) ^ (j + 1) / m) -
        α * (Real.log N) ^ (j + 2) / ((j : ℝ) + 2)| ≤
        (2 * C₀ + α) * (Real.log N) ^ (j + 1) := by
      rw [hlhs, hbyparts N hN1]
      have hid : α * (Real.log N) ^ (j + 2) / ((j : ℝ) + 2) =
          α * (Real.log N) ^ (j + 2) -
            α * (((j : ℝ) + 1) / ((j : ℝ) + 2)) * (Real.log N) ^ (j + 2) := by
        have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hj2]; ring
      rw [hid]
      set u₁ := S N * (Real.log N) ^ (j + 1)
      set v₁ := α * (Real.log N) ^ (j + 2)
      set u₂ := ∑ q ∈ Ico 1 N, S q * ((Real.log ((q : ℝ) + 1)) ^ (j + 1) - (Real.log q) ^ (j + 1))
      set v₂ := α * (((j : ℝ) + 1) / ((j : ℝ) + 2)) * (Real.log N) ^ (j + 2)
      calc |(u₁ - u₂) - (v₁ - v₂)| = |(u₁ - v₁) - (u₂ - v₂)| := congr_arg abs (by ring)
        _ ≤ |u₁ - v₁| + |u₂ - v₂| := abs_sub _ _
        _ ≤ C₀ * (Real.log N) ^ (j + 1) + (C₀ + α) * (Real.log N) ^ (j + 1) :=
            add_le_add htop_err hsum_err
        _ = (2 * C₀ + α) * (Real.log N) ^ (j + 1) := by ring
    -- Replace `log N` by `log x`: `0 ≤ log x - log N ≤ 1`
    have hlog_gap : Real.log x - Real.log N ≤ 1 := by
      refine (abs_log_sub_log_le hNp (Nat.floor_le (by linarith))).trans ?_
      rw [div_le_one hNp]
      have h1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    have hpow_gap : (Real.log x) ^ (j + 2) - (Real.log N) ^ (j + 2) ≤
        ((j : ℝ) + 2) * (Real.log x) ^ (j + 1) := by
      rw [← geom_sum₂_mul (Real.log x) (Real.log N) (j + 2)]
      have h1 : ∑ i ∈ range (j + 2), (Real.log x) ^ i * (Real.log N) ^ (j + 1 - i) ≤
          ∑ _i ∈ range (j + 2), (Real.log x) ^ (j + 1) := by
        apply sum_le_sum; intro i hi
        have hi_le : i ≤ j + 1 := by have := mem_range.mp hi; omega
        calc (Real.log x) ^ i * (Real.log N) ^ (j + 1 - i)
            ≤ (Real.log x) ^ i * (Real.log x) ^ (j + 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogN_nn hlogN_le _) (by positivity)
          _ = (Real.log x) ^ (j + 1) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
      have h2 : ∑ _i ∈ range (j + 2), (Real.log x) ^ (j + 1) =
          ((j : ℝ) + 2) * (Real.log x) ^ (j + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      have hsum_nn : 0 ≤ ∑ i ∈ range (j + 2), (Real.log x) ^ i * (Real.log N) ^ (j + 1 - i) :=
        sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hlogx_nn _) (pow_nonneg hlogN_nn _))
      change (∑ i ∈ range (j + 2), (Real.log x) ^ i * (Real.log N) ^ (j + 1 - i)) *
        (Real.log x - Real.log N) ≤ _
      have hdiff_nn : 0 ≤ Real.log x - Real.log N := sub_nonneg.mpr hlogN_le
      nlinarith
    have hNx_diff : |α * (Real.log N) ^ (j + 2) / ((j : ℝ) + 2) -
        α * (Real.log x) ^ (j + 2) / ((j : ℝ) + 2)| ≤ α * (Real.log x) ^ (j + 1) := by
      have hle_pow : (Real.log N) ^ (j + 2) ≤ (Real.log x) ^ (j + 2) :=
        pow_le_pow_left₀ hlogN_nn hlogN_le _
      rw [abs_sub_comm, show α * (Real.log x) ^ (j + 2) / ((j : ℝ) + 2) -
          α * (Real.log N) ^ (j + 2) / ((j : ℝ) + 2) =
        α * ((Real.log x) ^ (j + 2) - (Real.log N) ^ (j + 2)) / ((j : ℝ) + 2) by ring,
        abs_of_nonneg (div_nonneg (mul_nonneg hα_nn (sub_nonneg.mpr hle_pow)) (by positivity)),
        div_le_iff₀ (by positivity)]
      calc α * ((Real.log x) ^ (j + 2) - (Real.log N) ^ (j + 2))
          ≤ α * (((j : ℝ) + 2) * (Real.log x) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left hpow_gap hα_nn
        _ = α * (Real.log x) ^ (j + 1) * ((j : ℝ) + 2) := by ring
    have hpow_mono : (Real.log N) ^ (j + 1) ≤ (1 + Real.log x) ^ (j + 1) :=
      pow_le_pow_left₀ hlogN_nn (by linarith) _
    have hpow_mono2 : (Real.log x) ^ (j + 1) ≤ (1 + Real.log x) ^ (j + 1) :=
      pow_le_pow_left₀ hlogx_nn (by linarith) _
    have hcast : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    set S_sum := ∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m M), (Real.log m) ^ (j + 1) / m
    calc |S_sum - α * (Real.log x) ^ (j + 2) / ((j : ℝ) + 2)|
        ≤ |S_sum - α * (Real.log N) ^ (j + 2) / ((j : ℝ) + 2)| +
          |α * (Real.log N) ^ (j + 2) / ((j : ℝ) + 2) -
            α * (Real.log x) ^ (j + 2) / ((j : ℝ) + 2)| := abs_sub_le _ _ _
      _ ≤ (2 * C₀ + α) * (Real.log N) ^ (j + 1) + α * (Real.log x) ^ (j + 1) :=
          add_le_add hmain_N hNx_diff
      _ ≤ (2 * C₀ + α) * (1 + Real.log x) ^ (j + 1) + α * (1 + Real.log x) ^ (j + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_mono (by linarith))
            (mul_le_mul_of_nonneg_left hpow_mono2 hα_nn)
      _ ≤ (2 * C₀ + 4 * α + 2) * (1 + Real.log x) ^ (j + 1) := by
          have hp1 : 0 ≤ (1 + Real.log x) ^ (j + 1) := by positivity
          nlinarith

/-- Recursive `k`-fold coprime divisor sum `∑_{m_1 ⋯ m_k ≤ x, (m_i, M)=1} 1/(m_1 ⋯ m_k)`. -/
noncomputable def coprimeDivSum (M : ℕ) : ℕ → ℝ → ℝ
  | 0, x => if 1 ≤ x then 1 else 0
  | k + 1, x =>
      ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M),
        ((1 : ℝ) / m) * coprimeDivSum M k (x / m)

lemma coprimeDivSum_nonneg (M k : ℕ) (x : ℝ) : 0 ≤ coprimeDivSum M k x := by
  induction k generalizing x with
  | zero => simp only [coprimeDivSum]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [coprimeDivSum]
    exact sum_nonneg (fun m _ => mul_nonneg (by positivity) (ih _))

lemma coprimeDivSum_mono (M k : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    coprimeDivSum M k x ≤ coprimeDivSum M k y := by
  induction k generalizing x y with
  | zero =>
    simp only [coprimeDivSum]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; linarith
    · norm_num
    · exact le_rfl
  | succ k ih =>
    by_cases hx : x < 0
    · have : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx.le
      simp only [coprimeDivSum, this]
      have hemp : Icc 1 0 = ∅ := by simp
      rw [hemp, filter_empty, sum_empty]
      exact sum_nonneg (fun m _ => mul_nonneg (by positivity) (coprimeDivSum_nonneg M k _))
    · push Not at hx
      simp only [coprimeDivSum]
      calc ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M),
            ((1 : ℝ) / m) * coprimeDivSum M k (x / m)
          ≤ ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M),
              ((1 : ℝ) / m) * coprimeDivSum M k (y / m) := by
            apply sum_le_sum; intro m _
            exact mul_le_mul_of_nonneg_left
              (ih (div_le_div_of_nonneg_right hxy (by positivity))) (by positivity)
        _ ≤ ∑ m ∈ (Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m M),
              ((1 : ℝ) / m) * coprimeDivSum M k (y / m) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro m hm
              simp only [mem_filter, mem_Icc] at hm ⊢
              exact ⟨⟨hm.1.1, hm.1.2.trans (Nat.floor_mono hxy)⟩, hm.2⟩
            · intro m _ _; exact mul_nonneg (by positivity) (coprimeDivSum_nonneg M k _)

lemma alternating_binom_inv_sum (k : ℕ) :
    ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j / ((j : ℝ) + 1) =
      1 / ((k : ℝ) + 1) := by
  have h1 : ∫ u in (0 : ℝ)..1, (1 - u) ^ k = 1 / ((k : ℝ) + 1) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => - (1 - t) ^ (k + 1) / ((k : ℝ) + 1)) ((1 - u) ^ k) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => - (1 - t) ^ (k + 1) / ((k : ℝ) + 1))
          (-(((k + 1 : ℕ) : ℝ) * (1 - u) ^ (k + 1 - 1) * (-1)) / ((k : ℝ) + 1)) u :=
        (h1.pow (k + 1)).neg.div_const ((k : ℝ) + 1)
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have heq : -(((k + 1 : ℕ) : ℝ) * (1 - u) ^ (k + 1 - 1) * (-1)) / ((k : ℝ) + 1) =
          (1 - u) ^ k := by
        simp only [Nat.add_sub_cancel]; push_cast; field_simp [hk1]
      rwa [heq] at h2
    have hcont : ContinuousOn (fun u : ℝ => (1 - u) ^ k) (Set.uIcc 0 1) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp; ring
  have h2 : ∫ u in (0 : ℝ)..1, (1 - u) ^ k =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j / ((j : ℝ) + 1) := by
    have hexp : ∀ u : ℝ, (1 - u) ^ k =
        ∑ j ∈ range (k + 1), ((k.choose j : ℝ) * (-1 : ℝ) ^ j) * u ^ j := by
      intro u
      rw [sub_eq_add_neg, add_comm, add_pow]
      apply sum_congr rfl; intro j _
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl; intro j _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp; ring
    · intro j _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  linarith

lemma coprimeDivSum_approx {M : ℕ} (hM : 2 ≤ M) :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |coprimeDivSum M k x -
        ((Nat.totient M : ℝ) / M) ^ k * (Real.log x) ^ k / k.factorial| ≤
        C * (1 + Real.log x) ^ (k - 1) := by
  intro k hk
  set α : ℝ := (Nat.totient M : ℝ) / M
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨C₀, hC₀, h0⟩ := sum_coprime_inv_approx hM
    refine ⟨C₀, hC₀, fun x hx => ?_⟩
    have heq : coprimeDivSum M 1 x =
        ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M), (1 : ℝ) / m := by
      simp only [coprimeDivSum]
      apply sum_congr rfl; intro m hm
      have hmx : (m : ℝ) ≤ x :=
        (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hm).1).2
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hm).1).1
      rw [if_pos ((one_le_div hmpos).mpr hmx), mul_one]
    simpa [heq] using h0 x hx
  | succ k hk ih =>
    obtain ⟨Ck, hCk, hIk⟩ := ih
    choose Dj hDj_nn hDj using fun j : ℕ => sum_coprime_log_pow_approx hM j
    have hD0_nn : 0 ≤ Dj 0 := hDj_nn 0
    have hsumD_nn : 0 ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Dj j :=
      sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hDj_nn j)
    set C_err : ℝ := Ck * (α + Dj 0)
    set C_bin : ℝ := (α ^ k / k.factorial) *
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Dj j
    refine ⟨C_err + C_bin, by positivity, ?_⟩
    intro x hx
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    set S := (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M)
    have hmain_split :
        |coprimeDivSum M (k + 1) x -
          ∑ m ∈ S, ((1 : ℝ) / m) * (α ^ k * (Real.log (x / m)) ^ k / k.factorial)| ≤
          C_err * (1 + Real.log x) ^ k := by
      simp only [coprimeDivSum]
      change |∑ m ∈ S, _ - ∑ m ∈ S, _| ≤ _
      rw [← sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ S,
          |((1 : ℝ) / m) * coprimeDivSum M k (x / m) -
            ((1 : ℝ) / m) * (α ^ k * (Real.log (x / m)) ^ k / k.factorial)| ≤
            ((1 : ℝ) / m) * (Ck * (1 + Real.log x) ^ (k - 1)) := by
        intro m hm
        have hmi := mem_Icc.mp (mem_filter.mp hm).1
        have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hmi.1
        have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hmi.2
        have hxm1 : 1 ≤ x / m := (one_le_div hmpos).mpr hmx
        have hxm_le : x / m ≤ x := div_le_self (by linarith) (by exact_mod_cast hmi.1)
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (hIk (x / m) hxm1).trans ?_
        apply mul_le_mul_of_nonneg_left _ hCk
        apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hxm1])
        linarith [Real.log_le_log (by linarith) hxm_le]
      refine (sum_le_sum hterm).trans ?_
      rw [← sum_mul]
      have hS0 : ∑ m ∈ S, (1 : ℝ) / m ≤ (α + Dj 0) * (1 + Real.log x) := by
        have h := (abs_le.mp (hDj 0 x hx)).2
        simp only [pow_zero, pow_one, Nat.cast_zero, zero_add, div_one, mul_one] at h
        have hα_nn : 0 ≤ α := by positivity
        have hD0 := hDj_nn 0
        nlinarith
      calc (∑ m ∈ S, (1 : ℝ) / m) * (Ck * (1 + Real.log x) ^ (k - 1))
          ≤ ((α + Dj 0) * (1 + Real.log x)) * (Ck * (1 + Real.log x) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hS0 (by positivity)
        _ = C_err * ((1 + Real.log x) ^ 1 * (1 + Real.log x) ^ (k - 1)) := by
            simp only [C_err, pow_one]; ring
        _ = C_err * (1 + Real.log x) ^ k := by rw [← pow_add, show 1 + (k - 1) = k by omega]
    -- Expand `(log x - log m)^k` by binomial theorem
    have hbin_eq : ∑ m ∈ S, ((1 : ℝ) / m) * (α ^ k * (Real.log (x / m)) ^ k / k.factorial) =
        (α ^ k / k.factorial) * ∑ j ∈ range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.log x) ^ (k - j) *
            (∑ m ∈ S, (Real.log m) ^ j / m) := by
      have h1 : ∀ m ∈ S, ((1 : ℝ) / m) * (α ^ k * (Real.log (x / m)) ^ k / k.factorial) =
          (α ^ k / k.factorial) * ∑ j ∈ range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.log x) ^ (k - j) *
              ((Real.log m) ^ j / m) := by
        intro m hm
        have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hm).1).1
        rw [Real.log_div (by linarith) hmpos.ne', sub_eq_add_neg, add_comm, add_pow]
        have : ∑ j ∈ range (k + 1), (-Real.log m) ^ j * (Real.log x) ^ (k - j) * (k.choose j : ℝ) =
            (m : ℝ) * ∑ j ∈ range (k + 1),
              (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.log x) ^ (k - j) *
                ((Real.log m) ^ j / m) := by
          rw [mul_sum]; apply sum_congr rfl; intro j _
          rw [neg_eq_neg_one_mul, mul_pow]
          field_simp [hmpos.ne']
        rw [this]; field_simp [hmpos.ne']
      rw [sum_congr rfl h1, ← mul_sum, sum_comm]
      congr 1; apply sum_congr rfl; intro j _; rw [mul_sum]
    have htarget : α ^ (k + 1) * (Real.log x) ^ (k + 1) / (k + 1).factorial =
        (α ^ k / k.factorial) * ∑ j ∈ range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.log x) ^ (k - j) *
            (α * (Real.log x) ^ (j + 1) / ((j : ℝ) + 1)) := by
      have h1 : ∑ j ∈ range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.log x) ^ (k - j) *
              (α * (Real.log x) ^ (j + 1) / ((j : ℝ) + 1)) =
          α * (Real.log x) ^ (k + 1) *
            ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j / ((j : ℝ) + 1) := by
        rw [mul_sum]; apply sum_congr rfl; intro j hj
        have hjk : j ≤ k := by have := mem_range.mp hj; omega
        have hpow : (Real.log x) ^ (k - j) * (Real.log x) ^ (j + 1) =
            (Real.log x) ^ (k + 1) := by rw [← pow_add, show k - j + (j + 1) = k + 1 by omega]
        calc (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.log x) ^ (k - j) *
              (α * (Real.log x) ^ (j + 1) / ((j : ℝ) + 1))
            = α * ((Real.log x) ^ (k - j) * (Real.log x) ^ (j + 1)) *
              ((k.choose j : ℝ) * (-1 : ℝ) ^ j / ((j : ℝ) + 1)) := by ring
          _ = _ := by rw [hpow]
      rw [h1, alternating_binom_inv_sum k, Nat.factorial_succ]
      push_cast
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [pow_succ]; field_simp [hk1, hkf]
    have hbin_err :
        |(∑ m ∈ S, ((1 : ℝ) / m) * (α ^ k * (Real.log (x / m)) ^ k / k.factorial)) -
          α ^ (k + 1) * (Real.log x) ^ (k + 1) / (k + 1).factorial| ≤
          C_bin * (1 + Real.log x) ^ k := by
      rw [hbin_eq, htarget, ← mul_sub, ← sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity)]
      simp only [C_bin, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      have hjk : j ≤ k := by have := mem_range.mp hj; omega
      rw [show (k.choose j : ℝ) * ((-1 : ℝ) ^ j * ((Real.log x) ^ (k - j) *
              (∑ m ∈ S, (Real.log m) ^ j / m))) -
            (k.choose j : ℝ) * ((-1 : ℝ) ^ j * ((Real.log x) ^ (k - j) *
              (α * (Real.log x) ^ (j + 1) / ((j : ℝ) + 1)))) =
          (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.log x) ^ (k - j) *
            ((∑ m ∈ S, (Real.log m) ^ j / m) - α * (Real.log x) ^ (j + 1) / ((j : ℝ) + 1)) by ring,
        abs_mul, abs_mul, abs_mul, abs_neg_one_pow, mul_one,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hlogx _)]
      calc (k.choose j : ℝ) * (Real.log x) ^ (k - j) *
            |(∑ m ∈ S, (Real.log m) ^ j / m) - α * (Real.log x) ^ (j + 1) / ((j : ℝ) + 1)|
          ≤ (k.choose j : ℝ) * (1 + Real.log x) ^ (k - j) *
              (Dj j * (1 + Real.log x) ^ j) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogx (by linarith) _)
                (Nat.cast_nonneg _)
            · exact hDj j x hx
            · exact abs_nonneg _
            · positivity
        _ = (k.choose j : ℝ) * (Dj j * ((1 + Real.log x) ^ (k - j) * (1 + Real.log x) ^ j)) := by
            ring
        _ = (k.choose j : ℝ) * Dj j * (1 + Real.log x) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hjk, mul_assoc]
    simp only [Nat.add_sub_cancel]
    calc |coprimeDivSum M (k + 1) x -
          α ^ (k + 1) * (Real.log x) ^ (k + 1) / (k + 1).factorial|
        ≤ |coprimeDivSum M (k + 1) x -
            ∑ m ∈ S, ((1 : ℝ) / m) * (α ^ k * (Real.log (x / m)) ^ k / k.factorial)| +
          |(∑ m ∈ S, ((1 : ℝ) / m) * (α ^ k * (Real.log (x / m)) ^ k / k.factorial)) -
            α ^ (k + 1) * (Real.log x) ^ (k + 1) / (k + 1).factorial| := abs_sub_le _ _ _
      _ ≤ C_err * (1 + Real.log x) ^ k + C_bin * (1 + Real.log x) ^ k :=
          add_le_add hmain_split hbin_err
      _ = (C_err + C_bin) * (1 + Real.log x) ^ k := by ring


/-! ### Part 3: Selberg λ² Sieve Diagonalization & Weighted Equal-ω Pigeonhole -/

/-- Sieve support `{d ∈ [1, ⌊R⌋₊] | Squarefree d ∧ d.Coprime M}`. -/
noncomputable def sieveSupp (M : ℕ) (R : ℝ) : Finset ℕ :=
  (Icc 1 ⌊R⌋₊).filter fun d : ℕ => Squarefree d ∧ Nat.Coprime d M

/-- Signed Möbius factor `(-1)^(ω(d))` on squarefree integers. -/
def mobSign (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

/-- Selberg diagonal factor `f_K(r) = ∏_{p ∣ r} (p / K - 1)`. -/
noncomputable def selbergF (K r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, ((p : ℝ) / K - 1)

/-- `K^(ω(d))` as a real number. -/
def omegaPow (K d : ℕ) : ℝ := (K : ℝ) ^ d.primeFactors.card

/-- Selberg weight `λ_d` constructed from diagonal vector `η`. -/
noncomputable def selbergLam (K M : ℕ) (R : ℝ) (η : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∈ sieveSupp M R then
    mobSign d * ((d : ℝ) / omegaPow K d) *
      ∑ r ∈ (sieveSupp M R).filter (fun r => d ∣ r), η r / selbergF K r
  else 0

lemma selbergF_pos {K M r : ℕ} (hK : 1 ≤ K) (hprime : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M)
    (hcop : Nat.Coprime r M) : 1 ≤ selbergF K r := by
  simp only [selbergF]
  apply one_le_prod
  intro p hp
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hdr : p ∣ r := (Nat.mem_primeFactors.mp hp).2.1
  have hpgt : 2 * K < p := by
    by_contra hle; push Not at hle
    have hdM : p ∣ M := hprime p hpp hle
    exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdr hdM)
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have : (2 : ℝ) * K ≤ p := by exact_mod_cast hpgt.le
  rw [le_sub_iff_add_le, le_div_iff₀ hKp]
  linarith

lemma selbergF_mul_of_coprime {K a b : ℕ} (hcop : Nat.Coprime a b) :
    selbergF K (a * b) = selbergF K a * selbergF K b := by
  simp only [selbergF, hcop.primeFactors_mul]
  exact prod_union hcop.disjoint_primeFactors

lemma omegaPow_mul_of_coprime {K a b : ℕ} (hcop : Nat.Coprime a b) :
    omegaPow K (a * b) = omegaPow K a * omegaPow K b := by
  simp only [omegaPow, hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors,
    pow_add]

lemma mobSign_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    mobSign (a * b) = mobSign a * mobSign b := by
  simp only [mobSign, hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors,
    pow_add]

lemma sum_selbergF_divisors {K d : ℕ} (hK : 1 ≤ K) (hd : Squarefree d) :
    ∑ r ∈ d.divisors, selbergF K r = (d : ℝ) / omegaPow K d := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hprod : ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) / K - 1)) = (d : ℝ) / omegaPow K d := by
    have h1 : ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) / K - 1)) =
        (∏ p ∈ d.primeFactors, (p : ℝ)) / (K : ℝ) ^ d.primeFactors.card := by
      simp only [add_sub_cancel, prod_div_distrib, prod_const]
    rw [h1, omegaPow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [← hprod, Finset.prod_one_add]
  refine sum_bij (fun r _ => r.primeFactors) ?_ ?_ ?_ ?_
  · intro r hr
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hr) hd.ne_zero)
  · intro r₁ hr₁ r₂ hr₂ heq
    have hsq₁ : Squarefree r₁ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr₁)
    have hsq₂ : Squarefree r₂ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr₂)
    rw [← Nat.prod_primeFactors_of_squarefree hsq₁, ← Nat.prod_primeFactors_of_squarefree hsq₂, heq]
  · intro s hs
    have hsub : s ⊆ d.primeFactors := mem_powerset.mp hs
    have hps : ∀ p ∈ s, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1
    have hdvd : (∏ p ∈ s, p) ∣ d := by
      rw [← Nat.prod_primeFactors_of_squarefree hd]
      exact prod_dvd_prod_of_subset s d.primeFactors id hsub
    refine ⟨∏ p ∈ s, p, Nat.mem_divisors.mpr ⟨hdvd, hd.ne_zero⟩, ?_⟩
    exact Nat.primeFactors_prod hps
  · intro r _; rfl

lemma sum_mobSign_interval {r s : ℕ} (hs : Squarefree s) (hrs : r ∣ s) :
    ∑ d ∈ s.divisors.filter (fun d => r ∣ d), mobSign d = if r = s then mobSign r else 0 := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hs0 hrs
  set q := s / r
  have hmul : s = r * q := (Nat.mul_div_cancel' hrs).symm
  have hsq_r : Squarefree r := hs.squarefree_of_dvd hrs
  have hsq_q : Squarefree q := hs.squarefree_of_dvd ⟨r, by rw [hmul, mul_comm]⟩
  have hcop_rq : Nat.Coprime r q := Nat.coprime_of_squarefree_mul (hmul ▸ hs)
  have hbij : ∑ d ∈ s.divisors.filter (fun d => r ∣ d), mobSign d =
      mobSign r * ∑ e ∈ q.divisors, mobSign e := by
    rw [mul_sum]
    refine sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
    · intro d hd
      rcases mem_filter.mp hd with ⟨hds, hrd⟩
      have hdvd : d / r ∣ q := by
        rcases Nat.dvd_of_mem_divisors hds with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : r * q = r * (d / r * k) := by
          rw [← hmul, hk, ← mul_assoc, Nat.mul_div_cancel' hrd]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) this
      exact Nat.mem_divisors.mpr ⟨hdvd, hsq_q.ne_zero⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := (mem_filter.mp hd₁).2
      have h2 := (mem_filter.mp hd₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro e he
      have heq' : e ∣ q := Nat.dvd_of_mem_divisors he
      refine ⟨r * e, mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hmul ▸ mul_dvd_mul_left r heq', hs0⟩, dvd_mul_right r e⟩,
        Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hr0)⟩
    · intro d hd
      have hrd := (mem_filter.mp hd).2
      have heq' : d / r ∣ q := by
        rcases Nat.dvd_of_mem_divisors (mem_filter.mp hd).1 with ⟨k, hk⟩
        refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) ?_⟩
        rw [← hmul, hk, ← mul_assoc, Nat.mul_div_cancel' hrd]
      have hcop : Nat.Coprime r (d / r) := hcop_rq.coprime_dvd_right heq'
      have hdm : d = r * (d / r) := (Nat.mul_div_cancel' hrd).symm
      conv_lhs => rw [hdm]
      exact mobSign_mul_of_coprime hcop
  rw [hbij]
  have hqsum : ∑ e ∈ q.divisors, mobSign e = ∏ p ∈ q.primeFactors, (1 + (-1 : ℝ)) := by
    rw [Finset.prod_one_add]
    refine sum_bij (fun e _ => e.primeFactors) ?_ ?_ ?_ ?_
    · intro e he
      exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) hsq_q.ne_zero)
    · intro e₁ he₁ e₂ he₂ h
      rw [← Nat.prod_primeFactors_of_squarefree (hsq_q.squarefree_of_dvd (Nat.dvd_of_mem_divisors he₁)),
        ← Nat.prod_primeFactors_of_squarefree (hsq_q.squarefree_of_dvd (Nat.dvd_of_mem_divisors he₂)), h]
    · intro t ht
      have hsub := mem_powerset.mp ht
      refine ⟨∏ p ∈ t, p, Nat.mem_divisors.mpr
        ⟨Nat.prod_primeFactors_of_squarefree hsq_q ▸ prod_dvd_prod_of_subset t _ id hsub,
          hsq_q.ne_zero⟩,
        Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1⟩
    · intro e _; simp [mobSign]
  rw [hqsum]
  by_cases hrs_eq : r = s
  · subst hrs_eq
    have hq1 : q = 1 := Nat.div_self (Nat.pos_of_ne_zero hr0)
    simp [hq1]
  · rw [if_neg hrs_eq]
    have hq_ne1 : q ≠ 1 := fun h1 => hrs_eq (by rw [hmul, h1, mul_one])
    obtain ⟨p, hpp, hpq⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hpmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpq, hsq_q.ne_zero⟩
    have h0 : ∏ x ∈ q.primeFactors, (1 + (-1 : ℝ)) = 0 :=
      prod_eq_zero hpmem (by ring)
    rw [h0, mul_zero]

/-- Möbius inversion for `selbergLam`. -/
lemma selberg_mobius {K M : ℕ} (hK : 1 ≤ K) {R : ℝ} (η : ℕ → ℝ)
    {r : ℕ} (hr : r ∈ sieveSupp M R) :
    ∑ d ∈ (sieveSupp M R).filter (fun d => r ∣ d),
      omegaPow K d * selbergLam K M R η d / d =
      mobSign r * η r / selbergF K r := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1 : ∀ d ∈ (sieveSupp M R).filter (fun d => r ∣ d),
      omegaPow K d * selbergLam K M R η d / d =
        mobSign d * ∑ s ∈ (sieveSupp M R).filter (fun s => d ∣ s), η s / selbergF K s := by
    intro d hd
    have hds : d ∈ sieveSupp M R := (mem_filter.mp hd).1
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hds).1).1
    have hop : (0 : ℝ) < omegaPow K d := by simp only [omegaPow]; positivity
    simp only [selbergLam, if_pos hds]
    field_simp [hdp.ne', hop.ne']
  rw [sum_congr rfl h1]
  have hswap : ∑ d ∈ (sieveSupp M R).filter (fun d => r ∣ d),
        mobSign d * ∑ s ∈ (sieveSupp M R).filter (fun s => d ∣ s), η s / selbergF K s =
      ∑ s ∈ (sieveSupp M R).filter (fun s => r ∣ s),
        (η s / selbergF K s) * ∑ d ∈ s.divisors.filter (fun d => r ∣ d), mobSign d := by
    simp_rw [mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, s⟩ h
      simp only [mem_sigma, mem_filter] at h ⊢
      have hs0 : s ≠ 0 := (mem_filter.mp h.2.1).2.1.ne_zero
      exact ⟨⟨h.2.1, dvd_trans h.1.2 h.2.2⟩, Nat.mem_divisors.mpr ⟨h.2.2, hs0⟩, h.1.2⟩
    · rintro ⟨d₁, s₁⟩ _ ⟨d₂, s₂⟩ _ h
      cases h; rfl
    · rintro ⟨s, d⟩ h
      simp only [mem_sigma, mem_filter] at h ⊢
      have hs_supp := mem_filter.mp h.1.1
      have hds : d ∣ s := Nat.dvd_of_mem_divisors h.2.1
      have hs_pos : 0 < s := (mem_Icc.mp hs_supp.1).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hds hs_pos
      have hd_le : d ≤ ⌊R⌋₊ := (Nat.le_of_dvd hs_pos hds).trans (mem_Icc.mp hs_supp.1).2
      have hd_supp : d ∈ sieveSupp M R := mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_le⟩,
        hs_supp.2.1.squarefree_of_dvd hds, hs_supp.2.2.coprime_dvd_left hds⟩
      exact ⟨⟨d, s⟩, ⟨⟨hd_supp, h.2.2⟩, h.1.1, hds⟩, rfl⟩
    · rintro ⟨d, s⟩ _; ring
  rw [hswap]
  have h2 : ∀ s ∈ (sieveSupp M R).filter (fun s => r ∣ s),
      (η s / selbergF K s) * ∑ d ∈ s.divisors.filter (fun d => r ∣ d), mobSign d =
        if r = s then mobSign r * η r / selbergF K r else 0 := by
    intro s hs
    have hsq : Squarefree s := (mem_filter.mp (mem_filter.mp hs).1).2.1
    rw [sum_mobSign_interval hsq (mem_filter.mp hs).2]
    split_ifs with heq
    · subst heq; ring
    · ring
  rw [sum_congr rfl h2]
  have hrmem : r ∈ (sieveSupp M R).filter (fun s => r ∣ s) := mem_filter.mpr ⟨hr, dvd_refl r⟩
  simp [hrmem]

/-- Exact Selberg quadratic form diagonalization. -/
lemma selberg_diag {K M : ℕ} (hK : 1 ≤ K) (hprime : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M)
    {R : ℝ} (η : ℕ → ℝ) :
    ∑ d₁ ∈ sieveSupp M R, ∑ d₂ ∈ sieveSupp M R,
      selbergLam K M R η d₁ * selbergLam K M R η d₂ *
        (omegaPow K (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) =
      ∑ r ∈ sieveSupp M R, (η r) ^ 2 / selbergF K r := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlcm : ∀ d₁ ∈ sieveSupp M R, ∀ d₂ ∈ sieveSupp M R,
      selbergLam K M R η d₁ * selbergLam K M R η d₂ *
        (omegaPow K (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) =
        ∑ r ∈ (sieveSupp M R).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
          selbergF K r * (omegaPow K d₁ * selbergLam K M R η d₁ / d₁) *
            (omegaPow K d₂ * selbergLam K M R η d₂ / d₂) := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := mem_filter.mp hd₁
    have h2 := mem_filter.mp hd₂
    have hd₁_pos : 0 < d₁ := (mem_Icc.mp h1.1).1
    have hd₂_pos : 0 < d₂ := (mem_Icc.mp h2.1).1
    set g := Nat.gcd d₁ d₂
    set l := Nat.lcm d₁ d₂
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
    have hl_pos : 0 < l := Nat.lcm_pos hd₁_pos hd₂_pos
    have hg_sq : Squarefree g := h1.2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hgl : g * l = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have homega_gl : omegaPow K g * omegaPow K l = omegaPow K d₁ * omegaPow K d₂ := by
      simp only [omegaPow, ← pow_add]
      congr 1
      have hunion : l.primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, mem_union, hl_pos.ne', hd₁_pos.ne', hd₂_pos.ne',
          ne_eq, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hp, hpl⟩
          have : p ∣ d₁ * d₂ := hpl.trans (Nat.lcm_dvd_mul d₁ d₂)
          exact (hp.dvd_mul.mp this).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
        · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
          · exact ⟨hp, h.trans (Nat.dvd_lcm_left d₁ d₂)⟩
          · exact ⟨hp, h.trans (Nat.dvd_lcm_right d₁ d₂)⟩
      have hinter : g.primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, mem_inter, hg_pos.ne', hd₁_pos.ne', hd₂_pos.ne',
          ne_eq, not_false_eq_true, and_true]
        exact ⟨fun ⟨hp, h⟩ => ⟨⟨hp, h.trans (Nat.gcd_dvd_left _ _)⟩,
            hp, h.trans (Nat.gcd_dvd_right _ _)⟩,
          fun ⟨⟨hp, h1⟩, _, h2⟩ => ⟨hp, Nat.dvd_gcd h1 h2⟩⟩
      rw [hunion, hinter, add_comm, card_union_add_card_inter]
    have hdiv_eq : g.divisors = (sieveSupp M R).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
      ext r
      simp only [Nat.mem_divisors, hg_pos.ne', ne_eq, not_false_eq_true, and_true,
        mem_filter, sieveSupp, mem_Icc]
      rw [show r ∣ g ↔ r ∣ d₁ ∧ r ∣ d₂ from Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨hr1, hr2⟩
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr1 hd₁_pos
        exact ⟨⟨⟨hr_pos, (Nat.le_of_dvd hd₁_pos hr1).trans (mem_Icc.mp h1.1).2⟩,
          h1.2.1.squarefree_of_dvd hr1, h1.2.2.coprime_dvd_left hr1⟩, hr1, hr2⟩
      · exact fun h => h.2
    have hratio : omegaPow K l / (l : ℝ) =
        (omegaPow K d₁ / d₁) * (omegaPow K d₂ / d₂) * ((g : ℝ) / omegaPow K g) := by
      have hgl_r : (g : ℝ) * l = (d₁ : ℝ) * d₂ := by exact_mod_cast hgl
      have hog : omegaPow K g ≠ 0 := by simp only [omegaPow]; positivity
      have hd₁r : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
      have hd₂r : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
      have hlr : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
      field_simp [hog, hd₁r, hd₂r, hlr]
      linear_combination (d₁ : ℝ) * d₂ * homega_gl - omegaPow K d₁ * omegaPow K d₂ * hgl_r
    rw [hratio, ← sum_selbergF_divisors hK hg_sq, hdiv_eq, ← sum_mul, ← sum_mul]
    rw [show selbergLam K M R η d₁ * selbergLam K M R η d₂ *
        (omegaPow K d₁ / d₁ * (omegaPow K d₂ / d₂) *
          ∑ r ∈ (sieveSupp M R).filter (fun r => r ∣ d₁ ∧ r ∣ d₂), selbergF K r) =
      (∑ r ∈ (sieveSupp M R).filter (fun r => r ∣ d₁ ∧ r ∣ d₂), selbergF K r) *
        (omegaPow K d₁ * selbergLam K M R η d₁ / d₁) *
        (omegaPow K d₂ * selbergLam K M R η d₂ / d₂) by ring]
  calc ∑ d₁ ∈ sieveSupp M R, ∑ d₂ ∈ sieveSupp M R,
        selbergLam K M R η d₁ * selbergLam K M R η d₂ *
          (omegaPow K (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))
      = ∑ d₁ ∈ sieveSupp M R, ∑ d₂ ∈ sieveSupp M R,
          ∑ r ∈ (sieveSupp M R).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
            selbergF K r * (omegaPow K d₁ * selbergLam K M R η d₁ / d₁) *
              (omegaPow K d₂ * selbergLam K M R η d₂ / d₂) :=
        sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => hlcm d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ sieveSupp M R, selbergF K r *
          (∑ d ∈ (sieveSupp M R).filter (fun d => r ∣ d),
            omegaPow K d * selbergLam K M R η d / d) ^ 2 := by
        trans ∑ r ∈ sieveSupp M R,
          ∑ d₁ ∈ (sieveSupp M R).filter (fun d => r ∣ d),
            ∑ d₂ ∈ (sieveSupp M R).filter (fun d => r ∣ d),
              selbergF K r * (omegaPow K d₁ * selbergLam K M R η d₁ / d₁) *
                (omegaPow K d₂ * selbergLam K M R η d₂ / d₂)
        · simp_rw [sum_filter]
          rw [sum_comm]
          conv_lhs => arg 2; ext d₂; rw [sum_comm]
          rw [sum_comm]
          apply sum_congr rfl; intro r _
          apply sum_congr rfl; intro d₁ _
          by_cases h1 : r ∣ d₁
          · simp only [h1, and_true]
            apply sum_congr rfl; intro d₂ _; split_ifs <;> ring
          · simp [h1]
        · apply sum_congr rfl; intro r _
          rw [sq, sum_mul, mul_sum]
          apply sum_congr rfl; intro d₁ _
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro d₂ _; ring
    _ = ∑ r ∈ sieveSupp M R, (η r) ^ 2 / selbergF K r := by
        apply sum_congr rfl; intro r hr
        rw [selberg_mobius hK η hr]
        have hf : selbergF K r ≠ 0 := by
          have h1 := selbergF_pos hK hprime (mem_filter.mp hr).2.2
          linarith
        have hm2 : (mobSign r) ^ 2 = 1 := by simp [mobSign, ← pow_mul]
        field_simp [hf]
        rw [hm2, one_mul]

/-- Prime-restricted Selberg weight identity: `λ_d + λ_{p d}` equals `selbergLam` on `p * M`
with shifted diagonal vector `r ↦ η r - η (p * r)` (where `η s = 0` for `s > R`). -/
lemma selbergLam_prime_shift {K M p : ℕ} (hK : 1 ≤ K) (hp : p.Prime)
    (hpM : ¬ p ∣ M) (hpK : K < p) {R : ℝ} (η : ℕ → ℝ) (hη_out : ∀ s : ℕ, (R : ℝ) < s → η s = 0)
    {d : ℕ} (hd : d ∈ sieveSupp (p * M) R) :
    selbergLam K M R η d + selbergLam K M R η (p * d) =
      selbergLam K (p * M) R (fun r => η r - η (p * r)) d := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hd_info := mem_filter.mp hd
  have hd_pos : 0 < d := (mem_Icc.mp hd_info.1).1
  have hd_sq : Squarefree d := hd_info.2.1
  have hd_cop_p : Nat.Coprime d p := hd_info.2.2.coprime_mul_right_right
  have hd_cop_M : Nat.Coprime d M := hd_info.2.2.coprime_mul_left_right
  have hd_M : d ∈ sieveSupp M R := mem_filter.mpr ⟨hd_info.1, hd_sq, hd_cop_M⟩
  have hfp : selbergF K p = (p : ℝ) / K - 1 := by simp [selbergF, hp.primeFactors]
  have hfp_ne : selbergF K p ≠ 0 := by
    rw [hfp]; have : (K : ℝ) < p := by exact_mod_cast hpK
    intro h0; have := (sub_eq_zero.mp h0); rw [div_eq_one_iff_eq hKp.ne'] at this; linarith
  -- Split `{r ∈ sieveSupp M R | d ∣ r}` into `¬ p ∣ r` and `p ∣ r`
  have hsplit : ∑ r ∈ (sieveSupp M R).filter (fun r => d ∣ r), η r / selbergF K r =
      (∑ r ∈ (sieveSupp (p * M) R).filter (fun r => d ∣ r), η r / selbergF K r) +
      (1 / selbergF K p) *
        ∑ r' ∈ (sieveSupp (p * M) R).filter (fun r' => d ∣ r' ∧ p * r' ≤ ⌊R⌋₊),
          η (p * r') / selbergF K r' := by
    rw [← sum_filter_add_sum_filter_not _ (fun r : ℕ => ¬ p ∣ r)]
    congr 1
    · apply sum_congr _ (fun _ _ => rfl)
      ext r; simp only [sieveSupp, mem_filter, Nat.coprime_mul_iff_right]
      constructor
      · rintro ⟨⟨⟨hI, hsq, hcM⟩, hdr⟩, hnp⟩
        exact ⟨⟨hI, hsq, (hp.coprime_iff_not_dvd.mpr hnp).symm, hcM⟩, hdr⟩
      · rintro ⟨⟨hI, hsq, hcp, hcM⟩, hdr⟩
        exact ⟨⟨⟨hI, hsq, hcM⟩, hdr⟩, fun hpr => hp.not_dvd_one (hcp.gcd_eq_one ▸ Nat.dvd_gcd hpr (dvd_refl p))⟩
    · rw [mul_sum]
      refine sum_bij (fun r _ => r / p) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [mem_filter, sieveSupp, mem_Icc, not_not, Nat.coprime_mul_iff_right] at hr ⊢
        rcases hr with ⟨⟨⟨⟨hr1, hrR⟩, hsq, hcM⟩, hdr⟩, hpr⟩
        have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpr
        have hr'_pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr1 hpr) hp.pos
        have hr'_dvd : r / p ∣ r := ⟨p, by rw [mul_comm, hmul]⟩
        have hnp' : ¬ p ∣ r / p := fun h2 =>
          hp.not_isUnit (hsq p (by rcases h2 with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩))
        have hdr' : d ∣ r / p := hd_cop_p.dvd_of_dvd_mul_left (by rwa [hmul])
        exact ⟨⟨⟨hr'_pos, (Nat.le_of_dvd hr1 hr'_dvd).trans hrR⟩,
          hsq.squarefree_of_dvd hr'_dvd, (hp.coprime_iff_not_dvd.mpr hnp').symm,
          hcM.coprime_dvd_left hr'_dvd⟩, hdr', by omega⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [mem_filter, not_not] at hr₁ hr₂
        rw [← Nat.mul_div_cancel' hr₁.2, ← Nat.mul_div_cancel' hr₂.2, heq]
      · intro r' hr'
        simp only [mem_filter, sieveSupp, mem_Icc, not_not, Nat.coprime_mul_iff_right] at hr' ⊢
        rcases hr' with ⟨⟨⟨hr1, _⟩, hsq, hcp, hcM⟩, hdr', hprR⟩
        have hcpM : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hpM
        refine ⟨⟨⟨⟨Nat.mul_pos hp.pos hr1, hprR⟩,
            (Nat.squarefree_mul hcp.symm).mpr ⟨hp.squarefree, hsq⟩,
            hcpM.mul_left hcM⟩, dvd_mul_of_dvd_right hdr' p⟩, dvd_mul_right p r'⟩ |> fun h =>
          ⟨p * r', h, Nat.mul_div_cancel_left r' hp.pos⟩
      · intro r hr
        simp only [mem_filter, sieveSupp, not_not] at hr
        have hpr : p ∣ r := hr.2
        have hsq : Squarefree r := hr.1.1.2.1
        have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpr
        have hnp' : ¬ p ∣ r / p := fun h2 =>
          hp.not_isUnit (hsq p (by rcases h2 with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩))
        have hcop : Nat.Coprime p (r / p) := hp.coprime_iff_not_dvd.mpr hnp'
        conv_lhs => rw [← hmul]
        rw [selbergF_mul_of_coprime hcop]; ring
  -- Similarly rewrite `selbergLam K M R η (p * d)`
  have hpd : selbergLam K M R η (p * d) =
      mobSign d * ((d : ℝ) / omegaPow K d) * (- ((p : ℝ) / K) / selbergF K p) *
        ∑ r' ∈ (sieveSupp (p * M) R).filter (fun r' => d ∣ r' ∧ p * r' ≤ ⌊R⌋₊),
          η (p * r') / selbergF K r' := by
    by_cases hpdR : p * d ≤ ⌊R⌋₊
    · have hpd_mem : p * d ∈ sieveSupp M R := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hd_pos, hpdR⟩,
          (Nat.squarefree_mul hd_cop_p.symm).mpr ⟨hp.squarefree, hd_sq⟩,
          (hp.coprime_iff_not_dvd.mpr hpM).mul_left hd_cop_M⟩
      simp only [selbergLam, if_pos hpd_mem]
      rw [mobSign_mul_of_coprime hd_cop_p.symm, omegaPow_mul_of_coprime hd_cop_p.symm]
      have hmp : mobSign p = -1 := by simp [mobSign, hp.primeFactors]
      have hop : omegaPow K p = K := by simp [omegaPow, hp.primeFactors]
      rw [hmp, hop, Nat.cast_mul]
      have hsum_eq : ∑ r ∈ (sieveSupp M R).filter (fun r => p * d ∣ r), η r / selbergF K r =
          (1 / selbergF K p) *
            ∑ r' ∈ (sieveSupp (p * M) R).filter (fun r' => d ∣ r' ∧ p * r' ≤ ⌊R⌋₊),
              η (p * r') / selbergF K r' := by
        rw [mul_sum]
        refine sum_bij (fun r _ => r / p) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [mem_filter, sieveSupp, mem_Icc, Nat.coprime_mul_iff_right] at hr ⊢
          rcases hr with ⟨⟨⟨hr1, hrR⟩, hsq, hcM⟩, hpdr⟩
          have hpr : p ∣ r := (dvd_mul_right p d).trans hpdr
          have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpr
          have hr'_pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr1 hpr) hp.pos
          have hr'_dvd : r / p ∣ r := ⟨p, by rw [mul_comm, hmul]⟩
          have hnp' : ¬ p ∣ r / p := fun h2 =>
            hp.not_isUnit (hsq p (by rcases h2 with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩))
          have hdr' : d ∣ r / p := by
            rcases hpdr with ⟨k, hk⟩
            exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hmul, hk, mul_assoc])⟩
          exact ⟨⟨⟨hr'_pos, (Nat.le_of_dvd hr1 hr'_dvd).trans hrR⟩,
            hsq.squarefree_of_dvd hr'_dvd, (hp.coprime_iff_not_dvd.mpr hnp').symm,
            hcM.coprime_dvd_left hr'_dvd⟩, hdr', by omega⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          have hp₁ : p ∣ r₁ := (dvd_mul_right p d).trans (mem_filter.mp hr₁).2
          have hp₂ : p ∣ r₂ := (dvd_mul_right p d).trans (mem_filter.mp hr₂).2
          rw [← Nat.mul_div_cancel' hp₁, ← Nat.mul_div_cancel' hp₂, heq]
        · intro r' hr'
          simp only [mem_filter, sieveSupp, mem_Icc, Nat.coprime_mul_iff_right] at hr' ⊢
          rcases hr' with ⟨⟨⟨hr1, _⟩, hsq, hcp, hcM⟩, hdr', hprR⟩
          refine ⟨p * r', ⟨⟨⟨Nat.mul_pos hp.pos hr1, hprR⟩,
            (Nat.squarefree_mul hcp.symm).mpr ⟨hp.squarefree, hsq⟩,
            (hp.coprime_iff_not_dvd.mpr hpM).mul_left hcM⟩, mul_dvd_mul_left p hdr'⟩,
            Nat.mul_div_cancel_left r' hp.pos⟩
        · intro r hr
          have hpr : p ∣ r := (dvd_mul_right p d).trans (mem_filter.mp hr).2
          have hsq : Squarefree r := (mem_filter.mp (mem_filter.mp hr).1).2.1
          have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpr
          have hnp' : ¬ p ∣ r / p := fun h2 =>
            hp.not_isUnit (hsq p (by rcases h2 with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩))
          conv_lhs => rw [← hmul]
          rw [selbergF_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hnp')]; ring
      rw [hsum_eq]; ring
    · have hpd_nmem : p * d ∉ sieveSupp M R := fun h =>
        hpdR (mem_Icc.mp (mem_filter.mp h).1).2
      have hemp : (sieveSupp (p * M) R).filter (fun r' => d ∣ r' ∧ p * r' ≤ ⌊R⌋₊) = ∅ := by
        rw [filter_eq_empty_iff]; intro r' hr' ⟨hdr', hle⟩
        have hr'_pos : 0 < r' := (mem_Icc.mp (mem_filter.mp hr').1).1
        exact hpdR ((Nat.mul_le_mul_left p (Nat.le_of_dvd hr'_pos hdr')).trans hle)
      simp [selbergLam, if_neg hpd_nmem, hemp]
  -- Combine both pieces using `(1 - p/K) / (p/K - 1) = -1`
  have hcoeff : 1 / selbergF K p + (- ((p : ℝ) / K) / selbergF K p) = -1 := by
    have : 1 - (p : ℝ) / K = - selbergF K p := by rw [hfp]; ring
    rw [← add_div, ← sub_eq_add_neg, this, neg_div, div_self hfp_ne]
  have hext : ∑ r' ∈ (sieveSupp (p * M) R).filter (fun r' => d ∣ r' ∧ p * r' ≤ ⌊R⌋₊),
        η (p * r') / selbergF K r' =
      ∑ r' ∈ (sieveSupp (p * M) R).filter (fun r' => d ∣ r'),
        η (p * r') / selbergF K r' := by
    symm
    rw [← sum_filter_add_sum_filter_not _ (fun r' : ℕ => p * r' ≤ ⌊R⌋₊)]
    have hzero : ∑ r' ∈ ((sieveSupp (p * M) R).filter (fun r' => d ∣ r')).filter
        (fun r' : ℕ => ¬ p * r' ≤ ⌊R⌋₊), η (p * r') / selbergF K r' = 0 := by
      apply sum_eq_zero; intro r' hr'
      have hgt : ⌊R⌋₊ < p * r' := Nat.lt_of_not_ge (mem_filter.mp hr').2
      have hRnn : 0 ≤ R := by
        by_contra hlt; push Not at hlt
        have h0 : ⌊R⌋₊ = 0 := Nat.floor_of_nonpos hlt.le
        have := (mem_Icc.mp hd_info.1).2; omega
      have hRlt : R < ((p * r' : ℕ) : ℝ) := Nat.lt_of_floor_lt hgt
      rw [hη_out (p * r') hRlt, zero_div]
    rw [hzero, add_zero, filter_filter]
  rw [hpd]
  simp only [selbergLam, if_pos hd_M, if_pos hd]
  rw [hsplit, hext]
  set A := mobSign d * ((d : ℝ) / omegaPow K d)
  set S₁ := ∑ r ∈ (sieveSupp (p * M) R).filter (fun r => d ∣ r), η r / selbergF K r
  set S₂ := ∑ r' ∈ (sieveSupp (p * M) R).filter (fun r' => d ∣ r'), η (p * r') / selbergF K r'
  have hsub : ∑ r ∈ (sieveSupp (p * M) R).filter (fun r => d ∣ r),
      (η r - η (p * r)) / selbergF K r = S₁ - S₂ := by
    simp only [sub_div, sum_sub_distrib, S₁, S₂]
  rw [hsub]
  calc A * (S₁ + 1 / selbergF K p * S₂) + A * (-(↑p / ↑K) / selbergF K p) * S₂
      = A * (S₁ + (1 / selbergF K p + (-(↑p / ↑K) / selbergF K p)) * S₂) := by ring
    _ = A * (S₁ - S₂) := by rw [hcoeff]; ring

/-- Trivial pointwise bound `|selbergLam K M R η d| * omegaPow K d ≤ R` when `|η| ≤ 1`. -/
lemma abs_selbergLam_mul_omegaPow_le {K M d : ℕ} (hK : 1 ≤ K)
    (hprime : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M)
    {R : ℝ} (_hR : 1 ≤ R) {η : ℕ → ℝ} (hη : ∀ r, |η r| ≤ 1) :
    |selbergLam K M R η d| * omegaPow K d ≤ R := by
  have hop : 0 < omegaPow K d := by simp only [omegaPow]; positivity
  by_cases hd : d ∈ sieveSupp M R
  · simp only [selbergLam, if_pos hd]
    have hd_pos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    rw [abs_mul, abs_mul, show |mobSign d| = 1 by simp [mobSign], one_mul,
      abs_of_pos (div_pos hdp hop), mul_right_comm, div_mul_cancel₀ _ hop.ne']
    have hsum_le : |∑ r ∈ (sieveSupp M R).filter (fun r => d ∣ r), η r / selbergF K r| ≤
        ((⌊R⌋₊ / d : ℕ) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r ∈ (sieveSupp M R).filter (fun r => d ∣ r), |η r / selbergF K r|
          ≤ ∑ _r ∈ (sieveSupp M R).filter (fun r => d ∣ r), (1 : ℝ) := by
            apply sum_le_sum; intro r hr
            have hrs := mem_filter.mp (mem_filter.mp hr).1
            have hf1 := selbergF_pos hK hprime hrs.2.2
            have hfp : 0 < selbergF K r := lt_of_lt_of_le zero_lt_one hf1
            rw [abs_div, abs_of_pos hfp]
            exact div_le_one_of_le₀ ((hη r).trans hf1) hfp.le
        _ = (((sieveSupp M R).filter (fun r => d ∣ r)).card : ℝ) := by simp
        _ ≤ ((Icc 1 (⌊R⌋₊ / d)).card : ℝ) := by
            exact_mod_cast (show ((sieveSupp M R).filter (fun r => d ∣ r)).card ≤
                (Icc 1 (⌊R⌋₊ / d)).card by
              refine card_le_card_of_injOn (fun r => r / d) ?_ ?_
              · intro r hr
                rcases mem_filter.mp hr with ⟨hrs, hdr⟩
                rcases mem_Icc.mp (mem_filter.mp hrs).1 with ⟨hr1, hrR⟩
                exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 hdr) hd_pos,
                  Nat.div_le_div_right hrR⟩
              · intro r₁ hr₁ r₂ hr₂ heq
                dsimp at heq
                rw [← Nat.mul_div_cancel' (mem_filter.mp hr₁).2,
                  ← Nat.mul_div_cancel' (mem_filter.mp hr₂).2, heq])
        _ = ((⌊R⌋₊ / d : ℕ) : ℝ) := by simp
    calc (d : ℝ) * |∑ r ∈ (sieveSupp M R).filter (fun r => d ∣ r), η r / selbergF K r|
        ≤ (d : ℝ) * ((⌊R⌋₊ / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum_le hdp.le
      _ = ((d * (⌊R⌋₊ / d) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast Nat.mul_div_le ⌊R⌋₊ d
      _ ≤ R := Nat.floor_le (by linarith)
  · simp [selbergLam, if_neg hd]; linarith

/-- Counting `n ∈ Icc 1 X` whose residue mod `m` lies in a set `S ⊆ range m` of size `ν`. -/
lemma card_Icc_mod_in_approx {X m : ℕ} (hm : 0 < m) (S : Finset ℕ) (hS : S ⊆ range m) :
    |(((Icc 1 X).filter (fun n => n % m ∈ S)).card : ℝ) - (X : ℝ) * (S.card : ℝ) / m| ≤
      (S.card : ℝ) := by
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsingle : ∀ r ∈ S,
      |(((Icc 1 X).filter (fun n => n % m = r)).card : ℝ) - (X : ℝ) / m| ≤ 1 := by
    intro r hr
    have hrm : r < m := mem_range.mp (hS hr)
    set Q := X / m
    have hX_ge : m * Q ≤ X := Nat.mul_div_le X m
    have hX_lt : X < m * (Q + 1) := by
      have h1 := Nat.div_add_mod X m
      have h2 := Nat.mod_lt X hm
      have h3 : X / m = Q := rfl
      rw [h3] at h1; linarith
    -- Count is either `Q` or `Q + 1`
    have hlb : Q ≤ ((Icc 1 X).filter (fun n => n % m = r)).card := by
      let f : ℕ → ℕ := fun q => if r = 0 then m * (q + 1) else m * q + r
      refine (show (range Q).card ≤ _ from card_le_card_of_injOn f ?_ ?_) |> fun h =>
        by simpa using h
      · intro q hq
        have hql : q < Q := mem_range.mp hq
        rw [mem_coe, mem_filter, mem_Icc]; dsimp only [f]
        split_ifs with hr0
        · subst hr0
          have hle : m * (q + 1) ≤ m * Q := Nat.mul_le_mul_left m hql
          exact ⟨⟨Nat.mul_pos hm (by omega), hle.trans hX_ge⟩, Nat.mul_mod_right m _⟩
        · have hle : m * (q + 1) ≤ m * Q := Nat.mul_le_mul_left m hql
          have hle2 : m * q + r ≤ m * (q + 1) := by rw [mul_add, mul_one]; omega
          exact ⟨⟨by omega, hle2.trans (hle.trans hX_ge)⟩,
            by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrm]⟩
      · intro q₁ _ q₂ _ heq
        simp only [f] at heq
        split_ifs at heq with hr0
        · exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hm heq)
        · exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    have hub : ((Icc 1 X).filter (fun n => n % m = r)).card ≤ Q + 1 := by
      calc ((Icc 1 X).filter (fun n => n % m = r)).card
          ≤ (range (Q + 1)).card := card_le_card_of_injOn (fun n => (n - 1) / m) ?_ ?_
        _ = Q + 1 := card_range _
      · intro n hn
        rcases mem_Icc.mp (mem_filter.mp hn).1 with ⟨hn1, hnX⟩
        refine mem_range.mpr ?_
        rw [Nat.div_lt_iff_lt_mul hm, mul_comm]
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp at heq
        rcases mem_filter.mp hn₁ with ⟨hI₁, hm₁⟩
        rcases mem_filter.mp hn₂ with ⟨hI₂, hm₂⟩
        have h1 : 1 ≤ n₁ := (mem_Icc.mp hI₁).1
        have h2 : 1 ≤ n₂ := (mem_Icc.mp hI₂).1
        have hmod_eq : (n₁ - 1) % m = (n₂ - 1) % m := by
          by_cases hr0 : r = 0
          · subst hr0
            rcases Nat.dvd_of_mod_eq_zero hm₁ with ⟨k₁, rfl⟩
            rcases Nat.dvd_of_mod_eq_zero hm₂ with ⟨k₂, rfl⟩
            have hk₁ : 1 ≤ k₁ := by by_contra h; simp [show k₁ = 0 by omega] at h1
            have hk₂ : 1 ≤ k₂ := by by_contra h; simp [show k₂ = 0 by omega] at h2
            have e1 : m * k₁ - 1 = m * (k₁ - 1) + (m - 1) := by
              cases k₁ with | zero => omega | succ k => rw [mul_add, mul_one]; simp; omega
            have e2 : m * k₂ - 1 = m * (k₂ - 1) + (m - 1) := by
              cases k₂ with | zero => omega | succ k => rw [mul_add, mul_one]; simp; omega
            rw [e1, e2, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left]
          · have e1 : n₁ - 1 = m * (n₁ / m) + (r - 1) := by
              have := Nat.div_add_mod n₁ m; rw [hm₁] at this; omega
            have e2 : n₂ - 1 = m * (n₂ / m) + (r - 1) := by
              have := Nat.div_add_mod n₂ m; rw [hm₂] at this; omega
            rw [e1, e2, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left]
        have hd1 := (Nat.div_add_mod (n₁ - 1) m).symm
        have hd2 := (Nat.div_add_mod (n₂ - 1) m).symm
        rw [heq, hmod_eq] at hd1; omega
    have hQr1 : (Q : ℝ) ≤ (X : ℝ) / m :=
      (le_div_iff₀ hmp).mpr (by rw [mul_comm]; exact_mod_cast hX_ge)
    have hQr2 : (X : ℝ) / m ≤ (Q : ℝ) + 1 :=
      (div_le_iff₀ hmp).mpr (by rw [mul_comm]; exact_mod_cast hX_lt.le)
    have hc1 : (Q : ℝ) ≤ (((Icc 1 X).filter (fun n => n % m = r)).card : ℝ) := by exact_mod_cast hlb
    have hc2 : (((Icc 1 X).filter (fun n => n % m = r)).card : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast hub
    rw [abs_le]; constructor <;> linarith
  have hpart : (((Icc 1 X).filter (fun n => n % m ∈ S)).card : ℝ) =
      ∑ r ∈ S, (((Icc 1 X).filter (fun n => n % m = r)).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    have : (Icc 1 X).filter (fun n => n % m ∈ S) =
        S.biUnion (fun r => (Icc 1 X).filter (fun n => n % m = r)) := by
      ext n; simp only [mem_filter, mem_biUnion]; aesop
    rw [this, card_biUnion]
    intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro n h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hmain : (X : ℝ) * (S.card : ℝ) / m = ∑ _r ∈ S, (X : ℝ) / m := by
    simp; ring
  rw [hpart, hmain, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ S, |(((Icc 1 X).filter (fun n => n % m = r)).card : ℝ) - (X : ℝ) / m|
      ≤ ∑ _r ∈ S, (1 : ℝ) := sum_le_sum hsingle
    _ = (S.card : ℝ) := by simp

/-- CRT multiplicativity for residue counts: if `m` is squarefree and for every prime `p ∣ m`,
`#{t < p | p ∣ g(t)} = K`, then `#{t < m | m ∣ g(t)} = K^(ω(m))` (for polynomial-like `g`). -/
lemma card_mod_dvd_prod_linear {K : ℕ} (A B : Fin K → ℕ)
    (hmod : ∀ (p : ℕ) (t₁ t₂ : ℕ), t₁ ≡ t₂ [MOD p] →
      (p ∣ ∏ k : Fin K, (A k * t₁ + B k) ↔ p ∣ ∏ k : Fin K, (A k * t₂ + B k)))
    {m : ℕ} (hm : Squarefree m)
    (hprime : ∀ p ∈ m.primeFactors,
      ((range p).filter (fun t => p ∣ ∏ k : Fin K, (A k * t + B k))).card = K) :
    ((range m).filter (fun t => m ∣ ∏ k : Fin K, (A k * t + B k))).card =
      K ^ m.primeFactors.card := by
  induction m using Nat.strong_induction_on with
  | h m ih_all =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hm0 : m ≠ 0 := hm.ne_zero
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      let s := m / p
      have hms : m = p * s := (Nat.mul_div_cancel' hpm).symm
      rw [hms] at hm hprime ⊢
      have hsq_s : Squarefree s := hm.squarefree_of_dvd ⟨p, mul_comm p s⟩
      have hps : ¬ p ∣ s := fun h =>
        hp.not_isUnit (hm p (by rcases h with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩))
      have ih : (∀ q ∈ s.primeFactors,
          ((range q).filter (fun t => q ∣ ∏ k : Fin K, (A k * t + B k))).card = K) →
          ((range s).filter (fun t => s ∣ ∏ k : Fin K, (A k * t + B k))).card =
            K ^ s.primeFactors.card :=
        ih_all s (by rw [hms]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hsq_s.ne_zero) hp.one_lt) hsq_s
      have hcop : Nat.Coprime p s := hp.coprime_iff_not_dvd.mpr hps
      have hs_pos : 0 < s := Nat.pos_of_ne_zero hsq_s.ne_zero
      have hpf : (p * s).primeFactors = insert p s.primeFactors := by
        rw [hcop.primeFactors_mul, hp.primeFactors, singleton_union]
      have hnp_pf : p ∉ s.primeFactors := fun h => hps (Nat.mem_primeFactors.mp h).2.1
      let Sp := (range p).filter (fun t => p ∣ ∏ k : Fin K, (A k * t + B k))
      let Ss := (range s).filter (fun t => s ∣ ∏ k : Fin K, (A k * t + B k))
      have hSp : Sp.card = K := hprime p (by rw [hpf]; simp)
      have hSs : Ss.card = K ^ s.primeFactors.card :=
        ih (fun q hq => hprime q (by rw [hpf]; exact mem_insert_of_mem hq))
      have hrhs : K ^ (p * s).primeFactors.card = (Sp ×ˢ Ss).card := by
        rw [card_product, hSp, hSs, hpf, card_insert_of_notMem hnp_pf, pow_succ']
      rw [hrhs]
      have hdvd_iff : ∀ t : ℕ, p * s ∣ ∏ k : Fin K, (A k * t + B k) ↔
          t % p ∈ Sp ∧ t % s ∈ Ss := by
        intro t
        rw [show (p * s ∣ ∏ k : Fin K, (A k * t + B k)) ↔ (p ∣ ∏ k : Fin K, (A k * t + B k)) ∧ (s ∣ ∏ k : Fin K, (A k * t + B k)) from ⟨fun h => ⟨(dvd_mul_right p s).trans h, (dvd_mul_left s p).trans h⟩, fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩]
        simp only [Sp, Ss, mem_filter, mem_range, Nat.mod_lt _ hp.pos, Nat.mod_lt _ hs_pos,
          true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(hmod p t (t % p) (Nat.mod_modEq t p).symm).mp h1, ?_⟩
          have hprod_d : ∏ q ∈ s.primeFactors, q ∣ ∏ k, (A k * (t % s) + B k) := by
            refine prod_dvd_of_nat_coprime s.primeFactors (fun q => q) ?_ ?_
            · intro q₁ hq₁ q₂ hq₂ hne
              exact ((Nat.mem_primeFactors.mp hq₁).1.coprime_iff_not_dvd.mpr fun hd =>
                hne (((Nat.mem_primeFactors.mp hq₂).1.dvd_iff_eq
                  (Nat.mem_primeFactors.mp hq₁).1.ne_one).mp hd).symm)
            · intro q hq
              have hqs : q ∣ s := (Nat.mem_primeFactors.mp hq).2.1
              have hqt : t ≡ t % s [MOD q] := (Nat.mod_modEq t s).symm.of_dvd hqs
              exact (hmod q t (t % s) hqt).mp (hqs.trans h2)
          rwa [Nat.prod_primeFactors_of_squarefree hsq_s] at hprod_d
        · rintro ⟨h1, h2⟩
          refine ⟨(hmod p t (t % p) (Nat.mod_modEq t p).symm).mpr h1, ?_⟩
          rw [← Nat.prod_primeFactors_of_squarefree hsq_s]
          apply prod_dvd_of_nat_coprime
          · intro q₁ hq₁ q₂ hq₂ hne
            exact ((Nat.mem_primeFactors.mp hq₁).1.coprime_iff_not_dvd.mpr fun hd =>
              hne (((Nat.mem_primeFactors.mp hq₂).1.dvd_iff_eq
                (Nat.mem_primeFactors.mp hq₁).1.ne_one).mp hd).symm)
          · intro q hq
            have hqs : q ∣ s := (Nat.mem_primeFactors.mp hq).2.1
            exact (hmod q t (t % s) ((Nat.mod_modEq t s).symm.of_dvd hqs)).mpr (hqs.trans h2)
      refine card_bij (fun t _ => (t % p, t % s)) ?_ ?_ ?_
      · intro t ht
        exact mem_product.mpr ((hdvd_iff t).mp (mem_filter.mp ht).2)
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ ≡ t₂ [MOD p * s] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
        have hl₁ : t₁ < p * s := mem_range.mp (mem_filter.mp ht₁).1
        have hl₂ : t₂ < p * s := mem_range.mp (mem_filter.mp ht₂).1
        have he : t₁ % (p * s) = t₂ % (p * s) := h1; rwa [Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at he
      · rintro ⟨r₁, r₂⟩ hr
        rcases mem_product.mp hr with ⟨hr₁, hr₂⟩
        let sol := Nat.chineseRemainder hcop r₁ r₂
        have ht_lt : sol.val % (p * s) < p * s := Nat.mod_lt _ (Nat.mul_pos hp.pos hs_pos)
        set t := sol.val % (p * s)
        have htp : t % p = r₁ := by
          have h1 : t ≡ r₁ [MOD p] :=
            ((Nat.mod_modEq sol.val (p * s)).of_dvd (dvd_mul_right p s)).trans sol.property.1
          have he : t % p = r₁ % p := h1; rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₁).1)] at he
        have hts : t % s = r₂ := by
          have h1 : t ≡ r₂ [MOD s] :=
            ((Nat.mod_modEq sol.val (p * s)).of_dvd (dvd_mul_left s p)).trans sol.property.2
          have he : t % s = r₂ % s := h1; rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₂).1)] at he
        refine ⟨t, mem_filter.mpr ⟨mem_range.mpr ht_lt,
          (hdvd_iff t).mpr ⟨htp ▸ hr₁, hts ▸ hr₂⟩⟩, Prod.ext htp hts⟩

lemma card_prime_roots_linear {K p : ℕ} (hp : p.Prime) (A B : Fin K → ℕ)
    (hA : ∀ k, ¬ p ∣ A k)
    (hdet : ∀ i j : Fin K, i ≠ j → ¬ (p : ℤ) ∣ ((A i : ℤ) * B j - (A j : ℤ) * B i)) :
    ((range p).filter (fun t => p ∣ ∏ k : Fin K, (A k * t + B k))).card = K := by
  have : Fact p.Prime := ⟨hp⟩
  let root : Fin K → ℕ := fun k => (- (A k : ZMod p)⁻¹ * (B k : ZMod p)).val
  have hAz : ∀ k : Fin K, (A k : ZMod p) ≠ 0 :=
    fun k h => hA k ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hiff : ∀ (k : Fin K) (t : ℕ), t < p → (p ∣ A k * t + B k ↔ t = root k) := by
    intro k t htp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
    constructor
    · intro h0
      have h1 : (t : ZMod p) = - (A k : ZMod p)⁻¹ * (B k : ZMod p) := by
        have : (A k : ZMod p) * (t : ZMod p) = - (B k : ZMod p) := eq_neg_of_add_eq_zero_left h0
        calc (t : ZMod p) = (A k : ZMod p)⁻¹ * ((A k : ZMod p) * t) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hAz k), one_mul]
          _ = - (A k : ZMod p)⁻¹ * (B k : ZMod p) := by rw [this]; ring
      have := congr_arg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt htp] at this
    · rintro rfl
      simp only [root, ZMod.natCast_zmod_val]
      rw [show (A k : ZMod p) * (-(A k : ZMod p)⁻¹ * (B k : ZMod p)) =
        - ((A k : ZMod p) * (A k : ZMod p)⁻¹) * (B k : ZMod p) by ring,
        mul_inv_cancel₀ (hAz k)]
      ring
  have hinj : Function.Injective root := by
    intro i j hij
    by_contra hne
    have hz : - (A i : ZMod p)⁻¹ * (B i : ZMod p) = - (A j : ZMod p)⁻¹ * (B j : ZMod p) := by
      rw [← ZMod.natCast_zmod_val (-(A i : ZMod p)⁻¹ * (B i : ZMod p)),
        ← ZMod.natCast_zmod_val (-(A j : ZMod p)⁻¹ * (B j : ZMod p))]
      exact congr_arg Nat.cast hij
    have hcross : (A i : ZMod p) * (B j : ZMod p) - (A j : ZMod p) * (B i : ZMod p) = 0 := by
      have h1 : (A i : ZMod p) * (A j : ZMod p) * (-(A i : ZMod p)⁻¹ * (B i : ZMod p)) =
          (A i : ZMod p) * (A j : ZMod p) * (-(A j : ZMod p)⁻¹ * (B j : ZMod p)) :=
        congr_arg (fun z => (A i : ZMod p) * (A j : ZMod p) * z) hz
      have hi : (A i : ZMod p) * (A i : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (hAz i)
      have hj : (A j : ZMod p) * (A j : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (hAz j)
      have e1 : (A i : ZMod p) * (A j : ZMod p) * (-(A i : ZMod p)⁻¹ * (B i : ZMod p)) =
          - ((A i : ZMod p) * (A i : ZMod p)⁻¹) * ((A j : ZMod p) * (B i : ZMod p)) := by ring
      have e2 : (A i : ZMod p) * (A j : ZMod p) * (-(A j : ZMod p)⁻¹ * (B j : ZMod p)) =
          - ((A j : ZMod p) * (A j : ZMod p)⁻¹) * ((A i : ZMod p) * (B j : ZMod p)) := by ring
      rw [e1, e2, hi, hj] at h1
      linear_combination h1
    apply hdet i j hne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hcross
  have heq : (range p).filter (fun t => p ∣ ∏ k : Fin K, (A k * t + B k)) = univ.image root := by
    ext t
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨htp, hdvd⟩
      rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
      rcases hdvd with ⟨k, _, hdk⟩
      exact ⟨k, ((hiff k t htp).mp hdk).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨ZMod.val_lt _, dvd_trans ((hiff k (root k) (ZMod.val_lt _)).mpr rfl)
        (dvd_prod_of_mem _ (mem_univ k))⟩
  rw [heq, card_image_of_injective _ hinj, card_fin]


/-! ### Part 4: Selberg H/J Bounds and Weighted Equal-ω Pigeonhole Theorem -/

lemma sum_inv_sq_gt_le {Z : ℕ} (_hZ : 1 ≤ Z) (N : ℕ) :
    ∑ n ∈ Icc (Z + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (Z : ℝ) := by
  by_cases hle : N ≤ Z
  · have : Icc (Z + 1) N = ∅ := Icc_eq_empty (by omega)
    rw [this, sum_empty]; positivity
  · push Not at hle
    have hstep : ∀ n ∈ Icc (Z + 1) N,
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := (mem_Icc.mp hn).1; omega)
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hnp : (0 : ℝ) < n := by linarith
      rw [div_sub_div _ _ hn1.ne' hnp.ne', show (1 : ℝ) * n - ((n : ℝ) - 1) * 1 = 1 by ring]
      exact one_div_le_one_div_of_le (mul_pos hn1 hnp) (by nlinarith)
    have htel : ∀ m : ℕ, Z ≤ m →
        ∑ n ∈ Icc (Z + 1) m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 / (Z : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        simp
      | succ k hk ih =>
        rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
    refine (sum_le_sum hstep).trans ?_
    rw [htel N hle.le]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma sum_inv_rpow_three_halves_le {Z : ℕ} (hZ : 4 ≤ Z) (N : ℕ) :
    ∑ n ∈ Icc (Z + 1) N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) ≤ 1 := by
  by_cases hle : N ≤ Z
  · have : Icc (Z + 1) N = ∅ := Icc_eq_empty (by omega)
    rw [this, sum_empty]; norm_num
  · push Not at hle
    have hstep : ∀ n ∈ Icc (Z + 1) N,
        (1 : ℝ) / ((n : ℝ) * Real.sqrt n) ≤
          2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt n := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := (mem_Icc.mp hn).1; omega)
      have ha : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hb : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
      have hdiff : 1 ≤ (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) * (2 * Real.sqrt n) := by
        have h1 : (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) *
            (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) = 1 := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
        have h2 : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
        have h3 : 0 ≤ Real.sqrt n - Real.sqrt ((n : ℝ) - 1) := sub_nonneg.mpr h2
        nlinarith
      rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
      have hle_ab : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have htel : ∀ m : ℕ, Z ≤ m →
        ∑ n ∈ Icc (Z + 1) m, (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt n) =
          2 / Real.sqrt Z - 2 / Real.sqrt m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
    refine (sum_le_sum hstep).trans ?_
    rw [htel N hle.le]
    have hZ_sqrt : (2 : ℝ) ≤ Real.sqrt Z := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hZ)
    have h1 : 2 / Real.sqrt Z ≤ 1 := div_le_one_of_le₀ hZ_sqrt (by positivity)
    have h2 : 0 ≤ 2 / Real.sqrt N := by positivity
    linarith

/-- Explicit tuple form of `coprimeDivSum M k x`. -/
noncomputable def tupleSet (M k : ℕ) (x : ℝ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M)).filter
    fun f => ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ x

lemma coprimeDivSum_eq_tupleSum (M : ℕ) : ∀ (k : ℕ) (x : ℝ),
    coprimeDivSum M k x = ∑ f ∈ tupleSet M k x, (1 : ℝ) / ((∏ i : Fin k, f i : ℕ) : ℝ)
  | 0, x => by
    simp only [coprimeDivSum, tupleSet]
    by_cases hx : 1 ≤ x
    · rw [if_pos hx]
      have huniv : (Fintype.piFinset fun _ : Fin 0 =>
          (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M)).filter
          (fun f : Fin 0 → ℕ => ((∏ i : Fin 0, f i : ℕ) : ℝ) ≤ x) = univ := by
        ext f; simp [hx]
      rw [huniv]; simp
    · rw [if_neg hx]
      have hemp : (Fintype.piFinset fun _ : Fin 0 =>
          (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M)).filter
          (fun f : Fin 0 → ℕ => ((∏ i : Fin 0, f i : ℕ) : ℝ) ≤ x) = ∅ := by
        ext f; simp [hx]
      rw [hemp, sum_empty]
  | k + 1, x => by
    simp only [coprimeDivSum]
    have h1 : ∀ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m M),
        ((1 : ℝ) / m) * coprimeDivSum M k (x / m) =
          ∑ g ∈ tupleSet M k (x / m),
            (1 : ℝ) / ((m * ∏ i : Fin k, g i : ℕ) : ℝ) := by
      intro m _
      rw [coprimeDivSum_eq_tupleSum M k (x / m), mul_sum]
      apply sum_congr rfl; intro g _; push_cast; ring
    rw [sum_congr rfl h1, sum_sigma']
    refine sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨m, g⟩ hp
      simp only [mem_sigma, tupleSet, mem_filter, Fintype.mem_piFinset, mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨hm1, hmX⟩, hmc⟩, hg_mem, hg_prod⟩
      have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hx_nn : 0 ≤ x := by
        by_contra h; push Not at h; have := Nat.floor_of_nonpos h.le; omega
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa using And.intro (And.intro hm1 hmX) hmc
        · rcases hg_mem j with ⟨⟨hj1, hjxm⟩, hjc⟩
          simpa using And.intro (And.intro hj1
            (hjxm.trans (Nat.floor_mono (div_le_self hx_nn (by exact_mod_cast hm1))))) hjc
      · rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_mul]
        rw [mul_comm]; exact (le_div_iff₀ hmp).mp hg_prod
    · rintro ⟨m₁, g₁⟩ _ ⟨m₂, g₂⟩ _ heq
      have hm : m₁ = m₂ := by simpa using congr_fun heq 0
      subst hm
      have hg : g₁ = g₂ := funext fun j => by simpa using congr_fun heq j.succ
      subst hg; rfl
    · intro f hf
      simp only [tupleSet, mem_filter, Fintype.mem_piFinset, mem_Icc, mem_sigma] at hf ⊢
      rcases hf with ⟨hf_mem, hf_prod⟩
      have h0 := hf_mem 0
      have hm0p : (0 : ℝ) < f 0 := Nat.cast_pos.mpr h0.1.1
      have htail_prod : ((∏ j : Fin k, f j.succ : ℕ) : ℝ) ≤ x / f 0 := by
        rw [le_div_iff₀ hm0p, mul_comm]
        simpa [Fin.prod_univ_succ] using hf_prod
      have htail_pos : ∀ j : Fin k, 1 ≤ f j.succ := fun j => (hf_mem j.succ).1.1
      refine ⟨⟨f 0, Fin.tail f⟩, ⟨h0, fun j => ⟨⟨htail_pos j, ?_⟩, (hf_mem j.succ).2⟩,
        htail_prod⟩, Fin.cons_self_tail f⟩
      have hdvd : f j.succ ∣ ∏ i : Fin k, f i.succ := dvd_prod_of_mem _ (mem_univ j)
      have hle : (f j.succ : ℝ) ≤ ((∏ i : Fin k, f i.succ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (prod_pos fun i _ => htail_pos i) hdvd
      exact Nat.le_floor (hle.trans htail_prod)
    · rintro ⟨m, g⟩ _; simp [Fin.prod_univ_succ]

lemma card_tuples_prod_eq_of_squarefree (k : ℕ) {r : ℕ} (hr : Squarefree r) :
    ((Fintype.piFinset fun _ : Fin k => r.divisors).filter
      (fun f => (∏ i : Fin k, f i) = r)).card = k ^ r.primeFactors.card := by
  -- Bijection with functions `r.primeFactors → Fin k` sending `p` to unique `i` with `p ∣ f i`!
  let funSet := Fintype.piFinset fun _ : r.primeFactors => (univ : Finset (Fin k))
  have hcard : funSet.card = k ^ r.primeFactors.card := by simp [funSet]
  rw [← hcard]; symm
  refine card_bij (fun (φ : r.primeFactors → Fin k) _ (i : Fin k) =>
      ∏ p ∈ r.primeFactors.attach.filter (fun p => φ p = i), p.1) ?_ ?_ ?_
  · intro φ _
    have hprod : (∏ i : Fin k, ∏ p ∈ r.primeFactors.attach.filter (fun p => φ p = i), p.1) = r := by
      rw [← prod_biUnion]
      · have hbi : univ.biUnion (fun i : Fin k => r.primeFactors.attach.filter (fun p => φ p = i)) =
            r.primeFactors.attach := by
          ext p; simp
        rw [hbi, prod_attach r.primeFactors (fun x => x), Nat.prod_primeFactors_of_squarefree hr]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Nat.mem_divisors.mpr ⟨(dvd_prod_of_mem _ (mem_univ i)).trans (dvd_of_eq hprod), hr.ne_zero⟩, hprod⟩
  · intro φ₁ _ φ₂ _ heq
    funext p
    have hpp : p.1.Prime := (Nat.mem_primeFactors.mp p.2).1
    have hd : p.1 ∣ ∏ q ∈ r.primeFactors.attach.filter (fun q => φ₂ q = φ₁ p), q.1 := by
      rw [← congr_fun heq (φ₁ p)]
      exact dvd_prod_of_mem (fun q : r.primeFactors => q.1) (mem_filter.mpr ⟨mem_attach _ p, rfl⟩)
    rw [Prime.dvd_finsetProd_iff hpp.prime] at hd
    rcases hd with ⟨q, hq, hpdq⟩
    have hqp : q.1.Prime := (Nat.mem_primeFactors.mp q.2).1
    have hpq : p = q := Subtype.ext ((hqp.dvd_iff_eq hpp.ne_one).mp hpdq).symm
    rw [(mem_filter.mp hq).2.symm, hpq]
  · intro f hf
    have hprod : (∏ i : Fin k, f i) = r := (mem_filter.mp hf).2
    have hex_i : ∀ p : r.primeFactors, ∃ i : Fin k, p.1 ∣ f i := fun p => by
      have hpp := (Nat.mem_primeFactors.mp p.2).1
      have hd : p.1 ∣ ∏ i : Fin k, f i := hprod ▸ (Nat.mem_primeFactors.mp p.2).2.1
      obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hpp.prime (g := f)).mp hd
      exact ⟨i, hi⟩
    have huniq : ∀ (p : r.primeFactors) (i j : Fin k), p.1 ∣ f i → p.1 ∣ f j → i = j := by
      intro p i j hi hj
      by_contra hne
      have hpp := (Nat.mem_primeFactors.mp p.2).1
      have h2 : p.1 * p.1 ∣ ∏ l : Fin k, f l := by
        rw [← mul_prod_erase univ f (mem_univ i),
          ← mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩), ← mul_assoc]
        rw [mul_assoc]; exact mul_dvd_mul hi (dvd_mul_of_dvd_left hj _)
      exact hpp.not_isUnit (hr p.1 (hprod ▸ h2))
    let φ : r.primeFactors → Fin k := fun p => Classical.choose (hex_i p)
    refine ⟨φ, Fintype.mem_piFinset.mpr fun _ => mem_univ _, funext fun i => ?_⟩
    have hfi_sq : Squarefree (f i) := hr.squarefree_of_dvd (hprod ▸ dvd_prod_of_mem f (mem_univ i))
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hfi_sq]
    refine prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have heq : φ p = i := (mem_filter.mp hp).2
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp p.2).1,
        heq ▸ Classical.choose_spec (hex_i p), hfi_sq.ne_zero⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqfi, _⟩
      have hqr : q ∈ r.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hqp, hqfi.trans (hprod ▸ dvd_prod_of_mem f (mem_univ i)), hr.ne_zero⟩
      let p : r.primeFactors := ⟨q, hqr⟩
      have hφ : φ p = i := huniq p (φ p) i (Classical.choose_spec (hex_i p)) hqfi
      exact ⟨p, mem_filter.mpr ⟨mem_attach _ p, hφ⟩, rfl⟩
    · intro _ _; rfl

lemma sum_sieveSupp_omegaPow_eq (M k : ℕ) (x : ℝ) :
    ∑ r ∈ sieveSupp M x, omegaPow k r / (r : ℝ) =
      ∑ f ∈ (tupleSet M k x).filter (fun f => Squarefree (∏ i : Fin k, f i)),
        (1 : ℝ) / ((∏ i : Fin k, f i : ℕ) : ℝ) := by
  symm
  rw [← sum_fiberwise_of_maps_to (g := fun f : Fin k → ℕ => ∏ i : Fin k, f i)
    (t := sieveSupp M x)]
  · apply sum_congr rfl; intro r hr
    rcases mem_filter.mp hr with ⟨hrI, hr_sq, hr_cop⟩
    have hr1 : 1 ≤ r := (mem_Icc.mp hrI).1
    have hrX : r ≤ ⌊x⌋₊ := (mem_Icc.mp hrI).2
    have hx_nn : 0 ≤ x := by
      by_contra h; push Not at h; have := Nat.floor_of_nonpos h.le; omega
    have hrx : (r : ℝ) ≤ x := (Nat.le_floor_iff hx_nn).mp hrX
    have hset : ((tupleSet M k x).filter (fun f => Squarefree (∏ i, f i))).filter
        (fun f => (∏ i, f i) = r) =
        (Fintype.piFinset fun _ : Fin k => r.divisors).filter (fun f => (∏ i, f i) = r) := by
      ext f
      simp only [mem_filter, tupleSet, Fintype.mem_piFinset, mem_Icc, Nat.mem_divisors,
        hr_sq.ne_zero, ne_eq, not_false_eq_true, and_true]
      constructor
      · rintro ⟨⟨⟨_, _⟩, _⟩, hpr⟩
        exact ⟨fun i => hpr ▸ dvd_prod_of_mem f (mem_univ i), hpr⟩
      · rintro ⟨hdvd, hpr⟩
        refine ⟨⟨⟨fun i => ⟨⟨Nat.pos_of_dvd_of_pos (hdvd i) hr1,
          (Nat.le_of_dvd hr1 (hdvd i)).trans hrX⟩,
          hr_cop.coprime_dvd_left (hdvd i)⟩, by rwa [hpr]⟩, by rwa [hpr]⟩, hpr⟩
    have hcongr : ∀ f ∈ ((tupleSet M k x).filter (fun f => Squarefree (∏ i, f i))).filter
        (fun f => (∏ i, f i) = r),
        (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) = (1 : ℝ) / (r : ℝ) :=
      fun f hf => by rw [(mem_filter.mp hf).2]
    rw [sum_congr rfl hcongr, hset, sum_const, card_tuples_prod_eq_of_squarefree k hr_sq,
      nsmul_eq_mul, omegaPow]
    push_cast; ring
  · intro f hf
    simp only [mem_filter, tupleSet, Fintype.mem_piFinset, mem_Icc] at hf
    rcases hf with ⟨⟨hf_mem, hf_prod⟩, hf_sq⟩
    have hp_pos : 1 ≤ ∏ i : Fin k, f i := Finset.one_le_prod' fun i _ => (hf_mem i).1.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pos, Nat.le_floor hf_prod⟩, hf_sq,
      Nat.Coprime.prod_left fun i _ => (hf_mem i).2⟩

/-- Integrated sieve sum `H(u) = ∑_{r ∈ sieveSupp M u} 1 / f_K(r)`. -/
noncomputable def selbergH (K M : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ sieveSupp M u, 1 / selbergF K r

/-- Constant-factor upper and lower bounds on `selbergH K M u` without infinite products. -/
lemma selbergH_bounds {K M Z₀ : ℕ} (hK : 2 ≤ K) (hZ₀ : 64 * K ^ 4 ≤ Z₀)
    (hprime : ∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M) {u : ℝ} (_hu : 1 ≤ u) :
    (1 / 2 : ℝ) * coprimeDivSum M K u ≤ selbergH K M u ∧
      selbergH K M u ≤ 2 * coprimeDivSum M K u := by
  have hKp : (0 : ℝ) < K := by positivity
  have hZ₀_ge4 : 4 ≤ Z₀ := by
    have : 16 ≤ K ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ K ^ 4 := Nat.pow_le_pow_left hK 4
    omega
  have hp_gt : ∀ {r p : ℕ}, Nat.Coprime r M → p.Prime → p ∣ r → Z₀ < p := by
    intro r p hcop hpp hpr
    by_contra hle; push Not at hle
    exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpr (hprime p hpp hle))
  constructor
  · -- Lower bound: `selbergH ≥ ∑ omegaPow/r ≥ (1/2) coprimeDivSum`
    have h1 : ∑ r ∈ sieveSupp M u, omegaPow K r / (r : ℝ) ≤ selbergH K M u := by
      apply sum_le_sum; intro r hr
      have hrs := mem_filter.mp hr
      have heq_f : (r : ℝ) / omegaPow K r = ∏ p ∈ r.primeFactors, ((p : ℝ) / K) := by
        rw [prod_div_distrib, prod_const, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hrs.2.1, omegaPow]
      have hf_le : selbergF K r ≤ (r : ℝ) / omegaPow K r := by
        rw [selbergF, heq_f]
        apply prod_le_prod
        · intro p hp
          have hgt := hp_gt hrs.2.2 (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
          have h2K : (K : ℝ) ≤ p := by
            have : K ≤ Z₀ := by nlinarith [Nat.one_le_pow 3 K (by omega)]
            exact_mod_cast (show K ≤ p by omega)
          have : (1 : ℝ) ≤ (p : ℝ) / K := (one_le_div hKp).mpr h2K; linarith
        · intro p _; linarith
      have hf_pos : 0 < selbergF K r := by
        refine lt_of_lt_of_le zero_lt_one (selbergF_pos (by omega) (fun p hpp hle => ?_) hrs.2.2)
        exact hprime p hpp (by nlinarith [Nat.one_le_pow 3 K (by omega)])
      have hdiv := one_div_le_one_div_of_le hf_pos hf_le
      rwa [one_div_div] at hdiv
    refine le_trans ?_ h1
    -- Bound non-squarefree tuples in `tupleSet M K u`
    rw [sum_sieveSupp_omegaPow_eq, coprimeDivSum_eq_tupleSum]
    set T := tupleSet M K u
    have hsplit : ∑ f ∈ T, (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) =
        ∑ f ∈ T.filter (fun f => Squarefree (∏ i, f i)), (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) +
        ∑ f ∈ T.filter (fun f => ¬ Squarefree (∏ i, f i)), (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) :=
      (sum_filter_add_sum_filter_not T _ _).symm
    suffices hbad : ∑ f ∈ T.filter (fun f => ¬ Squarefree (∏ i, f i)),
        (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * ∑ f ∈ T, (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) by linarith
    -- Every non-squarefree tuple has `p ^ 2 ∣ ∏ i, f i` for some prime `p ∈ Icc (Z₀ + 1) ⌊u⌋₊`
    let Pset := (Icc (Z₀ + 1) ⌊u⌋₊).filter Nat.Prime
    have hcover : ∑ f ∈ T.filter (fun f => ¬ Squarefree (∏ i, f i)),
          (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) ≤
        ∑ p ∈ Pset, ∑ i : Fin K, ∑ j : Fin K,
          ∑ f ∈ T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j),
            (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) := by
      have hpoint : ∀ f ∈ T,
          (if ¬ Squarefree (∏ i, f i) then (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) else 0) ≤
          ∑ p ∈ Pset, ∑ i : Fin K, ∑ j : Fin K,
            (if (if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j) then
              (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) else 0) := by
        intro f hf
        by_cases hnsq : ¬ Squarefree (∏ i, f i)
        · rw [if_pos hnsq]
          rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
          rcases hnsq with ⟨p, hpp, hp2⟩
          simp only [T, tupleSet, mem_filter, Fintype.mem_piFinset, mem_Icc] at hf
          have hcop_prod : Nat.Coprime (∏ i, f i) M :=
            Nat.Coprime.prod_left fun i _ => (hf.1 i).2
          have hpZ : Z₀ < p := hp_gt hcop_prod hpp ((dvd_mul_left p p).trans hp2)
          have hprod_pos : 0 < ∏ i, f i := prod_pos fun i _ => (hf.1 i).1.1
          have hpu : p ≤ ⌊u⌋₊ := Nat.le_floor
            ((show (p : ℝ) ≤ (∏ i, f i : ℕ) by
              exact_mod_cast Nat.le_of_dvd hprod_pos ((dvd_mul_left p p).trans hp2)).trans hf.2)
          have hp_mem : p ∈ Pset := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpu⟩, hpp⟩
          obtain ⟨i₀, _, hi₀⟩ := (Prime.dvd_finsetProd_iff hpp.prime (g := f)).mp
            ((dvd_mul_left p p).trans hp2)
          have hrem : p ∣ (f i₀ / p) * ∏ l ∈ univ.erase i₀, f l := by
            have hmul : ∏ l, f l = p * ((f i₀ / p) * ∏ l ∈ univ.erase i₀, f l) := by
              rw [← mul_prod_erase univ f (mem_univ i₀), ← mul_assoc, Nat.mul_div_cancel' hi₀]
            rw [hmul] at hp2
            exact Nat.dvd_of_mul_dvd_mul_left hpp.pos hp2
          obtain ⟨j₀, hcond⟩ : ∃ j₀ : Fin K,
              if i₀ = j₀ then p * p ∣ f i₀ else p ∣ f i₀ ∧ p ∣ f j₀ := by
            rcases hpp.dvd_mul.mp hrem with hfi | hrest
            · refine ⟨i₀, ?_⟩; rw [if_pos rfl]
              rcases hfi with ⟨c, hc⟩
              exact ⟨c, by rw [← Nat.mul_div_cancel' hi₀, hc, mul_assoc]⟩
            · obtain ⟨j₀, hj₀, hfj⟩ := (Prime.dvd_finsetProd_iff hpp.prime (g := f)).mp hrest
              refine ⟨j₀, ?_⟩; rw [if_neg (Ne.symm (mem_erase.mp hj₀).1)]
              exact ⟨hi₀, hfj⟩
          calc (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ)
              ≤ ∑ j : Fin K, if (if i₀ = j then p * p ∣ f i₀ else p ∣ f i₀ ∧ p ∣ f j) then
                  (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) else 0 := by
                have := single_le_sum (f := fun j : Fin K =>
                  if (if i₀ = j then p * p ∣ f i₀ else p ∣ f i₀ ∧ p ∣ f j) then
                    (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> positivity) (mem_univ j₀)
                simpa [if_pos hcond] using this
            _ ≤ ∑ i : Fin K, ∑ j : Fin K,
                  if (if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j) then
                    (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) else 0 :=
                single_le_sum (f := fun i : Fin K => ∑ j : Fin K,
                    if (if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j) then
                      (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) else 0)
                  (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
                  (mem_univ i₀)
            _ ≤ _ := single_le_sum (f := fun p : ℕ => ∑ i : Fin K, ∑ j : Fin K,
                    if (if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j) then
                      (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) else 0)
                (fun _ _ => sum_nonneg fun _ _ =>
                  sum_nonneg fun _ _ => by split_ifs <;> positivity) hp_mem
        · rw [if_neg hnsq]
          exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            sum_nonneg fun _ _ => by split_ifs <;> positivity
      simp_rw [sum_filter]
      refine (sum_le_sum hpoint).trans (le_of_eq ?_)
      rw [sum_comm]; apply sum_congr rfl; intro p _
      rw [sum_comm]; apply sum_congr rfl; intro i _
      rw [sum_comm]
    refine hcover.trans ?_
    have hcell : ∀ p ∈ Pset, ∀ i : Fin K, ∀ j : Fin K,
        ∑ f ∈ T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j),
          (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ) ≤
          (1 / (p : ℝ) ^ 2) * ∑ g ∈ T, (1 : ℝ) / ((∏ l, g l : ℕ) : ℝ) := by
      intro p hp i j
      have hpp : p.Prime := (mem_filter.mp hp).2
      let shrink : (Fin K → ℕ) → (Fin K → ℕ) := fun f l =>
        if i = j then (if l = i then f l / (p * p) else f l)
        else (if l = i ∨ l = j then f l / p else f l)
      have hprod_shrink : ∀ f ∈ T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j),
          p * p * ∏ l, shrink f l = ∏ l, f l := by
        intro f hf
        have hcond := (mem_filter.mp hf).2
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at hcond
          rw [← mul_prod_erase univ (shrink f) (mem_univ i),
            ← mul_prod_erase univ f (mem_univ i)]
          have h0 : shrink f i = f i / (p * p) := by simp [shrink]
          have hrest : ∏ l ∈ univ.erase i, shrink f l = ∏ l ∈ univ.erase i, f l :=
            prod_congr rfl fun l hl => by simp [shrink, (mem_erase.mp hl).1]
          rw [h0, hrest, ← mul_assoc, Nat.mul_div_cancel' hcond]
        · simp only [if_neg hij] at hcond
          rw [← mul_prod_erase univ (shrink f) (mem_univ i),
            ← mul_prod_erase (univ.erase i) (shrink f) (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
            ← mul_prod_erase univ f (mem_univ i),
            ← mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
          have hi : shrink f i = f i / p := by simp [shrink, hij]
          have hj : shrink f j = f j / p := by simp [shrink, hij]
          have hrest : ∏ l ∈ (univ.erase i).erase j, shrink f l =
              ∏ l ∈ (univ.erase i).erase j, f l :=
            prod_congr rfl fun l hl => by
              have hlj : l ≠ j := (mem_erase.mp hl).1
              have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
              simp [shrink, hij, hli, hlj]
          rw [hi, hj, hrest]
          calc p * p * (f i / p * (f j / p * ∏ l ∈ (univ.erase i).erase j, f l))
              = (p * (f i / p)) * ((p * (f j / p)) * ∏ l ∈ (univ.erase i).erase j, f l) := by ring
            _ = _ := by rw [Nat.mul_div_cancel' hcond.1, Nat.mul_div_cancel' hcond.2]
      have hmaps : ∀ f ∈ T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j),
          shrink f ∈ T := by
        intro f hf
        have hfT := mem_filter.mp (mem_filter.mp hf).1
        have hfp := Fintype.mem_piFinset.mp hfT.1
        have hcond := (mem_filter.mp hf).2
        have hdvd_l : ∀ l, shrink f l ∣ f l := fun l => by
          dsimp only [shrink]
          by_cases hij : i = j
          · rw [if_pos hij]; split_ifs with hli
            · exact Nat.div_dvd_of_dvd (by subst hli; rwa [if_pos hij] at hcond)
            · exact dvd_refl _
          · rw [if_neg hij]; simp only [if_neg hij] at hcond
            split_ifs with h
            · rcases h with rfl | rfl
              · exact Nat.div_dvd_of_dvd hcond.1
              · exact Nat.div_dvd_of_dvd hcond.2
            · exact dvd_refl _
        have hpos_l : ∀ l, 1 ≤ shrink f l := fun l => by
          have hfl_pos : 1 ≤ f l := (mem_Icc.mp (mem_filter.mp (hfp l)).1).1
          have : 0 < ∏ m, shrink f m := by
            by_contra h0
            have hz : ∏ m, shrink f m = 0 := by omega
            have hpr := hprod_shrink f hf
            rw [hz, mul_zero] at hpr
            exact (prod_pos fun m _ => (mem_Icc.mp (mem_filter.mp (hfp m)).1).1).ne' hpr.symm
          exact Nat.pos_of_ne_zero fun hz => this.ne' (prod_eq_zero (mem_univ l) hz)
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun l => mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hpos_l l, (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp (hfp l)).1).1
            (hdvd_l l)).trans (mem_Icc.mp (mem_filter.mp (hfp l)).1).2⟩,
            (mem_filter.mp (hfp l)).2.coprime_dvd_left (hdvd_l l)⟩, ?_⟩
        have hle_nat : ∏ l, shrink f l ≤ ∏ l, f l :=
          prod_le_prod' fun l _ => Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp (hfp l)).1).1 (hdvd_l l)
        exact (show ((∏ l, shrink f l : ℕ) : ℝ) ≤ ((∏ l, f l : ℕ) : ℝ) by exact_mod_cast hle_nat).trans
          hfT.2
      have hinj : Set.InjOn shrink
          ↑(T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j)) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have hc₁ := (mem_filter.mp hf₁).2
        have hc₂ := (mem_filter.mp hf₂).2
        funext l
        have hl := congr_fun heq l
        dsimp only [shrink] at hl
        by_cases hij : i = j
        · simp only [if_pos hij] at hl hc₁ hc₂
          split_ifs at hl with hli
          · subst hli; rw [← Nat.mul_div_cancel' hc₁, ← Nat.mul_div_cancel' hc₂, hl]
          · exact hl
        · simp only [if_neg hij] at hl hc₁ hc₂
          split_ifs at hl with h
          · rcases h with rfl | rfl
            · rw [← Nat.mul_div_cancel' hc₁.1, ← Nat.mul_div_cancel' hc₂.1, hl]
            · rw [← Nat.mul_div_cancel' hc₁.2, ← Nat.mul_div_cancel' hc₂.2, hl]
          · exact hl
      rw [mul_sum]
      calc ∑ f ∈ T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j),
            (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ)
          = ∑ f ∈ T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j),
              (1 / (p : ℝ) ^ 2) * ((1 : ℝ) / ((∏ l, shrink f l : ℕ) : ℝ)) := by
            apply sum_congr rfl; intro f hf
            rw [← hprod_shrink f hf]; push_cast; ring
        _ = ∑ g ∈ (T.filter _).image shrink, (1 / (p : ℝ) ^ 2) * ((1 : ℝ) / ((∏ l, g l : ℕ) : ℝ)) :=
            (sum_image (f := fun g : Fin K → ℕ => (1 / (p : ℝ) ^ 2) * ((1 : ℝ) / ((∏ l, g l : ℕ) : ℝ))) hinj).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)
    set Stot := ∑ g ∈ T, (1 : ℝ) / ((∏ l, g l : ℕ) : ℝ)
    have hStot_nn : 0 ≤ Stot := sum_nonneg fun _ _ => by positivity
    calc ∑ p ∈ Pset, ∑ i : Fin K, ∑ j : Fin K,
          ∑ f ∈ T.filter (fun f => if i = j then p * p ∣ f i else p ∣ f i ∧ p ∣ f j),
            (1 : ℝ) / ((∏ l, f l : ℕ) : ℝ)
        ≤ ∑ p ∈ Pset, ∑ _i : Fin K, ∑ _j : Fin K, (1 / (p : ℝ) ^ 2) * Stot :=
          sum_le_sum fun p hp => sum_le_sum fun i _ => sum_le_sum fun j _ => hcell p hp i j
      _ = ((K : ℝ) ^ 2 * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2) * Stot := by
          simp only [sum_const, card_fin, nsmul_eq_mul]
          rw [mul_comm ((K : ℝ) ^ 2), mul_assoc, sum_mul]; apply sum_congr rfl; intro p _; ring
      _ ≤ ((K : ℝ) ^ 2 * (1 / (Z₀ : ℝ))) * Stot := by
          apply mul_le_mul_of_nonneg_right _ hStot_nn
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => by positivity)).trans (sum_inv_sq_gt_le (by omega) ⌊u⌋₊)
      _ ≤ (1 / 2 : ℝ) * Stot := by
          apply mul_le_mul_of_nonneg_right _ hStot_nn
          have hZpos : (0 : ℝ) < Z₀ := by exact_mod_cast (show 0 < Z₀ by omega)
          rw [mul_one_div, div_le_iff₀ hZpos]
          have hZr : (64 : ℝ) * (K : ℝ) ^ 4 ≤ Z₀ := by exact_mod_cast hZ₀
          have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ K := by exact_mod_cast hK
            nlinarith
          nlinarith
  · -- Upper bound: `selbergH ≤ 2 * ∑ omegaPow/r ≤ 2 * coprimeDivSum`
    have hfactor : ∀ r ∈ sieveSupp M u,
        1 / selbergF K r ≤
          ∑ e ∈ r.divisors, ((2 * (K : ℝ) ^ 2) ^ e.primeFactors.card / (e : ℝ) ^ 2) *
            (omegaPow K (r / e) / ((r / e : ℕ) : ℝ)) := by
      intro r hr
      rcases mem_filter.mp hr with ⟨hrI, hr_sq, hr_cop⟩
      have hr_pos : 0 < r := (mem_Icc.mp hrI).1
      have h1 : 1 / selbergF K r =
          (omegaPow K r / (r : ℝ)) * ∏ p ∈ r.primeFactors, (1 + (K : ℝ) / ((p : ℝ) - K)) := by
        have hprod1 : (omegaPow K r / (r : ℝ)) = ∏ p ∈ r.primeFactors, ((K : ℝ) / p) := by
          rw [prod_div_distrib, prod_const, ← Nat.cast_prod,
            Nat.prod_primeFactors_of_squarefree hr_sq, omegaPow]
        have hprod2 : 1 / selbergF K r = ∏ p ∈ r.primeFactors, ((K : ℝ) / ((p : ℝ) - K)) := by
          rw [selbergF, one_div, ← prod_inv_distrib]
          apply prod_congr rfl; intro p hp
          have hpgt := hp_gt hr_cop (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
          have hpr : (K : ℝ) < p := by
            exact_mod_cast (show K < p by nlinarith [Nat.one_le_pow 3 K (by omega)])
          have hsub : (p : ℝ) - K ≠ 0 := by linarith
          field_simp [hKp.ne', hsub]
        rw [hprod2, hprod1, ← prod_mul_distrib]
        apply prod_congr rfl; intro p hp
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hpr_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
        have hpgt := hp_gt hr_cop hpp (Nat.mem_primeFactors.mp hp).2.1
        have hpr : (K : ℝ) < p := by
          exact_mod_cast (show K < p by nlinarith [Nat.one_le_pow 3 K (by omega)])
        have hsub : (p : ℝ) - K ≠ 0 := by linarith
        field_simp [hpr_pos.ne', hsub]; ring
      rw [h1]
      have h2 : ∏ p ∈ r.primeFactors, (1 + (K : ℝ) / ((p : ℝ) - K)) ≤
          ∏ p ∈ r.primeFactors, (1 + 2 * (K : ℝ) / p) := by
        apply prod_le_prod
        · intro p hp
          have hpgt := hp_gt hr_cop (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
          have hpr : (2 : ℝ) * K < p := by
            exact_mod_cast (show 2 * K < p by nlinarith [Nat.one_le_pow 3 K (by omega)])
          have : 0 ≤ (K : ℝ) / ((p : ℝ) - K) := div_nonneg hKp.le (by linarith)
          linarith
        · intro p hp
          have hpgt := hp_gt hr_cop (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
          have hpr : (2 : ℝ) * K < p := by
            exact_mod_cast (show 2 * K < p by nlinarith [Nat.one_le_pow 3 K (by omega)])
          have h1' : (K : ℝ) / ((p : ℝ) - K) ≤ 2 * (K : ℝ) / p := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          linarith
      refine (mul_le_mul_of_nonneg_left h2 (by simp only [omegaPow]; positivity)).trans (le_of_eq ?_)
      rw [Finset.prod_one_add, mul_sum]
      refine sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
      · intro s hs
        exact Nat.mem_divisors.mpr ⟨Nat.prod_primeFactors_of_squarefree hr_sq ▸
          prod_dvd_prod_of_subset s _ id (mem_powerset.mp hs), hr_pos.ne'⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have hp₁ : ∀ p ∈ s₁, p.Prime := fun p hp =>
          (Nat.mem_primeFactors.mp (mem_powerset.mp hs₁ hp)).1
        have hp₂ : ∀ p ∈ s₂, p.Prime := fun p hp =>
          (Nat.mem_primeFactors.mp (mem_powerset.mp hs₂ hp)).1
        rw [← Nat.primeFactors_prod hp₁, ← Nat.primeFactors_prod hp₂, heq]
      · intro e he
        have her : e ∣ r := Nat.dvd_of_mem_divisors he
        have he_sq : Squarefree e := hr_sq.squarefree_of_dvd her
        exact ⟨e.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono her hr_pos.ne'),
          Nat.prod_primeFactors_of_squarefree he_sq⟩
      · intro s hs
        set e := ∏ p ∈ s, p
        have hps : ∀ p ∈ s, p.Prime := fun p hp =>
          (Nat.mem_primeFactors.mp (mem_powerset.mp hs hp)).1
        have hpf_e : e.primeFactors = s := Nat.primeFactors_prod hps
        have her : e ∣ r := Nat.prod_primeFactors_of_squarefree hr_sq ▸
          prod_dvd_prod_of_subset s _ id (mem_powerset.mp hs)
        have hmul : r = e * (r / e) := (Nat.mul_div_cancel' her).symm
        have hcop_e : Nat.Coprime e (r / e) := Nat.coprime_of_squarefree_mul (hmul ▸ hr_sq)
        have homega : omegaPow K r = (K : ℝ) ^ s.card * omegaPow K (r / e) := by
          conv_lhs => rw [hmul]
          rw [omegaPow_mul_of_coprime hcop_e, omegaPow, hpf_e]
        have hr_cast : (r : ℝ) = (e : ℝ) * ((r / e : ℕ) : ℝ) := by
          exact_mod_cast hmul
        have hprod_s : ∏ p ∈ s, (2 * (K : ℝ) / p) = (2 * (K : ℝ)) ^ s.card / (e : ℝ) := by
          rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
        have hep : (0 : ℝ) < e := Nat.cast_pos.mpr (prod_pos fun p hp => (hps p hp).pos)
        have hqp : (0 : ℝ) < ((r / e : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hr_pos her) (prod_pos fun p hp => (hps p hp).pos))
        rw [homega, hr_cast, hprod_s, hpf_e]
        rw [show (2 * (K : ℝ) ^ 2) ^ s.card = (K : ℝ) ^ s.card * (2 * (K : ℝ)) ^ s.card by
          rw [← mul_pow]; congr 1; ring]
        field_simp [hep.ne', hqp.ne']
    calc selbergH K M u
        ≤ ∑ r ∈ sieveSupp M u, ∑ e ∈ r.divisors,
            ((2 * (K : ℝ) ^ 2) ^ e.primeFactors.card / (e : ℝ) ^ 2) *
              (omegaPow K (r / e) / ((r / e : ℕ) : ℝ)) := sum_le_sum hfactor
      _ ≤ (∑ e ∈ sieveSupp M u, (2 * (K : ℝ) ^ 2) ^ e.primeFactors.card / (e : ℝ) ^ 2) *
          (∑ q ∈ sieveSupp M u, omegaPow K q / (q : ℝ)) := by
          rw [sum_sigma', sum_mul_sum, ← sum_product']
          refine le_trans (b := ∑ x ∈ (sieveSupp M u ×ˢ sieveSupp M u).filter
                (fun x => x.1 * x.2 ≤ ⌊u⌋₊ ∧ Nat.Coprime x.1 x.2),
                ((2 * (K : ℝ) ^ 2) ^ x.1.primeFactors.card / (x.1 : ℝ) ^ 2) *
                  (omegaPow K x.2 / (x.2 : ℝ)))
            (le_of_eq (sum_bij (fun p _ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_))
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by
              simp only [omegaPow]; positivity)
          · rintro ⟨r, e⟩ hp
            rcases mem_sigma.mp hp with ⟨hr, he⟩
            rcases mem_filter.mp hr with ⟨hrI, hr_sq, hr_cop⟩
            rcases mem_Icc.mp hrI with ⟨hr1, hru⟩
            have her : e ∣ r := Nat.dvd_of_mem_divisors he
            have he_pos : 0 < e := Nat.pos_of_dvd_of_pos her hr1
            have hq_pos : 0 < r / e := Nat.div_pos (Nat.le_of_dvd hr1 her) he_pos
            have hmul : e * (r / e) = r := Nat.mul_div_cancel' her
            have hqr : r / e ∣ r := ⟨e, by rw [mul_comm, hmul]⟩
            exact mem_filter.mpr ⟨mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨he_pos, (Nat.le_of_dvd hr1 her).trans hru⟩,
                hr_sq.squarefree_of_dvd her, hr_cop.coprime_dvd_left her⟩,
               mem_filter.mpr ⟨mem_Icc.mpr ⟨hq_pos, (Nat.le_of_dvd hr1 hqr).trans hru⟩,
                hr_sq.squarefree_of_dvd hqr, hr_cop.coprime_dvd_left hqr⟩⟩,
              hmul.symm ▸ hru, Nat.coprime_of_squarefree_mul (hmul.symm ▸ hr_sq)⟩
          · rintro ⟨r₁, e₁⟩ hp₁ ⟨r₂, e₂⟩ hp₂ heq
            dsimp only at heq; rcases Prod.mk.inj heq with ⟨he12, hq12⟩
            have hr : r₁ = r₂ := by
              calc r₁ = e₁ * (r₁ / e₁) :=
                    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hp₁).2)).symm
                _ = e₂ * (r₂ / e₂) := by rw [hq12, he12]
                _ = r₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hp₂).2)
            subst hr; cases he12; rfl
          · rintro ⟨e, q⟩ hx
            rcases mem_filter.mp hx with ⟨hprod, hle, hcop_eq⟩
            rcases mem_product.mp hprod with ⟨he, hq⟩
            rcases mem_filter.mp he with ⟨heI, he_sq, he_cop⟩
            rcases mem_filter.mp hq with ⟨hqI, hq_sq, hq_cop⟩
            have he_pos := (mem_Icc.mp heI).1
            have hr_pos : 0 < e * q := Nat.mul_pos he_pos (mem_Icc.mp hqI).1
            refine ⟨⟨e * q, e⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_pos, hle⟩,
              (Nat.squarefree_mul hcop_eq).mpr ⟨he_sq, hq_sq⟩, he_cop.mul_left hq_cop⟩,
              Nat.mem_divisors.mpr ⟨dvd_mul_right e q, hr_pos.ne'⟩⟩,
              by simp [Nat.mul_div_cancel_left q he_pos]⟩
          · rintro ⟨r, e⟩ _; rfl
      _ ≤ 2 * coprimeDivSum M K u := by
          apply mul_le_mul
          · -- `∑_{e ∈ sieveSupp M u} (2 K^2)^ω(e) / e^2 ≤ 1 + ∑_{e > Z₀} 1/(e √e) ≤ 2`
            rw [← sum_filter_add_sum_filter_not (sieveSupp M u) (fun e => e = 1)]
            have h1 : ∑ e ∈ (sieveSupp M u).filter (fun e => e = 1),
                (2 * (K : ℝ) ^ 2) ^ e.primeFactors.card / (e : ℝ) ^ 2 ≤ 1 := by
              have hsub : (sieveSupp M u).filter (fun e => e = 1) ⊆ {1} := fun e he =>
                mem_singleton.mpr (mem_filter.mp he).2
              refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
              simp
            have h2 : ∑ e ∈ (sieveSupp M u).filter (fun e => ¬ e = 1),
                (2 * (K : ℝ) ^ 2) ^ e.primeFactors.card / (e : ℝ) ^ 2 ≤ 1 := by
              have hsub : (sieveSupp M u).filter (fun e => ¬ e = 1) ⊆ Icc (Z₀ + 1) ⌊u⌋₊ := by
                intro e he
                rcases mem_filter.mp he with ⟨hes, hne1⟩
                rcases mem_filter.mp hes with ⟨heI, _, he_cop⟩
                obtain ⟨p, hpp, hpe⟩ := Nat.exists_prime_and_dvd hne1
                have hpZ := hp_gt he_cop hpp hpe
                have hep := Nat.le_of_dvd (mem_Icc.mp heI).1 hpe
                exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp heI).2⟩
              have hterm : ∀ e ∈ (sieveSupp M u).filter (fun e => ¬ e = 1),
                  (2 * (K : ℝ) ^ 2) ^ e.primeFactors.card / (e : ℝ) ^ 2 ≤
                    1 / ((e : ℝ) * Real.sqrt e) := by
                intro e he
                rcases mem_filter.mp (mem_filter.mp he).1 with ⟨heI, he_sq, he_cop⟩
                have hep : (0 : ℝ) < e := Nat.cast_pos.mpr (mem_Icc.mp heI).1
                have hpow_le : (2 * (K : ℝ) ^ 2) ^ e.primeFactors.card ≤ Real.sqrt e := by
                  have hsq : ((2 * (K : ℝ) ^ 2) ^ e.primeFactors.card) ^ 2 ≤ (e : ℝ) := by
                    have hep : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
                      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree he_sq]
                      rw [Nat.cast_prod]
                    rw [← pow_mul, mul_comm _ 2, pow_mul, ← prod_const, hep]
                    apply prod_le_prod (fun _ _ => by positivity)
                    intro p hp
                    have hpZ := hp_gt he_cop (Nat.mem_primeFactors.mp hp).1
                      (Nat.mem_primeFactors.mp hp).2.1
                    have hpr : (64 : ℝ) * (K : ℝ) ^ 4 ≤ p := by
                      exact_mod_cast (show 64 * K ^ 4 ≤ p by omega)
                    nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 4 by positivity]
                  exact Real.le_sqrt_of_sq_le hsq
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hse : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt hep.le
                calc (2 * (K : ℝ) ^ 2) ^ e.primeFactors.card * ((e : ℝ) * Real.sqrt e)
                    ≤ Real.sqrt e * ((e : ℝ) * Real.sqrt e) :=
                      mul_le_mul_of_nonneg_right hpow_le (by positivity)
                  _ = 1 * (e : ℝ) ^ 2 := by nlinarith
              exact (sum_le_sum hterm).trans
                ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                  (sum_inv_rpow_three_halves_le hZ₀_ge4 ⌊u⌋₊))
            linarith
          · rw [sum_sieveSupp_omegaPow_eq, coprimeDivSum_eq_tupleSum]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          · exact sum_nonneg fun _ _ => by simp only [omegaPow]; positivity
          · norm_num

/-- Standard Selberg diagonal vector `η_R(r) = 1 - log r / log R` for `1 ≤ r ≤ R`, else `0`. -/
noncomputable def etaLog (R : ℝ) (r : ℕ) : ℝ :=
  if 1 ≤ r ∧ (r : ℝ) ≤ R then 1 - Real.log r / Real.log R else 0

lemma etaLog_bounds {R : ℝ} (_hR : 2 ≤ R) (r : ℕ) :
    0 ≤ etaLog R r ∧ etaLog R r ≤ 1 := by
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  simp only [etaLog]
  split_ifs with h
  · have h1 : 0 ≤ Real.log r / Real.log R :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast h.1)) hlogR.le
    have h2 : Real.log r / Real.log R ≤ 1 :=
      (div_le_one hlogR).mpr (Real.log_le_log (Nat.cast_pos.mpr h.1) h.2)
    exact ⟨by linarith, by linarith⟩
  · norm_num

lemma abs_etaLog_le_one {R : ℝ} (hR : 2 ≤ R) (r : ℕ) : |etaLog R r| ≤ 1 := by
  rw [abs_of_nonneg (etaLog_bounds hR r).1]; exact (etaLog_bounds hR r).2

/-- Three-line calculus-free lower bound on `J(R) = ∑_{r ∈ sieveSupp M R} (etaLog R r)^2 / f_K(r)`. -/
lemma selbergJ_lower {K M Z₀ : ℕ} (hK : 2 ≤ K) (hM : 2 ≤ M) (hZ₀ : 64 * K ^ 4 ≤ Z₀)
    (hprime : ∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R →
      (1 / 6 : ℝ) * ((Nat.totient M : ℝ) / M) ^ K * (Real.log R) ^ K /
          ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2) -
        C * (1 + Real.log R) ^ (K - 1) ≤
        ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r := by
  obtain ⟨C₀, hC₀, hdiv⟩ := coprimeDivSum_approx hM K (by omega)
  refine ⟨C₀, hC₀, fun R hR => ?_⟩
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set θ : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 := (div_le_one hK1).mpr (by linarith)
  set u : ℝ := Real.exp (θ * Real.log R)
  have hu1 : 1 ≤ u := Real.one_le_exp (by positivity)
  have huR : u ≤ R := by
    conv_rhs => rw [← Real.exp_log (by linarith : (0 : ℝ) < R)]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left hlogR.le hθ_le)
  have hθK : (1 / 3 : ℝ) ≤ θ ^ K := by
    have hinv : θ⁻¹ = 1 + 1 / (K : ℝ) := by
      have hKne : (K : ℝ) ≠ 0 := by positivity
      dsimp only [θ]; field_simp [hKne, hK1.ne']
    have hpow : (θ⁻¹) ^ K ≤ 3 := by
      calc (θ⁻¹) ^ K = (1 + 1 / (K : ℝ)) ^ K := by rw [hinv]
        _ ≤ (Real.exp (1 / (K : ℝ))) ^ K :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (K : ℝ))]) K
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul, mul_one_div, div_self (by positivity : (K : ℝ) ≠ 0)]
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [inv_pow] at hpow
    have hpos : 0 < θ ^ K := pow_pos hθ_pos K
    rw [div_le_iff₀ (by norm_num)]
    have := (inv_le_iff_one_le_mul₀ hpos).mp hpow
    linarith
  have hJ_ge : (1 / ((K : ℝ) + 1) ^ 2) * selbergH K M u ≤
      ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r := by
    rw [selbergH, mul_sum]
    calc ∑ r ∈ sieveSupp M u, 1 / ((K : ℝ) + 1) ^ 2 * (1 / selbergF K r)
        ≤ ∑ r ∈ sieveSupp M u, (etaLog R r) ^ 2 / selbergF K r := by
          apply sum_le_sum; intro r hr
          rcases mem_filter.mp hr with ⟨hrI, _, hr_cop⟩
          have hr1 : 1 ≤ r := (mem_Icc.mp hrI).1
          have hru : (r : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hrI).2
          have hrR : (r : ℝ) ≤ R := hru.trans huR
          have hlog_le : Real.log r / Real.log R ≤ θ := by
            rw [div_le_iff₀ hlogR]
            calc Real.log r ≤ Real.log u := Real.log_le_log (Nat.cast_pos.mpr hr1) hru
              _ = θ * Real.log R := Real.log_exp _
          have heta : 1 / ((K : ℝ) + 1) ≤ etaLog R r := by
            simp only [etaLog, if_pos (And.intro hr1 hrR)]
            have : 1 - θ = 1 / ((K : ℝ) + 1) := by dsimp only [θ]; field_simp [hK1.ne']; ring
            linarith
          have hf_pos : 0 < selbergF K r := lt_of_lt_of_le zero_lt_one
            (selbergF_pos (by omega) (fun p hpp hle =>
              hprime p hpp (by nlinarith [Nat.one_le_pow 3 K (by omega)])) hr_cop)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right
            (by simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) heta 2) hf_pos.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun r hr => mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hr).1).1,
            (mem_Icc.mp (mem_filter.mp hr).1).2.trans (Nat.floor_mono huR)⟩, (mem_filter.mp hr).2⟩)
          (fun r hr _ => div_nonneg (sq_nonneg _)
            (lt_of_lt_of_le zero_lt_one (selbergF_pos (by omega) (fun p hpp hle =>
              hprime p hpp (by nlinarith [Nat.one_le_pow 3 K (by omega)]))
              (mem_filter.mp hr).2.2)).le)
  refine le_trans ?_ hJ_ge
  have hH_lb := (selbergH_bounds hK hZ₀ hprime hu1).1
  have hT_lb := (abs_le.mp (hdiv u hu1)).1
  have hlogu : Real.log u = θ * Real.log R := Real.log_exp _
  have hlogu_le : (1 + Real.log u) ^ (K - 1) ≤ (1 + Real.log R) ^ (K - 1) :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hu1])
      (by linarith [Real.log_le_log (by linarith) huR]) _
  set α : ℝ := (Nat.totient M : ℝ) / M
  have hmain_u : (1 / 3 : ℝ) * (α ^ K * (Real.log R) ^ K / K.factorial) ≤
      α ^ K * (Real.log u) ^ K / K.factorial := by
    rw [hlogu, mul_pow]
    have hα_nn : 0 ≤ α := by positivity
    have hnn : 0 ≤ α ^ K * (Real.log R) ^ K / K.factorial := by positivity
    calc (1 / 3 : ℝ) * (α ^ K * (Real.log R) ^ K / K.factorial)
        ≤ θ ^ K * (α ^ K * (Real.log R) ^ K / K.factorial) :=
          mul_le_mul_of_nonneg_right hθK hnn
      _ = α ^ K * (θ ^ K * (Real.log R) ^ K) / K.factorial := by ring
  have hK1_ge1 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
  have hC_shrink : (1 / (2 * ((K : ℝ) + 1) ^ 2)) * (C₀ * (1 + Real.log u) ^ (K - 1)) ≤
      C₀ * (1 + Real.log R) ^ (K - 1) := by
    calc (1 / (2 * ((K : ℝ) + 1) ^ 2)) * (C₀ * (1 + Real.log u) ^ (K - 1))
        ≤ 1 * (C₀ * (1 + Real.log u) ^ (K - 1)) :=
          mul_le_mul_of_nonneg_right
            (div_le_one_of_le₀ (by linarith) (by positivity)) (mul_nonneg hC₀ (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ u by linarith)]) _))
      _ ≤ C₀ * (1 + Real.log R) ^ (K - 1) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hlogu_le hC₀
  have hstep1 : (1 / (2 * ((K : ℝ) + 1) ^ 2)) *
        ((1 / 3 : ℝ) * (α ^ K * (Real.log R) ^ K / K.factorial) -
          C₀ * (1 + Real.log u) ^ (K - 1)) ≤
      (1 / ((K : ℝ) + 1) ^ 2) * selbergH K M u := by
    calc (1 / (2 * ((K : ℝ) + 1) ^ 2)) *
          ((1 / 3 : ℝ) * (α ^ K * (Real.log R) ^ K / K.factorial) -
            C₀ * (1 + Real.log u) ^ (K - 1))
        ≤ (1 / (2 * ((K : ℝ) + 1) ^ 2)) * coprimeDivSum M K u :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / ((K : ℝ) + 1) ^ 2) * ((1 / 2 : ℝ) * coprimeDivSum M K u) := by
          have h1 : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [h1]
      _ ≤ (1 / ((K : ℝ) + 1) ^ 2) * selbergH K M u :=
          mul_le_mul_of_nonneg_left hH_lb (by positivity)
  have halg : (1 / (2 * ((K : ℝ) + 1) ^ 2)) *
      ((1 / 3 : ℝ) * (α ^ K * (Real.log R) ^ K / K.factorial)) =
      (1 / 6 : ℝ) * α ^ K * (Real.log R) ^ K / ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2) := by
    have h1 : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have h2 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    field_simp [h1, h2]; ring
  linarith

/-- Second-sum strip bound:
`∑_{r ∈ sieveSupp M R} (etaLog R r)^2 / f(r) * (∑_{R/r < p ≤ R} 1/p) ≤ (150 log K + 450) * J(R)`
for large `R`. -/
private lemma sum_prime_inv_le_sixteen_log {R : ℝ} (hR4 : 4 ≤ R) (a : ℝ) :
    ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / p ≤
      16 * Real.log R := by
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogR_ge1 : 1 ≤ Real.log R := by
    have : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    refine this.trans ?_
    rw [show (2 : ℝ) * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by norm_num) hR4
  have hsub : (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)) ⊆
      insert 2 ((Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ))) := by
    intro p hp; rcases mem_filter.mp hp with ⟨hpI, hpp, _⟩
    by_cases hp2 : p = 2
    · exact mem_insert.mpr (Or.inl hp2)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hpI, hpp,
        by exact_mod_cast lt_of_le_of_ne hpp.two_le (Ne.symm hp2)⟩))
  have hnot : (2 : ℕ) ∉ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)) := by simp
  have hs := sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => (1 : ℝ) / p)
    (fun _ _ _ => by positivity)
  rw [sum_insert hnot, Nat.cast_ofNat] at hs
  have hinv := sum_prime_inv_Ioc_le (a := 2) (b := R) le_rfl (by linarith)
  have hll : Real.log (Real.log R / Real.log 2) ≤ (3 / 2 : ℝ) * Real.log R - 1 := by
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
    have : Real.log R / Real.log 2 ≤ (3 / 2 : ℝ) * Real.log R := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  linarith

private lemma second_prime_pointwise {K : ℕ} (_hK : 2 ≤ K) {R : ℝ} (hR4 : 4 ≤ R)
    (_hlogR_K : 4 * (K : ℝ) ^ 2 + 4 ≤ Real.log R) {r : ℕ} (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R)
    (hf_pos : 0 < selbergF K r) :
    ((etaLog R r) ^ 2 / selbergF K r) *
      (∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ R / (r : ℝ) < (p : ℝ)), (1 : ℝ) / p) ≤
      (9 * Real.log K + 6) * ((etaLog R r) ^ 2 / selbergF K r) +
        ((9 * Real.log K + 16) / (K : ℝ) ^ 2) * (1 / selbergF K r) := by
  have hlogR_pos : 0 < Real.log R := by linarith [sq_nonneg (K : ℝ)]
  have hKp : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2_nn : 0 ≤ (K : ℝ) ^ 2 := sq_nonneg _
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
  let Psum : ℝ :=
    ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ R / (r : ℝ) < (p : ℝ)), (1 : ℝ) / p
  have hP_nn : 0 ≤ Psum := sum_nonneg fun _ _ => by positivity
  let y : ℝ := etaLog R r
  have hy_eq : y = 1 - Real.log r / Real.log R := by
    simp only [y, etaLog]; rw [if_pos ⟨hr1, hrR⟩]
  have hy_nn : 0 ≤ y := (etaLog_bounds (by linarith) r).1
  have hlogRr : Real.log (R / r) = y * Real.log R := by
    rw [Real.log_div (by linarith) hrp.ne', hy_eq]
    field_simp [hlogR_pos.ne']
  suffices h : y ^ 2 * Psum ≤
      (9 * Real.log K + 6) * y ^ 2 + (9 * Real.log K + 16) / (K : ℝ) ^ 2 by
    have := mul_le_mul_of_nonneg_right h (one_div_nonneg.mpr hf_pos.le)
    calc (y ^ 2 / selbergF K r) * Psum = (y ^ 2 * Psum) * (1 / selbergF K r) := by ring
      _ ≤ ((9 * Real.log K + 6) * y ^ 2 + (9 * Real.log K + 16) / (K : ℝ) ^ 2) *
            (1 / selbergF K r) := this
      _ = (9 * Real.log K + 6) * (y ^ 2 / selbergF K r) +
            ((9 * Real.log K + 16) / (K : ℝ) ^ 2) * (1 / selbergF K r) := by ring
  by_cases h1 : 1 / (K : ℝ) ≤ y
  · have hy_pos : 0 < y := lt_of_lt_of_le (one_div_pos.mpr hKp) h1
    have hRr_ge2 : 2 ≤ R / r := by
      have hlr : Real.log 2 ≤ Real.log (R / r) := by
        rw [hlogRr]
        have : 4 ≤ y * Real.log R := by
          have h1' : (K : ℝ) * y ≥ 1 := by
            have := mul_le_mul_of_nonneg_left h1 hKp.le
            rwa [mul_one_div_cancel hKp.ne'] at this
          have hK_le : 4 * (K : ℝ) ≤ Real.log R := by
            have : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
              nlinarith
            linarith
          have := mul_le_mul_of_nonneg_right hK_le hy_nn
          nlinarith
        linarith [Real.log_two_lt_d9]
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num),
        Real.exp_log (div_pos (by linarith) hrp)] at hlr
      exact hlr
    have hP : Psum ≤ 9 * Real.log K + 6 := by
      refine (sum_prime_inv_Ioc_le hRr_ge2 (div_le_self (by linarith)
        (by exact_mod_cast hr1))).trans ?_
      have h1y : Real.log R / (y * Real.log R) = 1 / y := by
        field_simp [hlogR_pos.ne', hy_pos.ne']
      have hle : Real.log R / Real.log (R / r) ≤ K := by
        rw [hlogRr, h1y, div_le_iff₀ hy_pos]
        have := (div_le_iff₀ hKp).mp h1; linarith
      have hll : Real.log (Real.log R / Real.log (R / r)) ≤ Real.log K :=
        Real.log_le_log (div_pos hlogR_pos (Real.log_pos (by linarith))) hle
      linarith
    have hnn : 0 ≤ (9 * Real.log K + 16) / (K : ℝ) ^ 2 :=
      div_nonneg (by linarith) hK2_nn
    linarith [mul_le_mul_of_nonneg_right hP (sq_nonneg y)]
  · push Not at h1
    suffices h2s : y ^ 2 * Psum ≤ (9 * Real.log K + 16) / (K : ℝ) ^ 2 by
      have : 0 ≤ (9 * Real.log K + 6) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
      linarith
    by_cases h2 : 2 ≤ R / r
    · have hy_pos : 0 < y :=
        pos_of_mul_pos_left (hlogRr ▸ Real.log_pos (by linarith)) hlogR_pos.le
      have hP : Psum ≤ 9 * Real.log (1 / y) + 6 := by
        refine (sum_prime_inv_Ioc_le h2 (div_le_self (by linarith)
          (by exact_mod_cast hr1))).trans ?_
        have h1y : Real.log R / (y * Real.log R) = 1 / y := by
          field_simp [hlogR_pos.ne', hy_pos.ne']
        rw [hlogRr, h1y]
      let t : ℝ := (K : ℝ) * y
      have ht_pos : 0 < t := mul_pos hKp hy_pos
      have ht_le : t ≤ 1 := by
        have := (lt_div_iff₀ hKp).mp h1; dsimp only [t]; linarith
      have hlog_split : Real.log (1 / y) = Real.log K + Real.log (1 / t) := by
        rw [← Real.log_mul hKp.ne' (one_div_pos.mpr ht_pos).ne']
        congr 1; dsimp only [t]; field_simp [hKp.ne', hy_pos.ne']
      have ht2_log : t ^ 2 * Real.log (1 / t) ≤ 1 := by
        have hlt : Real.log (1 / t) ≤ 1 / t :=
          (Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)).trans (by linarith)
        calc t ^ 2 * Real.log (1 / t) ≤ t ^ 2 * (1 / t) :=
              mul_le_mul_of_nonneg_left hlt (sq_nonneg t)
          _ = t := by field_simp [ht_pos.ne']
          _ ≤ 1 := ht_le
      have hy_t : y ^ 2 = t ^ 2 / (K : ℝ) ^ 2 := by
        dsimp only [t]; field_simp [hKp.ne']
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith
      calc y ^ 2 * Psum ≤ y ^ 2 * (9 * Real.log (1 / y) + 6) :=
            mul_le_mul_of_nonneg_left hP (sq_nonneg y)
        _ = (t ^ 2 * (9 * Real.log K + 6) + 9 * (t ^ 2 * Real.log (1 / t))) / (K : ℝ) ^ 2 := by
            rw [hy_t, hlog_split]; ring
        _ ≤ (9 * Real.log K + 16) / (K : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by
              have hA := mul_le_mul_of_nonneg_right ht2_le (show 0 ≤ 9 * Real.log K + 6 by linarith)
              linarith [hA, ht2_log]) hK2_nn
    · push Not at h2
      have hy_small : y ≤ 1 / Real.log R := by
        have hlr : y * Real.log R ≤ Real.log 2 := by
          rw [← hlogRr]; exact Real.log_le_log (div_pos (by linarith) hrp) h2.le
        rw [le_div_iff₀ hlogR_pos]; linarith [Real.log_two_lt_d9]
      have hy_K2 : y ≤ 1 / (4 * (K : ℝ) ^ 2) :=
        hy_small.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
      have hP_le : Psum ≤ 16 * Real.log R := sum_prime_inv_le_sixteen_log hR4 _
      have h16log : (1 / Real.log R) * (16 * Real.log R) = 16 := by
        rw [mul_comm (16 : ℝ), ← mul_assoc, one_div_mul_cancel hlogR_pos.ne', one_mul]
      have hyP : y * Psum ≤ 16 := h16log ▸
        mul_le_mul hy_small hP_le hP_nn (one_div_nonneg.mpr hlogR_pos.le)
      calc y ^ 2 * Psum = y * (y * Psum) := by ring
        _ ≤ (1 / (4 * (K : ℝ) ^ 2)) * 16 :=
            mul_le_mul hy_K2 hyP (mul_nonneg hy_nn hP_nn)
              (one_div_nonneg.mpr (mul_nonneg (by norm_num) hK2_nn))
        _ = 4 / (K : ℝ) ^ 2 := by ring
        _ ≤ (9 * Real.log K + 16) / (K : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) hK2_nn

lemma second_prime_sum_bound {K M Z₀ : ℕ} (hK : 2 ≤ K) (hM : 2 ≤ M) (hZ₀ : 64 * K ^ 4 ≤ Z₀)
    (hprime : ∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M) :
    ∃ R₁ : ℝ, 4 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      ∑ r ∈ sieveSupp M R, ((etaLog R r) ^ 2 / selbergF K r) *
          (∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ R / (r : ℝ) < (p : ℝ)), (1 : ℝ) / p) ≤
        (500 * Real.log K + 900) *
          (∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r) := by
  -- Use a simple arithmetic-geometric bound `∑_{m ≥ 0} (m + 1) / 4^m ≤ 2`:
  -- In fact for ANY `y ∈ (0, 1]`, `y ^ 2 * Real.log (1 / y) ≤ y` (since `log(1/y) ≤ 1/y`!),
  -- even sharper: `y ^ (3/2) * Real.log (1 / y) ≤ 2`!
  -- On `0 < y ≤ 1 / K`: set `t = K * y ∈ (0, 1]`, then
  -- `y^2 * (9 * log(1 / y) + 6) = (1 / K^2) * [ t^2 * (9 * log K + 6) + 9 * t^2 * log(1 / t) ]`
  -- and `t^2 * log(1 / t) ≤ t * 1 ≤ 1`!! ZERO DYADIC STRIPS!! ONE SINGLE LINE!!
  set α : ℝ := (Nat.totient M : ℝ) / M
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))
  obtain ⟨CJ, hCJ, hJ_lb⟩ := selbergJ_lower hK hM hZ₀ hprime
  obtain ⟨CT, hCT, hT_ap⟩ := coprimeDivSum_approx hM K (by omega)
  let cJ : ℝ := (1 / 6 : ℝ) * α ^ K / ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2)
  have hcJ_pos : 0 < cJ := by positivity
  let cT : ℝ := α ^ K / (K.factorial : ℝ)
  -- Pick `R₁` so `log R₁` makes error terms tiny compared to `(log R)^K` and `log R ≥ 2 K`
  let L₁ : ℝ := max (4 * (K : ℝ) ^ 2 + 4)
    (max (4 * (CJ + 1) * 2 ^ K / cJ) (4 * (CT + 1) * 2 ^ K / cT))
  refine ⟨max 4 (Real.exp L₁), le_max_left _ _, fun R hR => ?_⟩
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hR
  have hlogR_ge : L₁ ≤ Real.log R := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hR)
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hK2_ge : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    nlinarith
  have hlogR_ge1 : 1 ≤ Real.log R := by
    have : 4 ≤ L₁ := (show (4 : ℝ) ≤ 4 * (K : ℝ) ^ 2 + 4 by linarith [sq_nonneg (K : ℝ)]).trans (le_max_left _ _)
    linarith
  have h1log : (1 + Real.log R) ^ (K - 1) ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) := by
    calc (1 + Real.log R) ^ (K - 1)
        ≤ (2 * Real.log R) ^ (K - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = (2 : ℝ) ^ (K - 1) * (Real.log R) ^ (K - 1) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1)) (by positivity)
  let J := ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r
  have hJ_34 : (3 / 4 : ℝ) * cJ * (Real.log R) ^ K ≤ J := by
    have hlb := hJ_lb R hR4
    have herr : CJ * (1 + Real.log R) ^ (K - 1) ≤ (1 / 4 : ℝ) * cJ * (Real.log R) ^ K := by
      have hL' : 4 * (CJ + 1) * 2 ^ K ≤ cJ * Real.log R := (mul_comm (Real.log R) cJ) ▸
        (div_le_iff₀ hcJ_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hlogR_ge)
      have hpk : (Real.log R) ^ K = Real.log R * (Real.log R) ^ (K - 1) := by
        conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
      calc CJ * (1 + Real.log R) ^ (K - 1)
          ≤ (CJ * 2 ^ K) * (Real.log R) ^ (K - 1) := by
            have := mul_le_mul_of_nonneg_left h1log hCJ; linarith
        _ ≤ ((1 / 4 : ℝ) * cJ * Real.log R) * (Real.log R) ^ (K - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlogR_pos.le _)
            have h1' : 4 * (CJ * 2 ^ K) ≤ 4 * (CJ + 1) * 2 ^ K := by
              rw [show 4 * (CJ + 1) * (2 : ℝ) ^ K = 4 * (CJ * 2 ^ K) + 4 * 2 ^ K by ring]
              linarith [show (0 : ℝ) ≤ 2 ^ K by positivity]
            linarith [h1'.trans hL']
        _ = (1 / 4 : ℝ) * cJ * (Real.log R) ^ K := by rw [hpk]; ring
    have heq : (1 / 6 : ℝ) * α ^ K * (Real.log R) ^ K /
        ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2) = cJ * (Real.log R) ^ K := by
      dsimp only [cJ]; ring
    linarith
  have hJ_half : (1 / 2 : ℝ) * cJ * (Real.log R) ^ K ≤ J :=
    (mul_le_mul_of_nonneg_right (by linarith [hcJ_pos]) (by positivity)).trans hJ_34
  have hJ_nn : 0 ≤ J := le_trans (by positivity) hJ_half
  have hH_ub : selbergH K M R ≤ 24 * ((K : ℝ) + 1) ^ 2 * J := by
    have h1 := (selbergH_bounds hK hZ₀ hprime (by linarith : (1 : ℝ) ≤ R)).2
    have h2 := (abs_le.mp (hT_ap R (by linarith))).2
    have hcT_pos : 0 < cT := by positivity
    have herr : CT * (1 + Real.log R) ^ (K - 1) ≤ (1 / 2 : ℝ) * cT * (Real.log R) ^ K := by
      have hL : 4 * (CT + 1) * 2 ^ K / cT ≤ Real.log R :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hlogR_ge
      have hL' : 4 * (CT + 1) * 2 ^ K ≤ cT * Real.log R := (mul_comm (Real.log R) cT) ▸ (div_le_iff₀ hcT_pos).mp hL
      have hpk : (Real.log R) ^ K = Real.log R * (Real.log R) ^ (K - 1) := by
        conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
      calc CT * (1 + Real.log R) ^ (K - 1)
          ≤ (CT * 2 ^ K) * (Real.log R) ^ (K - 1) := by
            have := mul_le_mul_of_nonneg_left h1log hCT; linarith
        _ ≤ ((1 / 2 : ℝ) * cT * Real.log R) * (Real.log R) ^ (K - 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h1' : 4 * (CT * 2 ^ K) ≤ 4 * (CT + 1) * 2 ^ K := by
              rw [show 4 * (CT + 1) * (2 : ℝ) ^ K = 4 * (CT * 2 ^ K) + 4 * 2 ^ K by ring]
              linarith [show (0 : ℝ) ≤ 2 ^ K by positivity]
            have h2' : 0 ≤ cT * Real.log R := mul_nonneg hcT_pos.le hlogR_pos.le
            linarith [h1'.trans hL', h2']
        _ = (1 / 2 : ℝ) * cT * (Real.log R) ^ K := by rw [hpk]; ring
    have hT_le : coprimeDivSum M K R ≤ (3 / 2 : ℝ) * cT * (Real.log R) ^ K := by
      have : α ^ K * (Real.log R) ^ K / K.factorial = cT * (Real.log R) ^ K := by
        dsimp only [cT]; ring
      linarith
    have hcTcJ : cT = 6 * ((K : ℝ) + 1) ^ 2 * cJ := by
      dsimp only [cT, cJ]
      have h1' : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hkf : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
      field_simp [h1', hkf]
    calc selbergH K M R ≤ 3 * cT * (Real.log R) ^ K := by linarith
      _ = 24 * ((K : ℝ) + 1) ^ 2 * ((3 / 4 : ℝ) * cJ * (Real.log R) ^ K) := by rw [hcTcJ]; ring
      _ ≤ 24 * ((K : ℝ) + 1) ^ 2 * J := mul_le_mul_of_nonneg_left hJ_34 (by positivity)
  let Psum : ℕ → ℝ := fun r =>
    ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ R / (r : ℝ) < (p : ℝ)), (1 : ℝ) / p
  have hlogR_K : 4 * (K : ℝ) ^ 2 + 4 ≤ Real.log R := (le_max_left _ _).trans hlogR_ge
  have h2K_prime : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M := fun p hpp hp =>
    hprime p hpp (hp.trans (by
      have : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K (by omega)
      nlinarith))
  have hpoint : ∀ r ∈ sieveSupp M R, ((etaLog R r) ^ 2 / selbergF K r) * Psum r ≤
      (9 * Real.log K + 6) * ((etaLog R r) ^ 2 / selbergF K r) +
        ((9 * Real.log K + 16) / (K : ℝ) ^ 2) * (1 / selbergF K r) := fun r hr =>
    second_prime_pointwise hK hR4 hlogR_K (mem_Icc.mp (mem_filter.mp hr).1).1
      ((show (r : ℝ) ≤ ⌊R⌋₊ by exact_mod_cast (mem_Icc.mp (mem_filter.mp hr).1).2).trans
        (Nat.floor_le (by linarith)))
      (lt_of_lt_of_le zero_lt_one (selbergF_pos (by omega) h2K_prime (mem_filter.mp hr).2.2))
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hratio_K : ((K : ℝ) + 1) ^ 2 / (K : ℝ) ^ 2 ≤ 9 / 4 := by
    have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc ∑ r ∈ sieveSupp M R, ((etaLog R r) ^ 2 / selbergF K r) * Psum r
      ≤ (9 * Real.log K + 6) * J + ((9 * Real.log K + 16) / (K : ℝ) ^ 2) * selbergH K M R := by
        refine (sum_le_sum hpoint).trans (le_of_eq ?_)
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ ≤ (9 * Real.log K + 6) * J +
          ((9 * Real.log K + 16) / (K : ℝ) ^ 2) * (24 * ((K : ℝ) + 1) ^ 2 * J) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hH_ub (div_nonneg (by linarith [hlogK_nn]) (sq_nonneg _))) _
    _ = (9 * Real.log K + 6 + 24 * (9 * Real.log K + 16) * (((K : ℝ) + 1) ^ 2 / (K : ℝ) ^ 2)) * J := by
        ring
    _ ≤ (9 * Real.log K + 6 + 24 * (9 * Real.log K + 16) * (9 / 4)) * J :=
        mul_le_mul_of_nonneg_right (by
          have := mul_le_mul_of_nonneg_left hratio_K
            (show 0 ≤ 24 * (9 * Real.log K + 16) by linarith [hlogK_nn])
          linarith) hJ_nn
    _ ≤ (500 * Real.log K + 900) * J := mul_le_mul_of_nonneg_right (by linarith) hJ_nn

/-- First-sum bound:
`(1 / (log R)^2) * ∑_{p ≤ R, p ∤ M} ((log p)^2 / p) * selbergH K M (R / p) ≤ 3300 * J(R)` for large `R`. -/
lemma first_prime_sum_bound {K M Z₀ : ℕ} (hK : 2 ≤ K) (hM : 2 ≤ M) (hZ₀ : 64 * K ^ 4 ≤ Z₀)
    (hprime : ∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M) :
    ∃ R₁ : ℝ, 4 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      (1 / (Real.log R) ^ 2) *
        ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M),
          ((Real.log p) ^ 2 / (p : ℝ)) * selbergH K M (R / p) ≤
        3300 * (∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r) := by
  set α : ℝ := (Nat.totient M : ℝ) / M
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))
  obtain ⟨CJ, hCJ, hJ_lb⟩ := selbergJ_lower hK hM hZ₀ hprime
  obtain ⟨CT, hCT, hT_ap⟩ := coprimeDivSum_approx hM K (by omega)
  let cJ : ℝ := (1 / 6 : ℝ) * α ^ K / ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2)
  have hcJ_pos : 0 < cJ := by positivity
  let cT : ℝ := α ^ K / (K.factorial : ℝ)
  let L₁ : ℝ := max 4 (max (4 * (CJ + 1) * 2 ^ K / cJ) (48 * (CT + 1) * 2 ^ K / cJ))
  refine ⟨max 4 (Real.exp L₁), le_max_left _ _, fun R hR => ?_⟩
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hR
  have hlogR_ge : L₁ ≤ Real.log R := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hR)
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogR_ge1 : 1 ≤ Real.log R := by
    have : (4 : ℝ) ≤ L₁ := le_max_left _ _; linarith
  have h1log : (1 + Real.log R) ^ (K - 1) ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) := by
    calc (1 + Real.log R) ^ (K - 1)
        ≤ (2 * Real.log R) ^ (K - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = (2 : ℝ) ^ (K - 1) * (Real.log R) ^ (K - 1) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1)) (by positivity)
  let J := ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r
  have hJ_half : (1 / 2 : ℝ) * cJ * (Real.log R) ^ K ≤ J := by
    have hlb := hJ_lb R hR4
    have hL' : 4 * (CJ + 1) * 2 ^ K ≤ cJ * Real.log R := (mul_comm (Real.log R) cJ) ▸
      (div_le_iff₀ hcJ_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hlogR_ge)
    have hpk : (Real.log R) ^ K = Real.log R * (Real.log R) ^ (K - 1) := by
      conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
    have herr : CJ * (1 + Real.log R) ^ (K - 1) ≤ (1 / 2 : ℝ) * cJ * (Real.log R) ^ K := by
      calc CJ * (1 + Real.log R) ^ (K - 1)
          ≤ (CJ * 2 ^ K) * (Real.log R) ^ (K - 1) := by
            have := mul_le_mul_of_nonneg_left h1log hCJ; linarith
        _ ≤ ((1 / 2 : ℝ) * cJ * Real.log R) * (Real.log R) ^ (K - 1) :=
            mul_le_mul_of_nonneg_right (by
              have h1' : 4 * (CJ * 2 ^ K) ≤ 4 * (CJ + 1) * 2 ^ K := by
                rw [show 4 * (CJ + 1) * (2 : ℝ) ^ K = 4 * (CJ * 2 ^ K) + 4 * 2 ^ K by ring]
                linarith [show (0 : ℝ) ≤ 2 ^ K by positivity]
              have h2' : 0 ≤ cJ * Real.log R := mul_nonneg hcJ_pos.le hlogR_pos.le
              linarith [h1'.trans hL', h2'])
              (by positivity)
        _ = (1 / 2 : ℝ) * cJ * (Real.log R) ^ K := by rw [hpk]; ring
    have heq : (1 / 6 : ℝ) * α ^ K * (Real.log R) ^ K /
        ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2) = cJ * (Real.log R) ^ K := by
      dsimp only [cJ]; ring
    linarith
  have hterm : ∀ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M),
      selbergH K M (R / p) ≤
        2 * cT * (Real.log R) ^ K * (1 - Real.log p / Real.log R) ^ K +
          2 * CT * (1 + Real.log R) ^ (K - 1) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpp, _⟩
    have hpR : (p : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hpI).2
    have hpp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have hRp1 : 1 ≤ R / p := (one_le_div hpp_pos).mpr hpR
    have hRp_le : R / p ≤ R := div_le_self (by linarith) (by exact_mod_cast hpp.one_le)
    have hH := (selbergH_bounds hK hZ₀ hprime hRp1).2
    have hT := (abs_le.mp (hT_ap (R / p) hRp1)).2
    have hlogRp : Real.log (R / p) = Real.log R * (1 - Real.log p / Real.log R) := by
      rw [Real.log_div (by linarith) hpp_pos.ne']; field_simp [hlogR_pos.ne']
    have hmain_eq : α ^ K * (Real.log (R / p)) ^ K / K.factorial =
        cT * (Real.log R) ^ K * (1 - Real.log p / Real.log R) ^ K := by
      rw [hlogRp, mul_pow]; dsimp only [cT]; ring
    have herr_le : (1 + Real.log (R / p)) ^ (K - 1) ≤ (1 + Real.log R) ^ (K - 1) :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hRp1])
        (by linarith [Real.log_le_log (by linarith) hRp_le]) _
    have := mul_le_mul_of_nonneg_left herr_le hCT
    linarith
  have hsum_log2 : ∑ p ∈ (Icc 1 ⌊R⌋₊).filter Nat.Prime, (Real.log p) ^ 2 / (p : ℝ) ≤
      3 * (Real.log R) ^ 2 := by
    calc ∑ p ∈ (Icc 1 ⌊R⌋₊).filter Nat.Prime, (Real.log p) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ (Icc 1 ⌊R⌋₊).filter Nat.Prime, Real.log R * (Real.log p / (p : ℝ)) := by
          apply sum_le_sum; intro p hp
          rcases mem_filter.mp hp with ⟨hpI, hpp⟩
          have hpR : (p : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hpI).2
          have hlp : Real.log p ≤ Real.log R := Real.log_le_log (Nat.cast_pos.mpr hpp.pos) hpR
          have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
          rw [sq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hlp (by positivity)
      _ = Real.log R * ∑ p ∈ (Icc 1 ⌊R⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) := by
          rw [← mul_sum]
      _ ≤ Real.log R * (3 * Real.log R) :=
          mul_le_mul_of_nonneg_left (sum_prime_log_div_le_real (by linarith)) hlogR_pos.le
      _ = 3 * (Real.log R) ^ 2 := by ring
  set Pset := (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M)
  have hPsub : Pset ⊆ (Icc 1 ⌊R⌋₊).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hpart1 : (1 / (Real.log R) ^ 2) * (2 * cT * (Real.log R) ^ K) *
        ∑ p ∈ Pset, ((Real.log p) ^ 2 / (p : ℝ)) * (1 - Real.log p / Real.log R) ^ K ≤
      3240 * J := by
    have hsp : ∑ p ∈ Pset, ((Real.log p) ^ 2 / (p : ℝ)) * (1 - Real.log p / Real.log R) ^ K ≤
        135 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2 := by
      refine (sum_le_sum_of_subset_of_nonneg hPsub fun p hp _ => ?_).trans
        (sum_prime_log_sq_pow_le hK (by linarith))
      rcases mem_filter.mp hp with ⟨hpI, hpp⟩
      have hpR : (p : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hpI).2
      have h1 : Real.log p / Real.log R ≤ 1 :=
        (div_le_one hlogR_pos).mpr (Real.log_le_log (Nat.cast_pos.mpr hpp.pos) hpR)
      exact mul_nonneg (by positivity) (pow_nonneg (by linarith) K)
    have hcTcJ : cT = 6 * ((K : ℝ) + 1) ^ 2 * cJ := by
      dsimp only [cT, cJ]
      have h1' : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hkf : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
      field_simp [h1', hkf]
    calc (1 / (Real.log R) ^ 2) * (2 * cT * (Real.log R) ^ K) *
          ∑ p ∈ Pset, ((Real.log p) ^ 2 / (p : ℝ)) * (1 - Real.log p / Real.log R) ^ K
        ≤ (1 / (Real.log R) ^ 2) * (2 * cT * (Real.log R) ^ K) *
            (135 * (Real.log R) ^ 2 / ((K : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsp (by positivity)
      _ = 3240 * ((1 / 2 : ℝ) * cJ * (Real.log R) ^ K) := by
          have h1' : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          have hl2 : (Real.log R) ^ 2 ≠ 0 := pow_ne_zero 2 hlogR_pos.ne'
          rw [hcTcJ]; field_simp [hl2, h1']; ring
      _ ≤ 3240 * J := mul_le_mul_of_nonneg_left hJ_half (by norm_num)
  have hpart2 : (1 / (Real.log R) ^ 2) * (2 * CT * (1 + Real.log R) ^ (K - 1)) *
        ∑ p ∈ Pset, (Real.log p) ^ 2 / (p : ℝ) ≤ 60 * J := by
    have hsp : ∑ p ∈ Pset, (Real.log p) ^ 2 / (p : ℝ) ≤ 3 * (Real.log R) ^ 2 :=
      (sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity).trans hsum_log2
    have hL' : 48 * (CT + 1) * 2 ^ K ≤ cJ * Real.log R := (mul_comm (Real.log R) cJ) ▸
      (div_le_iff₀ hcJ_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hlogR_ge)
    have hpk : (Real.log R) ^ K = Real.log R * (Real.log R) ^ (K - 1) := by
      conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
    calc (1 / (Real.log R) ^ 2) * (2 * CT * (1 + Real.log R) ^ (K - 1)) *
          ∑ p ∈ Pset, (Real.log p) ^ 2 / (p : ℝ)
        ≤ (1 / (Real.log R) ^ 2) * (2 * CT * (1 + Real.log R) ^ (K - 1)) *
            (3 * (Real.log R) ^ 2) := mul_le_mul_of_nonneg_left hsp (by positivity)
      _ = 6 * (CT * (1 + Real.log R) ^ (K - 1)) := by
          have hl2 : (Real.log R) ^ 2 ≠ 0 := pow_ne_zero 2 hlogR_pos.ne'
          field_simp [hl2]; ring
      _ ≤ 6 * ((CT * 2 ^ K) * (Real.log R) ^ (K - 1)) := by
          have := mul_le_mul_of_nonneg_left h1log hCT; linarith
      _ ≤ 60 * ((1 / 2 : ℝ) * cJ * (Real.log R) ^ K) := by
          rw [hpk]
          have : 6 * (CT * 2 ^ K) ≤ 30 * (cJ * Real.log R) := by
            have h1' : 48 * (CT * 2 ^ K) ≤ 48 * (CT + 1) * 2 ^ K := by
              rw [show 48 * (CT + 1) * (2 : ℝ) ^ K = 48 * (CT * 2 ^ K) + 48 * 2 ^ K by ring]
              linarith [show (0 : ℝ) ≤ 2 ^ K by positivity]
            have h2' : 0 ≤ cJ * Real.log R := mul_nonneg hcJ_pos.le hlogR_pos.le
            linarith [h1'.trans hL', h2']
          have hp_nn : 0 ≤ (Real.log R) ^ (K - 1) := by positivity
          nlinarith
      _ ≤ 60 * J := mul_le_mul_of_nonneg_left hJ_half (by norm_num)
  calc (1 / (Real.log R) ^ 2) * ∑ p ∈ Pset, ((Real.log p) ^ 2 / (p : ℝ)) * selbergH K M (R / p)
      ≤ (1 / (Real.log R) ^ 2) * ∑ p ∈ Pset, ((Real.log p) ^ 2 / (p : ℝ)) *
          (2 * cT * (Real.log R) ^ K * (1 - Real.log p / Real.log R) ^ K +
            2 * CT * (1 + Real.log R) ^ (K - 1)) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hterm p hp) (by positivity))
          (by positivity)
    _ = (1 / (Real.log R) ^ 2) * (2 * cT * (Real.log R) ^ K) *
          (∑ p ∈ Pset, ((Real.log p) ^ 2 / (p : ℝ)) * (1 - Real.log p / Real.log R) ^ K) +
        (1 / (Real.log R) ^ 2) * (2 * CT * (1 + Real.log R) ^ (K - 1)) *
          (∑ p ∈ Pset, (Real.log p) ^ 2 / (p : ℝ)) := by
        simp_rw [mul_add, sum_add_distrib, mul_add, mul_sum]
        congr 1 <;> (apply sum_congr rfl; intro p _; ring)
    _ ≤ 3240 * J + 60 * J := add_le_add hpart1 hpart2
    _ = 3300 * J := by ring


/-- Weighted Selberg moment evaluator on `[1, X]`:
for any `M' ≥ 1`, `R ≥ 2`, `η` with `|η| ≤ 1`, and `q ≥ 1` coprime to every `d ∈ sieveSupp M' R`,
with a single residue class `r₀ < q` (or `q = 1, r₀ = 0`), the `q`-restricted quadratic moment
deviates from `(X / q) * ∑_{r ∈ sieveSupp M' R} (η r)^2 / selbergF K r` by at most `R ^ 4`. -/
lemma selberg_moment_approx {K M' X q r₀ : ℕ} (hK : 1 ≤ K)
    (hprime : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M')
    (A B : Fin K → ℕ)
    (hA_prime : ∀ p : ℕ, p.Prime → ¬ p ∣ M' →
      (∀ k, ¬ p ∣ A k) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ ((A i : ℤ) * B j - (A j : ℤ) * B i))
    (hq : 0 < q) (hr₀ : r₀ < q) (hq_cop : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ M' ∨ (⌊R⌋₊ < p))
    {η : ℕ → ℝ} (hη : ∀ r, |η r| ≤ 1) (hR : 1 ≤ R) :
    |(∑ n ∈ (Icc 1 X).filter (fun n => n % q = r₀),
        (∑ d ∈ (sieveSupp M' R).filter (fun d => d ∣ ∏ k : Fin K, (A k * n + B k)),
          selbergLam K M' R η d) ^ 2) -
      ((X : ℝ) / q) * ∑ r ∈ sieveSupp M' R, (η r) ^ 2 / selbergF K r| ≤ R ^ 4 := by
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A k * n + B k)
  have hg_mod : ∀ (p t₁ t₂ : ℕ), t₁ ≡ t₂ [MOD p] → (p ∣ g t₁ ↔ p ∣ g t₂) := by
    intro p t₁ t₂ ht
    have h1 : g t₁ ≡ g t₂ [MOD p] := by
      dsimp only [g]
      have haux : ∀ s : Finset (Fin K), (∏ k ∈ s, (A k * t₁ + B k)) ≡
          (∏ k ∈ s, (A k * t₂ + B k)) [MOD p] := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [Nat.ModEq]
        | insert k s hks ih =>
          rw [prod_insert hks, prod_insert hks]
          exact ((ht.mul_left (A k)).add_right (B k)).mul ih
      exact haux univ
    exact ⟨fun h => Nat.dvd_of_mod_eq_zero (h1.symm.trans h.modEq_zero_nat),
      fun h => Nat.dvd_of_mod_eq_zero (h1.trans h.modEq_zero_nat)⟩
  set D := sieveSupp M' R
  set lam := selbergLam K M' R η
  -- Expand square and exchange sums
  have hexpand : ∑ n ∈ (Icc 1 X).filter (fun n => n % q = r₀),
        (∑ d ∈ D.filter (fun d => d ∣ g n), lam d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Icc 1 X).filter (fun n => n % q = r₀ ∧ Nat.lcm d₁ d₂ ∣ g n)).card : ℝ) := by
    have h1 : ∀ n : ℕ, (∑ d ∈ D.filter (fun d => d ∣ g n), lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if Nat.lcm d₁ d₂ ∣ g n then lam d₁ * lam d₂ else 0 := by
      intro n
      rw [sq, sum_filter, sum_mul]
      apply sum_congr rfl; intro d₁ _
      rw [mul_sum]
      apply sum_congr rfl; intro d₂ _
      by_cases h1 : d₁ ∣ g n <;> by_cases h2 : d₂ ∣ g n
      · have hl : Nat.lcm d₁ d₂ ∣ g n := Nat.lcm_dvd h1 h2; simp [h1, h2, hl]
      · have hl : ¬ Nat.lcm d₁ d₂ ∣ g n := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h); simp [h1, h2, hl]
      · have hl : ¬ Nat.lcm d₁ d₂ ∣ g n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h); simp [h1, h2, hl]
      · have hl : ¬ Nat.lcm d₁ d₂ ∣ g n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h); simp [h1, h2, hl]
    simp_rw [h1]
    rw [sum_comm]; apply sum_congr rfl; intro d₁ _
    rw [sum_comm]; apply sum_congr rfl; intro d₂ _
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hexpand, ← selberg_diag hK hprime η, mul_sum, ← sum_sub_distrib]
  have hinner_sub : ∀ d₁ ∈ D,
      (∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Icc 1 X).filter (fun n => n % q = r₀ ∧ Nat.lcm d₁ d₂ ∣ g n)).card : ℝ)) -
      ((X : ℝ) / q) * (∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (omegaPow K (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))) =
      ∑ d₂ ∈ D, (lam d₁ * lam d₂ *
        (((Icc 1 X).filter (fun n => n % q = r₀ ∧ Nat.lcm d₁ d₂ ∣ g n)).card : ℝ) -
        ((X : ℝ) / q) * (lam d₁ * lam d₂ *
          (omegaPow K (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)))) := fun d₁ _ => by
    rw [mul_sum, ← sum_sub_distrib]
  rw [sum_congr rfl hinner_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      |lam d₁ * lam d₂ *
          (((Icc 1 X).filter (fun n => n % q = r₀ ∧ Nat.lcm d₁ d₂ ∣ g n)).card : ℝ) -
        ((X : ℝ) / q) * (lam d₁ * lam d₂ *
          (omegaPow K (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)))| ≤
        (|lam d₁| * omegaPow K d₁) * (|lam d₂| * omegaPow K d₂) := by
    intro d₁ hd₁ d₂ hd₂
    set l := Nat.lcm d₁ d₂
    have h1 := mem_filter.mp hd₁
    have h2 := mem_filter.mp hd₂
    have hl_pos : 0 < l := Nat.lcm_pos (mem_Icc.mp h1.1).1 (mem_Icc.mp h2.1).1
    have hl_sq : Squarefree l := by
      refine Nat.squarefree_iff_prime_squarefree.mpr fun p hpp hp2 => ?_
      have hpl : p ∣ l := (dvd_mul_left p p).trans hp2
      have hpd : p ∣ d₁ ∨ p ∣ d₂ := hpp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd_mul d₁ d₂))
      have hv : l.factorization p ≤ 1 := by
        rw [Nat.factorization_lcm (Nat.pos_iff_ne_zero.mp (mem_Icc.mp h1.1).1) (Nat.pos_iff_ne_zero.mp (mem_Icc.mp h2.1).1), Finsupp.sup_apply]
        have hv1 : d₁.factorization p ≤ 1 := by
          by_contra hc; push Not at hc
          exact hpp.not_isUnit (h1.2.1 p (by simpa [sq] using
            (pow_dvd_pow p (show 2 ≤ _ by omega)).trans (Nat.ordProj_dvd d₁ p)))
        have hv2 : d₂.factorization p ≤ 1 := by
          by_contra hc; push Not at hc
          exact hpp.not_isUnit (h2.2.1 p (by simpa [sq] using
            (pow_dvd_pow p (show 2 ≤ _ by omega)).trans (Nat.ordProj_dvd d₂ p)))
        omega
      have hv2 : 2 ≤ l.factorization p :=
        (hpp.pow_dvd_iff_le_factorization hl_pos.ne').mp (by simpa [sq] using hp2)
      omega
    have hl_cop_M : Nat.Coprime l M' := Nat.coprime_of_dvd' fun p hpp hpl hpM => by
      rcases hpp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd_mul d₁ d₂)) with h | h
      · exact h1.2.2.gcd_eq_one ▸ Nat.dvd_gcd h hpM
      · exact h2.2.2.gcd_eq_one ▸ Nat.dvd_gcd h hpM
    have hql_cop : Nat.Coprime q l := by
      refine Nat.coprime_of_dvd' fun p hpp hpq hpl => ?_
      rcases hq_cop p hpp hpq with hpM | hpR
      · exact hl_cop_M.gcd_eq_one ▸ Nat.dvd_gcd hpl hpM
      · rcases hpp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd_mul d₁ d₂)) with hpd₁ | hpd₂
        · have := (Nat.le_of_dvd (mem_Icc.mp h1.1).1 hpd₁).trans (mem_Icc.mp h1.1).2; omega
        · have := (Nat.le_of_dvd (mem_Icc.mp h2.1).1 hpd₂).trans (mem_Icc.mp h2.1).2; omega
    -- Count residues mod `q * l`
    let Sl := (range l).filter (fun t => l ∣ g t)
    have hSl_card : Sl.card = K ^ l.primeFactors.card := by
      refine card_mod_dvd_prod_linear A B hg_mod hl_sq fun p hp => ?_
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hpM : ¬ p ∣ M' := fun hd => hpp.not_dvd_one
        (hl_cop_M.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 hd)
      exact card_prime_roots_linear hpp A B (hA_prime p hpp hpM).1 (hA_prime p hpp hpM).2
    let Sql := (range (q * l)).filter (fun t => t % q = r₀ ∧ t % l ∈ Sl)
    have hSql_card : Sql.card = Sl.card := by
      refine card_bij (fun t _ => t % l) (fun t ht => (mem_filter.mp ht).2.2) ?_ ?_
      · intro t₁ ht₁ t₂ ht₂ heq
        have hm : t₁ ≡ t₂ [MOD q * l] := (Nat.modEq_and_modEq_iff_modEq_mul hql_cop).mp
          ⟨(mem_filter.mp ht₁).2.1.trans (mem_filter.mp ht₂).2.1.symm, heq⟩
        have hlt₁ := mem_range.mp (mem_filter.mp ht₁).1
        have hlt₂ := mem_range.mp (mem_filter.mp ht₂).1
        have hmeq : t₁ % (q * l) = t₂ % (q * l) := hm
        rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmeq
      · intro rl hrl
        let sol := Nat.chineseRemainder hql_cop r₀ rl
        set t := sol.val % (q * l)
        have htl : t < q * l := Nat.mod_lt _ (mul_pos hq hl_pos)
        have htq : t % q = r₀ := by
          have hm : t ≡ r₀ [MOD q] :=
            ((Nat.mod_modEq sol.val (q * l)).of_dvd (dvd_mul_right q l)).trans sol.property.1
          have hmeq : t % q = r₀ % q := hm
          rwa [Nat.mod_eq_of_lt hr₀] at hmeq
        have htrl : t % l = rl := by
          have hm : t ≡ rl [MOD l] :=
            ((Nat.mod_modEq sol.val (q * l)).of_dvd (dvd_mul_left l q)).trans sol.property.2
          have hmeq : t % l = rl % l := hm
          rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hrl).1)] at hmeq
        exact ⟨t, mem_filter.mpr ⟨mem_range.mpr htl, htq, htrl ▸ hrl⟩, htrl⟩
    have hfilter_eq : (Icc 1 X).filter (fun n => n % q = r₀ ∧ l ∣ g n) =
        (Icc 1 X).filter (fun n => n % (q * l) ∈ Sql) := by
      ext n
      have hnq : (n % (q * l)) % q = n % q := Nat.mod_mul_right_mod n q l
      have hnl : (n % (q * l)) % l = n % l := by rw [mul_comm]; exact Nat.mod_mul_right_mod n l q
      have hlg : l ∣ g n ↔ l ∣ g (n % l) := by
        have hpc : (l.primeFactors : Set ℕ).Pairwise fun p₁ p₂ => Nat.Coprime p₁ p₂ :=
          fun p₁ hp₁ p₂ hp₂ hne => (Nat.mem_primeFactors.mp hp₁).1.coprime_iff_not_dvd.mpr fun h =>
            hne (((Nat.mem_primeFactors.mp hp₂).1.dvd_iff_eq
              (Nat.mem_primeFactors.mp hp₁).1.ne_one).mp h).symm
        constructor <;> intro hd
        · have hpd := prod_dvd_of_nat_coprime l.primeFactors (fun p => p) hpc fun p hp =>
            (hg_mod p n (n % l) ((Nat.mod_modEq n l).symm.of_dvd (Nat.mem_primeFactors.mp hp).2.1)).mp
              ((Nat.mem_primeFactors.mp hp).2.1.trans hd)
          rwa [Nat.prod_primeFactors_of_squarefree hl_sq] at hpd
        · have hpd := prod_dvd_of_nat_coprime l.primeFactors (fun p => p) hpc fun p hp =>
            (hg_mod p n (n % l) ((Nat.mod_modEq n l).symm.of_dvd (Nat.mem_primeFactors.mp hp).2.1)).mpr
              ((Nat.mem_primeFactors.mp hp).2.1.trans hd)
          rwa [Nat.prod_primeFactors_of_squarefree hl_sq] at hpd
      simp only [mem_filter, Sql, Sl, mem_range, Nat.mod_lt _ (mul_pos hq hl_pos),
        Nat.mod_lt _ hl_pos, hnq, hnl, hlg, true_and]
    have hcnt := card_Icc_mod_in_approx (X := X) (mul_pos hq hl_pos) Sql (filter_subset _ _)
    rw [← hfilter_eq, hSql_card, hSl_card] at hcnt
    have hcnt' : |(((Icc 1 X).filter (fun n => n % q = r₀ ∧ l ∣ g n)).card : ℝ) -
        ((X : ℝ) / q) * (omegaPow K l / (l : ℝ))| ≤ omegaPow K l := by
      have heq1 : ((K ^ l.primeFactors.card : ℕ) : ℝ) = omegaPow K l := by simp [omegaPow]
      have heq2 : (X : ℝ) * omegaPow K l / ((q * l : ℕ) : ℝ) =
          ((X : ℝ) / q) * (omegaPow K l / (l : ℝ)) := by push_cast; ring
      rwa [heq1, heq2] at hcnt
    have homega_le : omegaPow K l ≤ omegaPow K d₁ * omegaPow K d₂ := by
      simp only [omegaPow, ← pow_add]
      refine pow_le_pow_right₀ (by exact_mod_cast hK) ?_
      have hsub : l.primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := fun p hp => by
        rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpl, _⟩
        rcases hpp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd_mul d₁ d₂)) with h | h
        · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, h, (Nat.pos_iff_ne_zero.mp (mem_Icc.mp h1.1).1)⟩)
        · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp, h, (Nat.pos_iff_ne_zero.mp (mem_Icc.mp h2.1).1)⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    calc |lam d₁ * lam d₂ * (((Icc 1 X).filter (fun n => n % q = r₀ ∧ l ∣ g n)).card : ℝ) -
            ((X : ℝ) / q) * (lam d₁ * lam d₂ * (omegaPow K l / (l : ℝ)))|
        = |lam d₁| * |lam d₂| *
            |(((Icc 1 X).filter (fun n => n % q = r₀ ∧ l ∣ g n)).card : ℝ) -
              ((X : ℝ) / q) * (omegaPow K l / (l : ℝ))| := by
          rw [show lam d₁ * lam d₂ * (((Icc 1 X).filter (fun n => n % q = r₀ ∧ l ∣ g n)).card : ℝ) -
              ((X : ℝ) / q) * (lam d₁ * lam d₂ * (omegaPow K l / (l : ℝ))) =
            lam d₁ * lam d₂ * ((((Icc 1 X).filter (fun n => n % q = r₀ ∧ l ∣ g n)).card : ℝ) -
              ((X : ℝ) / q) * (omegaPow K l / (l : ℝ))) by ring, abs_mul, abs_mul]
      _ ≤ |lam d₁| * |lam d₂| * (omegaPow K d₁ * omegaPow K d₂) :=
          mul_le_mul_of_nonneg_left (hcnt'.trans homega_le) (by positivity)
      _ = (|lam d₁| * omegaPow K d₁) * (|lam d₂| * omegaPow K d₂) := by ring
  have h1d : ∑ d ∈ D, |lam d| * omegaPow K d ≤ R ^ 2 := by
    calc ∑ d ∈ D, |lam d| * omegaPow K d
        ≤ ∑ _d ∈ D, R := sum_le_sum fun d _ =>
          abs_selbergLam_mul_omegaPow_le hK hprime hR hη
      _ = (D.card : ℝ) * R := by simp
      _ ≤ (⌊R⌋₊ : ℝ) * R := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have : D.card ≤ (Icc 1 ⌊R⌋₊).card := card_le_card (filter_subset _ _)
          simpa using (show (D.card : ℝ) ≤ (Icc 1 ⌊R⌋₊).card by exact_mod_cast this)
      _ ≤ R * R := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by linarith)
      _ = R ^ 2 := (sq R).symm
  calc ∑ d₁ ∈ D, |∑ d₂ ∈ D, (lam d₁ * lam d₂ *
          (((Icc 1 X).filter (fun n => n % q = r₀ ∧ Nat.lcm d₁ d₂ ∣ g n)).card : ℝ) -
        ((X : ℝ) / q) * (lam d₁ * lam d₂ * (omegaPow K (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))))|
      ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, (|lam d₁| * omegaPow K d₁) * (|lam d₂| * omegaPow K d₂) :=
        sum_le_sum fun d₁ hd₁ => (Finset.abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun d₂ hd₂ => hpair d₁ hd₁ d₂ hd₂)
    _ = (∑ d ∈ D, |lam d| * omegaPow K d) ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun d _ => by
        have : 0 ≤ omegaPow K d := by simp only [omegaPow]; positivity
        positivity) h1d 2
    _ = R ^ 4 := by ring

/-- When `p ∤ M'` and `p ∣ g n`, the Selberg weight sum collapses to `sieveSupp (p * M') R`
with shifted diagonal vector `r ↦ η r - η (p * r)`. -/
lemma selberg_weight_eq_of_prime_dvd {K M' p m : ℕ} (hK : 1 ≤ K) (hp : p.Prime)
    (hpM : ¬ p ∣ M') (hpK : K < p) {R : ℝ} (η : ℕ → ℝ) (hη_out : ∀ s : ℕ, R < (s : ℝ) → η s = 0)
    (hpm : p ∣ m) :
    ∑ d ∈ (sieveSupp M' R).filter (fun d => d ∣ m), selbergLam K M' R η d =
      ∑ d ∈ (sieveSupp (p * M') R).filter (fun d => d ∣ m),
        selbergLam K (p * M') R (fun r => η r - η (p * r)) d := by
  have h1 : ∀ d ∈ (sieveSupp (p * M') R).filter (fun d => d ∣ m),
      selbergLam K (p * M') R (fun r => η r - η (p * r)) d =
        selbergLam K M' R η d + selbergLam K M' R η (p * d) :=
    fun d hd => (selbergLam_prime_shift hK hp hpM hpK η hη_out (mem_filter.mp hd).1).symm
  rw [sum_congr rfl h1, sum_add_distrib,
    ← sum_filter_add_sum_filter_not ((sieveSupp M' R).filter (fun d => d ∣ m)) (fun d => ¬ p ∣ d)]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext d; simp only [sieveSupp, mem_filter, Nat.coprime_mul_iff_right]
    refine ⟨fun ⟨⟨⟨hI, hsq, hcM⟩, hdm⟩, hnp⟩ =>
        ⟨⟨hI, hsq, (hp.coprime_iff_not_dvd.mpr hnp).symm, hcM⟩, hdm⟩,
      fun ⟨⟨hI, hsq, hcp, hcM⟩, hdm⟩ =>
        ⟨⟨⟨hI, hsq, hcM⟩, hdm⟩, fun hpd => hp.not_dvd_one (hcp.gcd_eq_one ▸ Nat.dvd_gcd hpd (dvd_refl p))⟩⟩
  · symm
    rw [← sum_filter_add_sum_filter_not ((sieveSupp (p * M') R).filter (fun d => d ∣ m))
      (fun d => p * d ≤ ⌊R⌋₊)]
    have hz : ∑ d ∈ ((sieveSupp (p * M') R).filter (fun d => d ∣ m)).filter
        (fun d => ¬ p * d ≤ ⌊R⌋₊), selbergLam K M' R η (p * d) = 0 :=
      sum_eq_zero fun d hd => by
        have hn : p * d ∉ sieveSupp M' R := fun h =>
          (mem_filter.mp hd).2 (mem_Icc.mp (mem_filter.mp h).1).2
        simp [selbergLam, if_neg hn]
    rw [hz, add_zero]
    refine sum_bij (fun d _ => p * d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      simp only [mem_filter, sieveSupp, mem_Icc, Nat.coprime_mul_iff_right, not_not] at hd ⊢
      rcases hd with ⟨⟨⟨⟨hd1, _⟩, hsq, hcp, hcM⟩, hdm⟩, hpdR⟩
      exact ⟨⟨⟨⟨mul_pos hp.pos hd1, hpdR⟩, (Nat.squarefree_mul hcp.symm).mpr ⟨hp.squarefree, hsq⟩,
        (hp.coprime_iff_not_dvd.mpr hpM).mul_left hcM⟩,
        hcp.symm.mul_dvd_of_dvd_of_dvd hpm hdm⟩, dvd_mul_right p d⟩
    · intro d₁ _ d₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro e he
      simp only [mem_filter, sieveSupp, mem_Icc, Nat.coprime_mul_iff_right, not_not] at he ⊢
      rcases he with ⟨⟨⟨⟨he1, heR⟩, hsq, hcM⟩, hem⟩, hpe⟩
      have hmul : p * (e / p) = e := Nat.mul_div_cancel' hpe
      have hd_dvd : e / p ∣ e := ⟨p, by rw [mul_comm, hmul]⟩
      have hnp : ¬ p ∣ e / p := fun h2 =>
        hp.not_isUnit (hsq p (by rcases h2 with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩))
      exact ⟨e / p, ⟨⟨⟨⟨Nat.div_pos (Nat.le_of_dvd he1 hpe) hp.pos,
        (Nat.le_of_dvd he1 hd_dvd).trans heR⟩, hsq.squarefree_of_dvd hd_dvd,
        (hp.coprime_iff_not_dvd.mpr hnp).symm, hcM.coprime_dvd_left hd_dvd⟩,
        hd_dvd.trans hem⟩, by omega⟩, hmul⟩

/-- Concrete dimension `K = 2 ^ 17 = 131072` satisfies the weighted pigeonhole inequality. -/
def sieveDim : ℕ := 131072

lemma sieveDim_log_bound :
    2 * (500 * Real.log (sieveDim : ℝ) + 4220) < 22000 := by
  have h1 : (sieveDim : ℝ) = (2 : ℝ) ^ 17 := by simp [sieveDim]; norm_num
  have h2 : Real.log (sieveDim : ℝ) < 11.8 := by
    rw [h1, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  linarith

/-- Bad-squarefree weight bound in the multi-dimensional Selberg sieve. -/
private lemma selberg_bad_sq_bound {K M Z₀ X : ℕ} {R J : ℝ} {A' B' : Fin K → ℕ}
    {w : ℕ → ℝ} (hK2 : 2 ≤ K) (hZ₀_512 : 512 * K ^ 4 ≤ Z₀)
    (hB'_pos : ∀ k : Fin K, 0 < B' k)
    (hM_prime : ∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M)
    (hM_2K : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M)
    (hR_16K : 32 * (K : ℝ) ≤ R)
    (hno_M_dvd : ∀ (p : ℕ) (k : Fin K) (n : ℕ), p.Prime → p ∣ M → ¬ p ∣ A' k * n + B' k)
    (hA'_adm : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (∀ k, ¬ p ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i))
    (hR_ge4 : 4 ≤ R) (hJ_pos : 0 < J) (_hX_ge : R ^ 11 ≤ (X : ℝ)) (_hX_le : (X : ℝ) ≤ 2 * R ^ 11)
    (hR_err_K : (K : ℝ) * R ^ 10 ≤ (1 / 32 : ℝ) * (X : ℝ) * J)
    (hw_nn : ∀ n, 0 ≤ w n)
    (hw_eq : ∀ n, w n = (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ ∏ k : Fin K, (A' k * n + B' k)),
      selbergLam K M R (etaLog R) d) ^ 2)
    (hJ_eq : ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r = J)
    (hH_le_J : selbergH K M R ≤ 24 * ((K : ℝ) + 1) ^ 2 * J)
    (hprime_mod_bound : ∀ (p e r₀ : ℕ), p.Prime → ¬ p ∣ M → 1 ≤ e → r₀ < p ^ e →
      p ∣ (∏ k : Fin K, (A' k * r₀ + B' k)) →
      ∑ n ∈ (Icc 1 X).filter (fun n => n % (p ^ e) = r₀), w n ≤
        ((X : ℝ) / ((p ^ e : ℕ) : ℝ)) *
          (∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r) +
        R ^ 4)
    (hJp_coarse : ∀ p : ℕ,
      ∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r ≤
        selbergH K M R)
    (hex_root_pe : ∀ (p e a b : ℕ), p.Prime → ¬ p ∣ a →
      ∃ r₀ < p ^ e, ∀ n : ℕ, p ^ e ∣ a * n + b ↔ n % (p ^ e) = r₀)
    (hlin_ub : ∀ (k : Fin K) (n : ℕ), n ∈ Icc 1 X → ((A' k * n + B' k : ℕ) : ℝ) < R ^ 12) :
    ∑ n ∈ (Icc 1 X).filter (fun n => ∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)), w n ≤
      (3 / 16 : ℝ) * (X : ℝ) * J := by
  classical
  have hZ₀_pos1 : 1 ≤ Z₀ := Nat.succ_le_of_lt ((Nat.mul_pos (by norm_num : 0 < 512) (Nat.pow_pos (by omega : 0 < K))).trans_le hZ₀_512)
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A' k * n + B' k)
  let P1 := (Icc (Z₀ + 1) ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M)
  let P2 := (Icc (⌊R⌋₊ + 1) ⌊R ^ 6⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M)
  have hunion : ∑ n ∈ (Icc 1 X).filter (fun n => ∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)),
        w n ≤
      (∑ k : Fin K, ∑ p ∈ P1, ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n) +
      (∑ k : Fin K, ∑ p ∈ P2, ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n) := by
    have hpt : ∀ n ∈ Icc 1 X,
        (if (∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)) then w n else 0) ≤
        (∑ k : Fin K, ∑ p ∈ P1, if p ^ 2 ∣ A' k * n + B' k then w n else 0) +
        (∑ k : Fin K, ∑ p ∈ P2, if p ^ 2 ∣ A' k * n + B' k then w n else 0) := by
      intro n hn
      by_cases hex : ∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)
      · rw [if_pos hex]
        rcases hex with ⟨k, hnsq⟩
        rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
        rcases hnsq with ⟨p, hpp, hp2⟩
        rw [← sq] at hp2
        have hpM : ¬ p ∣ M := fun hd => hno_M_dvd p k n hpp hd ((dvd_pow_self p (by omega)).trans hp2)
        have hpZ : Z₀ < p := by by_contra hle; push Not at hle; exact hpM (hM_prime p hpp hle)
        have hpR6 : p ≤ ⌊R ^ 6⌋₊ := by
          refine Nat.le_floor ?_
          have h1 : (p : ℝ) ^ 2 ≤ ((A' k * n + B' k : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Nat.add_pos_right _ (hB'_pos k)) hp2
          have h2 := h1.trans_lt (hlin_ub k n hn)
          by_contra hgt; push Not at hgt
          have : (R ^ 6) ^ 2 < (p : ℝ) ^ 2 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
          linarith [show (R ^ 6) ^ 2 = R ^ 12 by ring]
        by_cases hpR : p ≤ ⌊R⌋₊
        · have hpm : p ∈ P1 := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpR⟩, hpp, hpM⟩
          have hnn2 : 0 ≤ ∑ k : Fin K, ∑ p ∈ P2, if p ^ 2 ∣ A' k * n + B' k then w n else 0 :=
            sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]
          have hle1 : w n ≤ ∑ k : Fin K, ∑ p ∈ P1, if p ^ 2 ∣ A' k * n + B' k then w n else 0 :=
            le_trans (by
              have hs := single_le_sum (f := fun p => if p ^ 2 ∣ A' k * n + B' k then w n else 0)
                (fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]) hpm
              rwa [if_pos hp2] at hs)
              (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
                by split_ifs with _h; exacts [hw_nn n, le_rfl]) (mem_univ k))
          linarith
        · have hpm : p ∈ P2 := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpR6⟩, hpp, hpM⟩
          have hnn1 : 0 ≤ ∑ k : Fin K, ∑ p ∈ P1, if p ^ 2 ∣ A' k * n + B' k then w n else 0 :=
            sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]
          have hle2 : w n ≤ ∑ k : Fin K, ∑ p ∈ P2, if p ^ 2 ∣ A' k * n + B' k then w n else 0 :=
            le_trans (by
              have hs := single_le_sum (f := fun p => if p ^ 2 ∣ A' k * n + B' k then w n else 0)
                (fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]) hpm
              rwa [if_pos hp2] at hs)
              (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
                by split_ifs with _h; exacts [hw_nn n, le_rfl]) (mem_univ k))
          linarith
      · rw [if_neg hex]; exact add_nonneg
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl])
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl])
    simp_rw [sum_filter]
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [sum_add_distrib]; congr 1 <;>
      (rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm])
  have hS_P1 : ∑ k : Fin K, ∑ p ∈ P1,
      ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n ≤
      (3 / 32 : ℝ) * (X : ℝ) * J := by
    have hterm : ∀ (k : Fin K), ∀ p ∈ P1,
        ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n ≤
          ((X : ℝ) / (p : ℝ) ^ 2) * (24 * ((K : ℝ) + 1) ^ 2 * J) + R ^ 4 := by
      intro k p hp
      rcases mem_filter.mp hp with ⟨_, hpp, hpM⟩
      obtain ⟨r₀, hr₀, hiff⟩ := hex_root_pe p 2 (A' k) (B' k) hpp ((hA'_adm p hpp hpM).1 k)
      have hpg : p ∣ g r₀ := ((dvd_pow_self p (by omega)).trans
        ((hiff r₀).mpr (Nat.mod_eq_of_lt hr₀))).trans (dvd_prod_of_mem _ (mem_univ k))
      have hfeq : (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k) =
          (Icc 1 X).filter (fun n => n % p ^ 2 = r₀) := by
        ext n; simp only [mem_filter, hiff]
      rw [hfeq]
      refine (hprime_mod_bound p 2 r₀ hpp hpM (by omega) hr₀ hpg).trans ?_
      rw [Nat.cast_pow]
      have hjp := (hJp_coarse p).trans hH_le_J
      exact add_le_add (mul_le_mul_of_nonneg_left hjp (by positivity)) le_rfl
    have hP1_card : (P1.card : ℝ) ≤ R := by
      have h1 : P1.card ≤ (Icc 1 ⌊R⌋₊).card := card_le_card
        ((filter_subset _ _).trans (Icc_subset_Icc_left (by omega : 1 ≤ Z₀ + 1)))
      exact (show (P1.card : ℝ) ≤ ⌊R⌋₊ by simpa using h1).trans (Nat.floor_le (by linarith))
    have hP1_inv : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (Z₀ : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
        (sum_inv_sq_gt_le (by omega) ⌊R⌋₊)
    have hmain : (K : ℝ) * (1 / (Z₀ : ℝ)) * (24 * ((K : ℝ) + 1) ^ 2) ≤ 1 / 16 := by
      have hZp : (0 : ℝ) < Z₀ := by exact_mod_cast (show 0 < Z₀ by omega)
      have hZr : (512 : ℝ) * (K : ℝ) ^ 4 ≤ Z₀ := by exact_mod_cast hZ₀_512
      have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hZp]
      have : ((K : ℝ) + 1) ^ 2 ≤ 3 * (K : ℝ) ^ 2 := by nlinarith
      have hK3 : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := by nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 3 by positivity]
      nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
    have herr : (K : ℝ) * R * R ^ 4 ≤ (1 / 32 : ℝ) * (X : ℝ) * J := by
      refine le_trans ?_ hR_err_K
      calc (K : ℝ) * R * R ^ 4 = (K : ℝ) * R ^ 5 := by ring
        _ ≤ (K : ℝ) * R ^ 10 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
              (Nat.cast_nonneg K)
    calc ∑ k : Fin K, ∑ p ∈ P1,
          ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n
        ≤ ∑ _k : Fin K, ∑ p ∈ P1,
            (((X : ℝ) / (p : ℝ) ^ 2) * (24 * ((K : ℝ) + 1) ^ 2 * J) + R ^ 4) :=
          sum_le_sum fun k _ => sum_le_sum fun p hp => hterm k p hp
      _ = (K : ℝ) * (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) * (24 * ((K : ℝ) + 1) ^ 2) *
            ((X : ℝ) * J) + (K : ℝ) * (P1.card : ℝ) * R ^ 4 := by
          simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, div_eq_mul_inv,
            ← sum_mul, ← mul_sum]; ring
      _ ≤ (1 / 16 : ℝ) * ((X : ℝ) * J) + (K : ℝ) * R * R ^ 4 := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP1_inv (by positivity)) (by positivity)).trans hmain
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP1_card (by positivity)) (by positivity)
      _ ≤ (3 / 32 : ℝ) * (X : ℝ) * J := by linarith
  have hS_P2 : ∑ k : Fin K, ∑ p ∈ P2,
      ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n ≤
      (3 / 32 : ℝ) * (X : ℝ) * J := by
    have hterm : ∀ (k : Fin K), ∀ p ∈ P2,
        ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n ≤
          ((X : ℝ) / (p : ℝ) ^ 2) * J + R ^ 4 := by
      intro k p hp
      rcases mem_filter.mp hp with ⟨hpI, hpp, hpM⟩
      have hp_gt : ⌊R⌋₊ < p := by have := (mem_Icc.mp hpI).1; omega
      obtain ⟨r₀, hr₀, hiff⟩ := hex_root_pe p 2 (A' k) (B' k) hpp ((hA'_adm p hpp hpM).1 k)
      have hfeq : (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k) =
          (Icc 1 X).filter (fun n => n % p ^ 2 = r₀) := by
        ext n; simp only [mem_filter, hiff]
      rw [hfeq]
      have hm := selberg_moment_approx (K := K) (M' := M) (X := X) (q := p ^ 2) (r₀ := r₀)
        (R := R) (by omega) hM_2K A' B' hA'_adm (pow_pos hpp.pos 2) hr₀
        (fun q hqp hqd => Or.inr (by
          have hqp' : q = p := ((hpp.dvd_iff_eq hqp.ne_one).mp (hqp.dvd_of_dvd_pow hqd)).symm
          omega))
        (abs_etaLog_le_one (show (2 : ℝ) ≤ R by linarith [hR_ge4])) (show (1 : ℝ) ≤ R by linarith [hR_ge4])
      rw [Nat.cast_pow, hJ_eq] at hm
      have hup := (abs_le.mp hm).2; simp_rw [← hw_eq] at hup; linarith
    have hP2_card : (P2.card : ℝ) ≤ R ^ 6 := by
      have h1 : P2.card ≤ (Icc 1 ⌊R ^ 6⌋₊).card := card_le_card
        ((filter_subset _ _).trans (Icc_subset_Icc_left (by omega : 1 ≤ ⌊R⌋₊ + 1)))
      exact (show (P2.card : ℝ) ≤ ⌊R ^ 6⌋₊ by simpa using h1).trans (Nat.floor_le (by positivity))
    have hP2_inv : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (⌊R⌋₊ : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
        (sum_inv_sq_gt_le (Nat.floor_pos.mpr (by linarith [hR_ge4] : (1 : ℝ) ≤ R)) ⌊R ^ 6⌋₊)
    have hmain : (K : ℝ) * (1 / (⌊R⌋₊ : ℝ)) ≤ 1 / 16 := by
      have h16K : 32 * (K : ℝ) ≤ R := hR_16K
      have hfl_ge : (1 / 2 : ℝ) * R ≤ (⌊R⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one R; linarith
      have hfl_pos : (0 : ℝ) < ⌊R⌋₊ := by linarith
      rw [mul_one_div, div_le_iff₀ hfl_pos]
      have : 32 * (K : ℝ) ≤ R := hR_16K
      linarith
    have herr : (K : ℝ) * R ^ 6 * R ^ 4 ≤ (1 / 32 : ℝ) * (X : ℝ) * J := by
      simpa only [show (K : ℝ) * R ^ 6 * R ^ 4 = (K : ℝ) * R ^ 10 by ring] using hR_err_K
    calc ∑ k : Fin K, ∑ p ∈ P2,
          ∑ n ∈ (Icc 1 X).filter (fun n => p ^ 2 ∣ A' k * n + B' k), w n
        ≤ ∑ _k : Fin K, ∑ p ∈ P2, (((X : ℝ) / (p : ℝ) ^ 2) * J + R ^ 4) :=
          sum_le_sum fun k _ => sum_le_sum fun p hp => hterm k p hp
      _ = (K : ℝ) * (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) * ((X : ℝ) * J) +
            (K : ℝ) * (P2.card : ℝ) * R ^ 4 := by
          simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, div_eq_mul_inv,
            ← sum_mul, ← mul_sum]; ring
      _ ≤ (1 / 16 : ℝ) * ((X : ℝ) * J) + (K : ℝ) * R ^ 6 * R ^ 4 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hP2_inv (by positivity)).trans hmain) (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP2_card (by positivity)) (by positivity)
      _ ≤ (3 / 32 : ℝ) * (X : ℝ) * J := by
          have : 0 ≤ (X : ℝ) * J := mul_nonneg (Nat.cast_nonneg X) hJ_pos.le
          linarith
  linarith

/-- Shifted Selberg second-moment bound along `n ≡ r₀ [MOD q ^ 2]` when `q ∤ M` and `q ∤ g r₀`. -/
private lemma selberg_nonroot_mod_sq_bound {K M X : ℕ} {R J : ℝ} {A' B' : Fin K → ℕ}
    (_hK2 : 2 ≤ K) (hM_2K : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M)
    (hA'_adm : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (∀ k, ¬ p ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i))
    (hR_ge4 : 4 ≤ R) (hJ_pos : 0 < J)
    (hJ_eq : ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r = J)
    (hH_le_J : selbergH K M R ≤ 24 * ((K : ℝ) + 1) ^ 2 * J)
    (heta_out : ∀ s : ℕ, R < (s : ℝ) → etaLog R s = 0)
    {q r₀ : ℕ} (hqp : q.Prime) (hqM : ¬ q ∣ M) (_hq_le : q ≤ ⌊R⌋₊) (hr₀ : r₀ < q ^ 2)
    (hqg : ¬ q ∣ ∏ k : Fin K, (A' k * r₀ + B' k)) :
    ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = r₀),
      (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ ∏ k : Fin K, (A' k * n + B' k)),
        selbergLam K M R (etaLog R) d) ^ 2 ≤
      ((X : ℝ) / (q : ℝ) ^ 2) * (96 * ((K : ℝ) + 1) ^ 2 * J) + 4 * R ^ 4 := by
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A' k * n + B' k)
  let w : ℕ → ℝ := fun n =>
    (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ g n),
      selbergLam K M R (etaLog R) d) ^ 2
  have hw_nn : ∀ n, 0 ≤ w n := fun _ => sq_nonneg _
  have hdecomp : ∀ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = r₀),
      w n ≤ 2 * (∑ d ∈ (sieveSupp (q * M) R).filter (fun d => d ∣ g n),
          selbergLam K (q * M) R (etaLog R) d) ^ 2 +
        2 * (∑ d ∈ (sieveSupp (q * M) R).filter (fun d => d ∣ g n),
          selbergLam K (q * M) R (fun s => etaLog R (q * s)) d) ^ 2 := by
    intro n hn
    have hmod : n ≡ r₀ [MOD q] := by
      have h1 : n ≡ r₀ [MOD q ^ 2] := by
        change n % q ^ 2 = r₀ % q ^ 2
        rw [(mem_filter.mp hn).2, Nat.mod_eq_of_lt hr₀]
      exact h1.of_dvd (dvd_pow_self q (by omega))
    have hnqg : ¬ q ∣ g n := fun hd => hqg (by
      rw [Prime.dvd_finsetProd_iff hqp.prime] at hd ⊢
      rcases hd with ⟨k, hk, hdk⟩
      have hm' : A' k * n + B' k ≡ A' k * r₀ + B' k [MOD q] := (hmod.mul_left _).add_right _
      exact ⟨k, hk, Nat.dvd_of_mod_eq_zero (hm'.symm.trans hdk.modEq_zero_nat)⟩)
    have hset : (sieveSupp M R).filter (fun d => d ∣ g n) =
        (sieveSupp (q * M) R).filter (fun d => d ∣ g n) := by
      ext d; simp only [sieveSupp, mem_filter, Nat.coprime_mul_iff_right]
      refine ⟨fun ⟨⟨hI, hsq, hcM⟩, hdg⟩ =>
          ⟨⟨hI, hsq, (hqp.coprime_iff_not_dvd.mpr fun hqd => hnqg (hqd.trans hdg)).symm, hcM⟩, hdg⟩,
        fun ⟨⟨hI, hsq, _, hcM⟩, hdg⟩ => ⟨⟨hI, hsq, hcM⟩, hdg⟩⟩
    have hfq : selbergF K q = (q : ℝ) / K - 1 := by simp [selbergF, hqp.primeFactors]
    have hfq_ge1 : 1 ≤ selbergF K q := by
      rw [hfq]
      have hq2K : (2 : ℝ) * K < q := by
        exact_mod_cast (show 2 * K < q from lt_of_not_ge fun h => hqM (hM_2K q hqp h))
      have hKp : (0 : ℝ) < K := by positivity
      rw [le_sub_iff_add_le, le_div_iff₀ hKp]; linarith
    have hlam_split : ∀ d ∈ sieveSupp (q * M) R,
        selbergLam K M R (etaLog R) d =
          selbergLam K (q * M) R (etaLog R) d +
          (1 / selbergF K q) * selbergLam K (q * M) R (fun s => etaLog R (q * s)) d := by
      intro d hd
      have hdi := mem_filter.mp hd
      have hd_M : d ∈ sieveSupp M R := mem_filter.mpr
        ⟨hdi.1, hdi.2.1, hdi.2.2.coprime_mul_left_right⟩
      have hd_cop_q : Nat.Coprime d q := hdi.2.2.coprime_mul_right_right
      simp only [selbergLam, if_pos hd_M, if_pos hd]
      rw [← sum_filter_add_sum_filter_not ((sieveSupp M R).filter (fun s => d ∣ s))
        (fun s => ¬ q ∣ s)]
      have hp1 : ((sieveSupp M R).filter (fun s => d ∣ s)).filter (fun s => ¬ q ∣ s) =
          (sieveSupp (q * M) R).filter (fun s => d ∣ s) := by
        ext s; simp only [sieveSupp, mem_filter, Nat.coprime_mul_iff_right]
        refine ⟨fun ⟨⟨⟨hI, hsq, hcM⟩, hds⟩, hnq⟩ =>
            ⟨⟨hI, hsq, (hqp.coprime_iff_not_dvd.mpr hnq).symm, hcM⟩, hds⟩,
          fun ⟨⟨hI, hsq, hcq, hcM⟩, hds⟩ => ⟨⟨⟨hI, hsq, hcM⟩, hds⟩,
            fun hqs => hqp.not_dvd_one (hcq.gcd_eq_one ▸ Nat.dvd_gcd hqs (dvd_refl q))⟩⟩
      have hp2 : ∑ s ∈ ((sieveSupp M R).filter (fun s => d ∣ s)).filter (fun s => ¬ ¬ q ∣ s),
            etaLog R s / selbergF K s =
          (1 / selbergF K q) * ∑ s' ∈ (sieveSupp (q * M) R).filter (fun s' => d ∣ s'),
            etaLog R (q * s') / selbergF K s' := by
        rw [mul_sum, ← sum_filter_add_sum_filter_not
          ((sieveSupp (q * M) R).filter (fun s' => d ∣ s')) (fun s' => q * s' ≤ ⌊R⌋₊)]
        have hz : ∑ s' ∈ ((sieveSupp (q * M) R).filter (fun s' => d ∣ s')).filter
            (fun s' => ¬ q * s' ≤ ⌊R⌋₊),
            (1 / selbergF K q) * (etaLog R (q * s') / selbergF K s') = 0 :=
          sum_eq_zero fun s' hs' => by
            have hlt : R < ((q * s' : ℕ) : ℝ) :=
              Nat.lt_of_floor_lt (Nat.lt_of_not_ge (mem_filter.mp hs').2)
            simp [heta_out (q * s') hlt]
        rw [hz, add_zero]
        refine sum_bij (fun s _ => s / q) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [mem_filter, sieveSupp, mem_Icc, not_not, Nat.coprime_mul_iff_right] at hs ⊢
          rcases hs with ⟨⟨⟨⟨hs1, hsR⟩, hsq, hcM⟩, hds⟩, hqs⟩
          have hmul : q * (s / q) = s := Nat.mul_div_cancel' hqs
          have hs'_dvd : s / q ∣ s := ⟨q, by rw [mul_comm, hmul]⟩
          have hnq' : ¬ q ∣ s / q := fun h2 => hqp.not_isUnit
            (hsq q (by rcases h2 with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩))
          exact ⟨⟨⟨⟨Nat.div_pos (Nat.le_of_dvd hs1 hqs) hqp.pos,
            (Nat.le_of_dvd hs1 hs'_dvd).trans hsR⟩, hsq.squarefree_of_dvd hs'_dvd,
            (hqp.coprime_iff_not_dvd.mpr hnq').symm, hcM.coprime_dvd_left hs'_dvd⟩,
            hd_cop_q.dvd_of_dvd_mul_left (hmul.symm ▸ hds)⟩, by omega⟩
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [mem_filter, not_not] at hs₁ hs₂
          rw [← Nat.mul_div_cancel' hs₁.2, ← Nat.mul_div_cancel' hs₂.2, heq]
        · intro s' hs'
          simp only [mem_filter, sieveSupp, mem_Icc, not_not, Nat.coprime_mul_iff_right] at hs' ⊢
          rcases hs' with ⟨⟨⟨⟨hs1, _⟩, hsq, hcq, hcM⟩, hds'⟩, hqsR⟩
          exact ⟨q * s', ⟨⟨⟨⟨mul_pos hqp.pos hs1, hqsR⟩,
            (Nat.squarefree_mul hcq.symm).mpr ⟨hqp.squarefree, hsq⟩,
            (hqp.coprime_iff_not_dvd.mpr hqM).mul_left hcM⟩,
            dvd_mul_of_dvd_right hds' q⟩, dvd_mul_right q s'⟩,
            Nat.mul_div_cancel_left s' hqp.pos⟩
        · intro s hs
          simp only [mem_filter, sieveSupp, not_not] at hs
          have hqs : q ∣ s := hs.2
          have hmul : q * (s / q) = s := Nat.mul_div_cancel' hqs
          have hnq' : ¬ q ∣ s / q := fun h2 => hqp.not_isUnit
            (hs.1.1.2.1 q (by rcases h2 with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩))
          conv_lhs => rw [← hmul]
          rw [selbergF_mul_of_coprime (hqp.coprime_iff_not_dvd.mpr hnq')]; ring
      rw [hp1, hp2]; ring
    dsimp only [w]
    rw [hset, sum_congr rfl fun d hd => hlam_split d (mem_filter.mp hd).1,
      sum_add_distrib, ← mul_sum]
    set u₁ := ∑ d ∈ (sieveSupp (q * M) R).filter (fun d => d ∣ g n),
      selbergLam K (q * M) R (etaLog R) d
    set u₂ := ∑ d ∈ (sieveSupp (q * M) R).filter (fun d => d ∣ g n),
      selbergLam K (q * M) R (fun s => etaLog R (q * s)) d
    have hcf : (1 / selbergF K q) ^ 2 ≤ 1 := by
      have hle : 1 / selbergF K q ≤ 1 := div_le_one_of_le₀ hfq_ge1 (by linarith)
      have hnn : 0 ≤ 1 / selbergF K q := by positivity
      nlinarith
    nlinarith [sq_nonneg (u₁ - (1 / selbergF K q) * u₂), sq_nonneg u₂]
  have hM'_2K : ∀ s : ℕ, s.Prime → s ≤ 2 * K → s ∣ q * M :=
    fun s hsp hle => dvd_mul_of_dvd_right (hM_2K s hsp hle) q
  have hA'_qM : ∀ s : ℕ, s.Prime → ¬ s ∣ q * M →
      (∀ k, ¬ s ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (s : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i) :=
    fun s hsp hs => hA'_adm s hsp fun h => hs (dvd_mul_of_dvd_right h q)
  have hqcop : ∀ s : ℕ, s.Prime → s ∣ q ^ 2 → s ∣ q * M ∨ ⌊R⌋₊ < s :=
    fun s hsp hsd => Or.inl (by
      have : s = q := ((hqp.dvd_iff_eq hsp.ne_one).mp (hsp.dvd_of_dvd_pow hsd)).symm
      exact this ▸ dvd_mul_right q M)
  have hm1 := (abs_le.mp (selberg_moment_approx (K := K) (M' := q * M) (X := X) (q := q ^ 2)
    (r₀ := r₀) (R := R) (by omega) hM'_2K A' B' hA'_qM (pow_pos hqp.pos 2) hr₀ hqcop
    (abs_etaLog_le_one (show (2 : ℝ) ≤ R by linarith [hR_ge4])) (show (1 : ℝ) ≤ R by linarith [hR_ge4]))).2
  have hm2 := (abs_le.mp (selberg_moment_approx (K := K) (M' := q * M) (X := X) (q := q ^ 2)
    (r₀ := r₀) (R := R) (by omega) hM'_2K A' B' hA'_qM (pow_pos hqp.pos 2) hr₀ hqcop
    (fun s => abs_etaLog_le_one (show (2 : ℝ) ≤ R by linarith [hR_ge4]) (q * s)) (by linarith [hR_ge4]))).2
  have hj1 : ∑ s ∈ sieveSupp (q * M) R, (etaLog R s) ^ 2 / selbergF K s ≤ J :=
    hJ_eq ▸ sum_le_sum_of_subset_of_nonneg
      (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.1,
        (mem_filter.mp hs).2.2.coprime_mul_left_right⟩)
      (fun s hs _ => div_nonneg (sq_nonneg _)
        (lt_of_lt_of_le zero_lt_one (selbergF_pos (by omega) hM_2K (mem_filter.mp hs).2.2)).le)
  have hj2 : ∑ s ∈ sieveSupp (q * M) R, (etaLog R (q * s)) ^ 2 / selbergF K s ≤ selbergH K M R := by
    refine (sum_le_sum fun s hs => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.1,
        (mem_filter.mp hs).2.2.coprime_mul_left_right⟩)
      (fun s hs _ => div_nonneg zero_le_one
        (lt_of_lt_of_le zero_lt_one (selbergF_pos (by omega) hM_2K (mem_filter.mp hs).2.2)).le))
    have hf_pos : 0 < selbergF K s := lt_of_lt_of_le zero_lt_one
      (selbergF_pos (by omega) hM_2K (mem_filter.mp hs).2.2.coprime_mul_left_right)
    have h1 := etaLog_bounds (by linarith : 2 ≤ R) (q * s)
    exact div_le_div_of_nonneg_right (by nlinarith) hf_pos.le
  rw [Nat.cast_pow] at hm1 hm2
  have hsub_H : 2 * J + 2 * selbergH K M R ≤ 96 * ((K : ℝ) + 1) ^ 2 * J := by
    have hK1 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; nlinarith
    nlinarith [hH_le_J, hJ_pos]
  calc ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = r₀), w n
      ≤ 2 * (((X : ℝ) / (q : ℝ) ^ 2) * J + R ^ 4) +
        2 * (((X : ℝ) / (q : ℝ) ^ 2) * selbergH K M R + R ^ 4) := by
        refine (sum_le_sum hdecomp).trans ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        have b1 := mul_le_mul_of_nonneg_left hj1 (show 0 ≤ (X : ℝ) / (q : ℝ) ^ 2 by positivity)
        have b2 := mul_le_mul_of_nonneg_left hj2 (show 0 ≤ (X : ℝ) / (q : ℝ) ^ 2 by positivity)
        linarith
    _ = ((X : ℝ) / (q : ℝ) ^ 2) * (2 * J + 2 * selbergH K M R) + 4 * R ^ 4 := by ring
    _ ≤ ((X : ℝ) / (q : ℝ) ^ 2) * (96 * ((K : ℝ) + 1) ^ 2 * J) + 4 * R ^ 4 :=
        add_le_add (mul_le_mul_of_nonneg_left hsub_H (div_nonneg (Nat.cast_nonneg X) (sq_nonneg _))) le_rfl

open scoped Classical in
/-- Bad-funnel high-prime-power weight bound in the multi-dimensional Selberg sieve. -/
private lemma selberg_bad_fun_bound {K M Z₀ p₀ E₀ t₀ X : ℕ} {Bad : Finset (ℕ × ℕ)}
    {R J : ℝ} {A' B' : Fin K → ℕ}
    (hK2 : 2 ≤ K) (hE₀ : 25 ≤ E₀) (_hM2 : 2 ≤ M) (hM_sq : Squarefree M)
    (hp₀_card : 32 * (Bad.card + 1) ≤ p₀)
    (_hZ₀_p₀ : p₀ < Z₀) (hZ₀_bad : 2048 * (Bad.card + 1) * (K + 1) ^ 2 ≤ Z₀)
    (hBad_pos : ∀ r ∈ Bad, 0 < r.1)
    (hBad_val : ∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → ¬ q ^ (E₀ - 3) ∣ r.1)
    (hM_prime : ∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M)
    (hM_2K : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M)
    (hA'_adm : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (∀ k, ¬ p ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i))
    (_hbad_c_ndvd : ∀ r ∈ Bad, ∀ p : ℕ, p.Prime → ¬ p ∣ M → ¬ p ∣ r.1 * M)
    (hR_ge4 : 4 ≤ R) (hJ_pos : 0 < J) (_hX_ge : R ^ 11 ≤ (X : ℝ))
    (hR_err : ((K : ℝ) + (Bad.card : ℝ) + 2) * R ^ 10 ≤ (1 / 32 : ℝ) * (X : ℝ) * J)
    (hH_le_J : selbergH K M R ≤ 24 * ((K : ℝ) + 1) ^ 2 * J)
    (heta_out : ∀ s : ℕ, R < (s : ℝ) → etaLog R s = 0)
    (hJ_eq : ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r = J)
    (hprime_mod_bound : ∀ (p e r₀ : ℕ), p.Prime → ¬ p ∣ M → 1 ≤ e → r₀ < p ^ e →
      p ∣ (∏ k : Fin K, (A' k * r₀ + B' k)) →
      ∑ n ∈ (Icc 1 X).filter (fun n => n % (p ^ e) = r₀),
        (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ ∏ k : Fin K, (A' k * n + B' k)),
          selbergLam K M R (etaLog R) d) ^ 2 ≤
        ((X : ℝ) / ((p ^ e : ℕ) : ℝ)) *
          (∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r) +
        R ^ 4)
    (hJp_coarse : ∀ p : ℕ,
      ∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r ≤
        selbergH K M R)
    (hex_root_pe : ∀ (p e a b : ℕ), p.Prime → ¬ p ∣ a →
      ∃ r₀ < p ^ e, ∀ n : ℕ, p ^ e ∣ a * n + b ↔ n % (p ^ e) = r₀)
    (hbad_lin_ub : ∀ r ∈ Bad, ∀ n ∈ Icc 1 X,
      (((r.1 * M) * n + (r.1 * t₀ + r.2) : ℕ) : ℝ) < R ^ 12) :
    ∑ n ∈ (Icc 1 X).filter
      (fun n => ∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
        q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2)),
      (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ ∏ k : Fin K, (A' k * n + B' k)),
        selbergLam K M R (etaLog R) d) ^ 2 ≤
      (3 / 16 : ℝ) * (X : ℝ) * J := by
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A' k * n + B' k)
  let w : ℕ → ℝ := fun n =>
    (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ g n),
      selbergLam K M R (etaLog R) d) ^ 2
  have hw_nn : ∀ n, 0 ≤ w n := fun _ => sq_nonneg _
  have _ := hJ_eq
  let QM := (Icc (p₀ + 1) ⌊R⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∣ M)
  let QN := (Icc (Z₀ + 1) ⌊R⌋₊).filter (fun q : ℕ => q.Prime ∧ ¬ q ∣ M)
  classical
  have hq_res : ∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q →
      ∃ r₀ < q ^ 2, ∀ n : ℕ, q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2) → n % q ^ 2 = r₀ := by
    intro r hr q hqp hqp₀
    have hc_ne : r.1 * M ≠ 0 := (mul_pos (hBad_pos r hr) (by omega)).ne'
    set v := (r.1 * M).factorization q
    have hv_lt : v ≤ E₀ - 3 := by
      have hv1 : r.1.factorization q < E₀ - 3 := by
        by_contra hge; push Not at hge
        exact hBad_val r hr q hqp hqp₀ ((pow_dvd_pow q hge).trans (Nat.ordProj_dvd r.1 q))
      have hv2 : M.factorization q ≤ 1 := by
        by_contra hge; push Not at hge
        exact hqp.not_isUnit (hM_sq q (by simpa [sq] using
          (pow_dvd_pow q (show 2 ≤ _ by omega)).trans (Nat.ordProj_dvd M q)))
      have hveq : v = r.1.factorization q + M.factorization q := by
        simp [v, Nat.factorization_mul (hBad_pos r hr).ne' (by omega : M ≠ 0)]
      omega
    have hv2 : v + 2 ≤ E₀ := by omega
    have hqv_dvd : q ^ v ∣ r.1 * M := Nat.ordProj_dvd (r.1 * M) q
    set c' := (r.1 * M) / q ^ v
    have hc'_ndvd : ¬ q ∣ c' := fun hd => by
      have : q ^ (v + 1) ∣ r.1 * M := by
        rcases hd with ⟨k, hk⟩
        exact ⟨k, by calc (r.1 * M) = q ^ v * c' := (Nat.mul_div_cancel' hqv_dvd).symm
          _ = q ^ v * (q * k) := by rw [hk]
          _ = q ^ (v + 1) * k := by rw [pow_succ]; ring⟩
      have := (hqp.pow_dvd_iff_le_factorization hc_ne).mp this; omega
    by_cases hdv : q ^ v ∣ r.1 * t₀ + r.2
    · obtain ⟨r₀, hr₀, hiff⟩ := hex_root_pe q 2 c' ((r.1 * t₀ + r.2) / q ^ v) hqp hc'_ndvd
      refine ⟨r₀, hr₀, fun n hdn => (hiff n).mp ?_⟩
      have hdn' : q ^ (v + 2) ∣ q ^ v * (c' * n + (r.1 * t₀ + r.2) / q ^ v) := by
        have heq : q ^ v * (c' * n + (r.1 * t₀ + r.2) / q ^ v) =
            (r.1 * M) * n + (r.1 * t₀ + r.2) := by
          rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' hqv_dvd, Nat.mul_div_cancel' hdv]
        rw [heq]; exact (pow_dvd_pow q hv2).trans hdn
      rw [pow_add] at hdn'
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hqp.pos v) hdn'
    · refine ⟨0, pow_pos hqp.pos 2, fun n hdn => absurd ?_ hdv⟩
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hqv_dvd n)).mpr
        ((pow_dvd_pow q (by omega : v ≤ E₀)).trans hdn)
  let rFun : (ℕ × ℕ) → ℕ → ℕ := fun r q =>
    if h : r ∈ Bad ∧ q.Prime ∧ p₀ < q then Classical.choose (hq_res r h.1 q h.2.1 h.2.2) else 0
  have hrFun_lt : ∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → rFun r q < q ^ 2 := fun r hr q hqp hq => by
    dsimp only [rFun]; rw [dif_pos ⟨hr, hqp, hq⟩]
    exact (Classical.choose_spec (hq_res r hr q hqp hq)).1
  have hrFun_mod : ∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → ∀ n : ℕ,
      q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2) → n % q ^ 2 = rFun r q := fun r hr q hqp hq n hd => by
    dsimp only [rFun]; rw [dif_pos ⟨hr, hqp, hq⟩]
    exact (Classical.choose_spec (hq_res r hr q hqp hq)).2 n hd
  have hcover : ∑ n ∈ (Icc 1 X).filter
        (fun n => ∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
          q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2)), w n ≤
      (∑ r ∈ Bad, ∑ q ∈ QM, ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n) +
      (∑ r ∈ Bad, ∑ q ∈ QN, ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n) := by
    have hpt : ∀ n ∈ Icc 1 X,
        (if (∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
            q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2)) then w n else 0) ≤
        (∑ r ∈ Bad, ∑ q ∈ QM, if n % q ^ 2 = rFun r q then w n else 0) +
        (∑ r ∈ Bad, ∑ q ∈ QN, if n % q ^ 2 = rFun r q then w n else 0) := by
      intro n hn
      by_cases hex : ∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
        q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2)
      · rw [if_pos hex]
        rcases hex with ⟨r, hr, q, hqp, hqp₀, hqd⟩
        have hqR : q ≤ ⌊R⌋₊ := by
          refine Nat.le_floor ?_
          have hpos_v : 0 < (r.1 * M) * n + (r.1 * t₀ + r.2) :=
            Nat.add_pos_left (mul_pos (mul_pos (hBad_pos r hr) (by omega)) (mem_Icc.mp hn).1) _
          have h1 : (q : ℝ) ^ 25 ≤ (((r.1 * M) * n + (r.1 * t₀ + r.2) : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hpos_v ((pow_dvd_pow q hE₀).trans hqd)
          have h2 := h1.trans_lt (hbad_lin_ub r hr n hn)
          by_contra hgt; push Not at hgt
          have h3 : R ^ 25 < (q : ℝ) ^ 25 := pow_lt_pow_left₀ hgt (by linarith) (by omega)
          have h4 : R ^ 12 ≤ R ^ 25 := pow_le_pow_right₀ (by linarith) (by omega)
          linarith
        have hrm := hrFun_mod r hr q hqp hqp₀ n hqd
        by_cases hqM : q ∣ M
        · have hq_mem : q ∈ QM := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hqR⟩, hqp, hqM⟩
          have hnn2 : 0 ≤ ∑ r ∈ Bad, ∑ q ∈ QN, if n % q ^ 2 = rFun r q then w n else 0 :=
            sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]
          have hle1 : w n ≤ ∑ r ∈ Bad, ∑ q ∈ QM, if n % q ^ 2 = rFun r q then w n else 0 :=
            le_trans (by
              have hs := single_le_sum (f := fun q => if n % q ^ 2 = rFun r q then w n else 0)
                (fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]) hq_mem
              rwa [if_pos hrm] at hs)
              (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
                by split_ifs with _h; exacts [hw_nn n, le_rfl]) hr)
          linarith
        · have hqZ : Z₀ < q := by by_contra hle; push Not at hle; exact hqM (hM_prime q hqp hle)
          have hq_mem : q ∈ QN := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hqR⟩, hqp, hqM⟩
          have hnn1 : 0 ≤ ∑ r ∈ Bad, ∑ q ∈ QM, if n % q ^ 2 = rFun r q then w n else 0 :=
            sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]
          have hle2 : w n ≤ ∑ r ∈ Bad, ∑ q ∈ QN, if n % q ^ 2 = rFun r q then w n else 0 :=
            le_trans (by
              have hs := single_le_sum (f := fun q => if n % q ^ 2 = rFun r q then w n else 0)
                (fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl]) hq_mem
              rwa [if_pos hrm] at hs)
              (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
                by split_ifs with _h; exacts [hw_nn n, le_rfl]) hr)
          linarith
      · rw [if_neg hex]; exact add_nonneg
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl])
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs with _h; exacts [hw_nn n, le_rfl])
    simp_rw [sum_filter]
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [sum_add_distrib]; congr 1 <;>
      (rw [sum_comm]; apply sum_congr rfl; intro r _; rw [sum_comm])
  have hS_QM : ∑ r ∈ Bad, ∑ q ∈ QM,
      ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n ≤
      (2 / 32 : ℝ) * (X : ℝ) * J := by
    have hterm : ∀ r ∈ Bad, ∀ q ∈ QM,
        ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n ≤
          ((X : ℝ) / (q : ℝ) ^ 2) * J + R ^ 4 := by
      intro r hr q hq
      rcases mem_filter.mp hq with ⟨hqI, hqp, hqM⟩
      have hqp₀ : p₀ < q := by have := (mem_Icc.mp hqI).1; omega
      have hm := selberg_moment_approx (K := K) (M' := M) (X := X) (q := q ^ 2)
        (r₀ := rFun r q) (R := R) (by omega) hM_2K A' B' hA'_adm (pow_pos hqp.pos 2)
        (hrFun_lt r hr q hqp hqp₀)
        (fun s hsp hsd => Or.inl (by
          have : s = q := ((hqp.dvd_iff_eq hsp.ne_one).mp (hsp.dvd_of_dvd_pow hsd)).symm
          exact this ▸ hqM))
        (abs_etaLog_le_one (show (2 : ℝ) ≤ R by linarith [hR_ge4])) (show (1 : ℝ) ≤ R by linarith [hR_ge4])
      rw [Nat.cast_pow, hJ_eq] at hm
      linarith [(abs_le.mp hm).2]
    have hQM_card : (QM.card : ℝ) ≤ R := by
      have h1 : QM.card ≤ (Icc 1 ⌊R⌋₊).card := card_le_card
        ((filter_subset _ _).trans (Icc_subset_Icc_left (by omega : 1 ≤ p₀ + 1)))
      exact (show (QM.card : ℝ) ≤ ⌊R⌋₊ by simpa using h1).trans (Nat.floor_le (by linarith))
    have hp₀_pos : 1 ≤ p₀ := by omega
    have hQM_inv : ∑ q ∈ QM, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (p₀ : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
        (sum_inv_sq_gt_le hp₀_pos ⌊R⌋₊)
    have hmain : (Bad.card : ℝ) * (1 / (p₀ : ℝ)) ≤ 1 / 32 := by
      have hpp : (0 : ℝ) < p₀ := by exact_mod_cast hp₀_pos
      have hpr : 32 * ((Bad.card : ℝ) + 1) ≤ p₀ := by exact_mod_cast hp₀_card
      rw [mul_one_div, div_le_iff₀ hpp]; linarith
    have herr : (Bad.card : ℝ) * R * R ^ 4 ≤ (1 / 32 : ℝ) * (X : ℝ) * J := by
      refine le_trans ?_ hR_err
      calc (Bad.card : ℝ) * R * R ^ 4 = (Bad.card : ℝ) * R ^ 5 := by ring
        _ ≤ ((K : ℝ) + (Bad.card : ℝ) + 2) * R ^ 10 :=
            mul_le_mul (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K]) (pow_le_pow_right₀ (by linarith [hR_ge4]) (by omega))
              (pow_nonneg (by linarith [hR_ge4]) 5) (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K, show (0 : ℝ) ≤ (Bad.card : ℝ) from Nat.cast_nonneg Bad.card])
    calc ∑ r ∈ Bad, ∑ q ∈ QM, ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n
        ≤ ∑ _r ∈ Bad, ∑ q ∈ QM, (((X : ℝ) / (q : ℝ) ^ 2) * J + R ^ 4) :=
          sum_le_sum fun r hr => sum_le_sum fun q hq => hterm r hr q hq
      _ = (Bad.card : ℝ) * (∑ q ∈ QM, (1 : ℝ) / (q : ℝ) ^ 2) * ((X : ℝ) * J) +
            (Bad.card : ℝ) * (QM.card : ℝ) * R ^ 4 := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv,
            ← sum_mul, ← mul_sum]; ring
      _ ≤ (1 / 32 : ℝ) * ((X : ℝ) * J) + (Bad.card : ℝ) * R * R ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hQM_inv (by positivity)).trans hmain) (by positivity))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQM_card (by positivity)) (by positivity))
      _ ≤ (2 / 32 : ℝ) * (X : ℝ) * J := by linarith
  have hS_QN : ∑ r ∈ Bad, ∑ q ∈ QN,
      ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n ≤
      (4 / 32 : ℝ) * (X : ℝ) * J := by
    have hterm : ∀ r ∈ Bad, ∀ q ∈ QN,
        ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n ≤
          ((X : ℝ) / (q : ℝ) ^ 2) * (96 * ((K : ℝ) + 1) ^ 2 * J) + 4 * R ^ 4 := by
      intro r hr q hq
      rcases mem_filter.mp hq with ⟨hqI, hqp, hqM⟩
      have hqp₀ : p₀ < q := by have := (mem_Icc.mp hqI).1; omega
      set r₀ := rFun r q
      have hr₀ : r₀ < q ^ 2 := hrFun_lt r hr q hqp hqp₀
      by_cases hqg : q ∣ g r₀
      · refine (hprime_mod_bound q 2 r₀ hqp hqM (by omega) hr₀ hqg).trans ?_
        rw [Nat.cast_pow]
        have h1 : ∑ s ∈ sieveSupp (q * M) R,
            (etaLog R s - etaLog R (q * s)) ^ 2 / selbergF K s ≤
            96 * ((K : ℝ) + 1) ^ 2 * J :=
          ((hJp_coarse q).trans hH_le_J).trans (by
            have : 0 ≤ ((K : ℝ) + 1) ^ 2 * J := by positivity
            linarith)
        have h2 : R ^ 4 ≤ 4 * R ^ 4 := by linarith [show (0 : ℝ) ≤ R ^ 4 by positivity]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      · exact selberg_nonroot_mod_sq_bound hK2 hM_2K hA'_adm hR_ge4 hJ_pos hJ_eq hH_le_J heta_out hqp hqM (mem_Icc.mp hqI).2 hr₀ hqg
    have hQN_card : (QN.card : ℝ) ≤ R := by
      have h1 : QN.card ≤ (Icc 1 ⌊R⌋₊).card := card_le_card
        ((filter_subset _ _).trans (Icc_subset_Icc_left (by omega : 1 ≤ Z₀ + 1)))
      exact (show (QN.card : ℝ) ≤ ⌊R⌋₊ by simpa using h1).trans (Nat.floor_le (by linarith))
    have hQN_inv : ∑ q ∈ QN, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (Z₀ : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
        (sum_inv_sq_gt_le (by omega) ⌊R⌋₊)
    have hmain : (Bad.card : ℝ) * (1 / (Z₀ : ℝ)) * (96 * ((K : ℝ) + 1) ^ 2) ≤ 3 / 32 := by
      have hZp : (0 : ℝ) < Z₀ := by exact_mod_cast (show 0 < Z₀ by omega)
      have hZr : 2048 * ((Bad.card : ℝ) + 1) * ((K : ℝ) + 1) ^ 2 ≤ Z₀ := by exact_mod_cast hZ₀_bad
      rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hZp]
      nlinarith [show (0 : ℝ) ≤ (Bad.card : ℝ) * ((K : ℝ) + 1) ^ 2 by positivity,
        show (0 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 by positivity]
    have herr : 4 * (Bad.card : ℝ) * R * R ^ 4 ≤ (1 / 32 : ℝ) * (X : ℝ) * J := by
      refine le_trans ?_ hR_err
      have hR5 : 4 * R ^ 5 ≤ R ^ 10 := by
        have : (4 : ℝ) ≤ R ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
        calc 4 * R ^ 5 ≤ R ^ 5 * R ^ 5 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = R ^ 10 := by ring
      calc 4 * (Bad.card : ℝ) * R * R ^ 4 = (Bad.card : ℝ) * (4 * R ^ 5) := by ring
        _ ≤ ((K : ℝ) + (Bad.card : ℝ) + 2) * R ^ 10 :=
            mul_le_mul (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K]) hR5 (mul_nonneg (by norm_num) (pow_nonneg (by linarith [hR_ge4]) 5))
              (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K, show (0 : ℝ) ≤ (Bad.card : ℝ) from Nat.cast_nonneg Bad.card])
    calc ∑ r ∈ Bad, ∑ q ∈ QN, ∑ n ∈ (Icc 1 X).filter (fun n => n % q ^ 2 = rFun r q), w n
        ≤ ∑ _r ∈ Bad, ∑ q ∈ QN,
            (((X : ℝ) / (q : ℝ) ^ 2) * (96 * ((K : ℝ) + 1) ^ 2 * J) + 4 * R ^ 4) :=
          sum_le_sum fun r hr => sum_le_sum fun q hq => hterm r hr q hq
      _ = (Bad.card : ℝ) * (∑ q ∈ QN, (1 : ℝ) / (q : ℝ) ^ 2) * (96 * ((K : ℝ) + 1) ^ 2) *
            ((X : ℝ) * J) + 4 * (Bad.card : ℝ) * (QN.card : ℝ) * R ^ 4 := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv,
            ← sum_mul, ← mul_sum]; ring
      _ ≤ (3 / 32 : ℝ) * ((X : ℝ) * J) + 4 * (Bad.card : ℝ) * R * R ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQN_inv (by positivity))
              (by positivity)).trans hmain) (by positivity))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQN_card (by positivity)) (by positivity))
      _ ≤ (4 / 32 : ℝ) * (X : ℝ) * J := by have : 0 ≤ (X : ℝ) * J := mul_nonneg (Nat.cast_nonneg X) hJ_pos.le; linarith
  have : 0 ≤ (X : ℝ) * J := mul_nonneg (Nat.cast_nonneg X) hJ_pos.le
  linarith

open scoped Classical in
/-- Weighted small-prime (`p ≤ R`, `p ∤ M`) contribution in the multi-dimensional Selberg sieve. -/
private lemma selberg_small_prime_bound {K M X : ℕ} {R J : ℝ} {A' B' : Fin K → ℕ}
    {w : ℕ → ℝ} (_hK2 : 2 ≤ K)
    (hM_2K : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M)
    (hA'_adm : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (∀ k, ¬ p ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i))
    (_hR_ge4 : 4 ≤ R) (hlogR_pos : 0 < Real.log R) (_hJ_pos : 0 < J)
    (_hX_nn : 0 ≤ (X : ℝ)) (_hw_nn : ∀ n, 0 ≤ w n)
    (heta_out : ∀ s : ℕ, R < (s : ℝ) → etaLog R s = 0)
    (hR_err_K : (K : ℝ) * R ^ 10 ≤ (1 / 32 : ℝ) * (X : ℝ) * J)
    (hprime_mod_bound : ∀ (p e r₀ : ℕ), p.Prime → ¬ p ∣ M → 1 ≤ e → r₀ < p ^ e →
      p ∣ (∏ k : Fin K, (A' k * r₀ + B' k)) →
      ∑ n ∈ (Icc 1 X).filter (fun n => n % (p ^ e) = r₀), w n ≤
        ((X : ℝ) / ((p ^ e : ℕ) : ℝ)) *
          (∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r) +
        R ^ 4)
    (hfirst_R : (1 / (Real.log R) ^ 2) *
      ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M),
        ((Real.log p) ^ 2 / (p : ℝ)) * selbergH K M (R / p) ≤ 3300 * J)
    (hsecond_R : ∑ r ∈ sieveSupp M R, ((etaLog R r) ^ 2 / selbergF K r) *
      (∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ R / (r : ℝ) < (p : ℝ)),
        (1 : ℝ) / p) ≤ (500 * Real.log K + 900) * J) :
    ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M),
      ∑ n ∈ (Icc 1 X).filter (fun n => p ∣ ∏ k : Fin K, (A' k * n + B' k)), w n ≤
      (500 * Real.log K + 4201) * (K : ℝ) * (X : ℝ) * J := by
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A' k * n + B' k)
  classical
  let PR := (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M)
  have hSp : ∀ p ∈ PR, ∑ n ∈ (Icc 1 X).filter (fun n => p ∣ g n), w n ≤
      (X : ℝ) * ((K : ℝ) / (p : ℝ)) *
        ((Real.log p / Real.log R) ^ 2 * selbergH K M (R / p) +
          ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => R / (p : ℝ) < (r : ℝ)),
            (etaLog R r) ^ 2 / selbergF K r) +
      (K : ℝ) * R ^ 4 := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpp, hpM⟩
    have hpp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    let roots := (range p).filter (fun r₀ => p ∣ g r₀)
    have hroots_card : roots.card = K :=
      card_prime_roots_linear hpp A' B' (hA'_adm p hpp hpM).1 (hA'_adm p hpp hpM).2
    have hpart : ∑ n ∈ (Icc 1 X).filter (fun n => p ∣ g n), w n =
        ∑ r₀ ∈ roots, ∑ n ∈ (Icc 1 X).filter (fun n => n % p = r₀), w n := by
      have hset : (Icc 1 X).filter (fun n => p ∣ g n) =
          roots.biUnion (fun r₀ => (Icc 1 X).filter (fun n => n % p = r₀)) := by
        ext n; simp only [mem_filter, mem_biUnion, roots, mem_range]
        have hiff : p ∣ g n ↔ p ∣ g (n % p) := by
          simp only [g, Prime.dvd_finsetProd_iff hpp.prime]
          refine exists_congr fun k => and_congr_right fun _ => ?_
          have hm' : A' k * n + B' k ≡ A' k * (n % p) + B' k [MOD p] :=
            ((Nat.mod_modEq n p).symm.mul_left _).add_right _
          exact ⟨fun h => Nat.dvd_of_mod_eq_zero (hm'.symm.trans h.modEq_zero_nat),
            fun h => Nat.dvd_of_mod_eq_zero (hm'.trans h.modEq_zero_nat)⟩
        exact ⟨fun ⟨hI, hpg⟩ => ⟨n % p, ⟨Nat.mod_lt n hpp.pos, hiff.mp hpg⟩, hI, rfl⟩,
          fun ⟨r₀, ⟨_, hpg⟩, hI, hmod⟩ => ⟨hI, hiff.mpr (hmod.symm ▸ hpg)⟩⟩
      rw [hset, sum_biUnion]
      intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro n h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    have hJp_split : ∑ r ∈ sieveSupp (p * M) R,
          (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r ≤
        (Real.log p / Real.log R) ^ 2 * selbergH K M (R / p) +
          ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => R / (p : ℝ) < (r : ℝ)),
            (etaLog R r) ^ 2 / selbergF K r := by
      have hsubM : ∑ r ∈ sieveSupp (p * M) R,
            (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r ≤
          ∑ r ∈ sieveSupp M R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r :=
        sum_le_sum_of_subset_of_nonneg
          (fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1,
            (mem_filter.mp hr).2.2.coprime_mul_left_right⟩)
          (fun r hr _ => div_nonneg (sq_nonneg _)
            (lt_of_lt_of_le zero_lt_one (selbergF_pos (by omega) hM_2K (mem_filter.mp hr).2.2)).le)
      refine hsubM.trans ?_
      rw [← sum_filter_add_sum_filter_not (sieveSupp M R) (fun r : ℕ => (r : ℝ) ≤ R / (p : ℝ))]
      apply add_le_add
      · rw [selbergH, mul_sum]
        calc ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => (r : ℝ) ≤ R / (p : ℝ)),
              (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r
            = ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => (r : ℝ) ≤ R / (p : ℝ)),
                (Real.log p / Real.log R) ^ 2 * (1 / selbergF K r) := by
              apply sum_congr rfl; intro r hr
              rcases mem_filter.mp hr with ⟨hrs, hrRp⟩
              have hr1 : 1 ≤ r := (mem_Icc.mp (mem_filter.mp hrs).1).1
              have hrR : (r : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp
                (mem_Icc.mp (mem_filter.mp hrs).1).2
              have hprR : ((p * r : ℕ) : ℝ) ≤ R := by
                push_cast; rw [mul_comm]; exact (le_div_iff₀ hpp_pos).mp hrRp
              have hdiff : etaLog R r - etaLog R (p * r) = Real.log p / Real.log R := by
                simp only [etaLog]
                rw [if_pos ⟨hr1, hrR⟩, if_pos ⟨Nat.mul_pos hpp.pos hr1, hprR⟩]
                push_cast
                rw [Real.log_mul hpp_pos.ne' (Nat.cast_pos.mpr hr1).ne']
                field_simp [hlogR_pos.ne']; ring
              rw [hdiff]; ring
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg
              (fun r hr => mem_filter.mpr ⟨mem_Icc.mpr
                ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1).1,
                  Nat.le_floor (mem_filter.mp hr).2⟩,
                (mem_filter.mp (mem_filter.mp hr).1).2⟩)
              (fun r hr _ => mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one
                (lt_of_lt_of_le zero_lt_one
                  (selbergF_pos (by omega) hM_2K (mem_filter.mp hr).2.2)).le))
      · refine le_of_eq (sum_congr
            (by ext r; simp only [mem_filter]; exact
              ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_not_ge h2⟩, fun ⟨h1, h2⟩ => ⟨h1, not_le_of_gt h2⟩⟩)
            fun r hr => ?_)
        have hgt : R < ((p * r : ℕ) : ℝ) := by
          push_cast; rw [mul_comm]; exact (div_lt_iff₀ hpp_pos).mp (mem_filter.mp hr).2
        rw [heta_out (p * r) hgt, sub_zero]
    calc ∑ r₀ ∈ roots, ∑ n ∈ (Icc 1 X).filter (fun n => n % p = r₀), w n
        ≤ ∑ _r₀ ∈ roots, (((X : ℝ) / (p : ℝ)) *
            (∑ r ∈ sieveSupp (p * M) R,
              (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r) + R ^ 4) := by
          apply sum_le_sum; intro r₀ hr₀
          simpa using hprime_mod_bound p 1 r₀ hpp hpM le_rfl
            (by simpa using mem_range.mp (mem_filter.mp hr₀).1) (mem_filter.mp hr₀).2
      _ = (K : ℝ) * (((X : ℝ) / (p : ℝ)) *
            (∑ r ∈ sieveSupp (p * M) R,
              (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r) + R ^ 4) := by
          rw [sum_const, hroots_card, nsmul_eq_mul]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hJp_split
            (show 0 ≤ (X : ℝ) * ((K : ℝ) / (p : ℝ)) by positivity)
          have hkr := add_le_add this (le_refl ((K : ℝ) * R ^ 4))
          linarith [show (K : ℝ) * (((X : ℝ) / p) * ∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r + R ^ 4) = ((X : ℝ) * ((K : ℝ) / p)) * (∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r) + (K : ℝ) * R ^ 4 by ring]
  have hf1 := hfirst_R
  have hf2 := hsecond_R
  have hswap2 : ∑ p ∈ PR, ((1 : ℝ) / (p : ℝ)) *
        ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => R / (p : ℝ) < (r : ℝ)),
          (etaLog R r) ^ 2 / selbergF K r ≤
      ∑ r ∈ sieveSupp M R, ((etaLog R r) ^ 2 / selbergF K r) *
        ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ R / (r : ℝ) < (p : ℝ)),
          (1 : ℝ) / (p : ℝ) := by
    have heq : ∑ p ∈ PR, ((1 : ℝ) / (p : ℝ)) *
          ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => R / (p : ℝ) < (r : ℝ)),
            (etaLog R r) ^ 2 / selbergF K r =
        ∑ r ∈ sieveSupp M R, ((etaLog R r) ^ 2 / selbergF K r) *
          ∑ p ∈ PR.filter (fun p : ℕ => R / (r : ℝ) < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
      simp_rw [mul_sum, sum_filter]
      rw [sum_comm]; apply sum_congr rfl; intro r hr
      have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hr).1).1
      apply sum_congr rfl; intro p hp
      have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos
      have hiff : R / (p : ℝ) < (r : ℝ) ↔ R / (r : ℝ) < (p : ℝ) := by
        rw [div_lt_iff₀ hpp, div_lt_iff₀ hrp, mul_comm]
      simp only [hiff]; split_ifs <;> ring
    rw [heq]
    apply sum_le_sum; intro r hr
    have hf_pos : 0 < selbergF K r := lt_of_lt_of_le zero_lt_one
      (selbergF_pos (by omega) hM_2K (mem_filter.mp hr).2.2)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,
        (mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩)
      (fun _ _ _ => by positivity)
  have hPR_card : (PR.card : ℝ) ≤ R := by
    have h1 : PR.card ≤ (Icc 1 ⌊R⌋₊).card := card_le_card (filter_subset _ _)
    exact (show (PR.card : ℝ) ≤ ⌊R⌋₊ by simpa using h1).trans (Nat.floor_le (by linarith))
  have herr : (K : ℝ) * (PR.card : ℝ) * R ^ 4 ≤ (K : ℝ) * ((X : ℝ) * J) := by
    have h1 : (K : ℝ) * (PR.card : ℝ) * R ^ 4 ≤ (K : ℝ) * R ^ 5 := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPR_card (by positivity : (0 : ℝ) ≤ K))
        (by positivity : (0 : ℝ) ≤ R ^ 4)
      linarith [show (K : ℝ) * R * R ^ 4 = (K : ℝ) * R ^ 5 by ring]
    have h2 : (K : ℝ) * R ^ 5 ≤ (1 / 32 : ℝ) * (X : ℝ) * J :=
      le_trans (mul_le_mul le_rfl (pow_le_pow_right₀ (by linarith) (by omega))
        (by positivity) (by positivity)) hR_err_K
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hXJ : 0 ≤ (X : ℝ) * J := by positivity
    nlinarith
  calc ∑ p ∈ PR, ∑ n ∈ (Icc 1 X).filter (fun n => p ∣ g n), w n
      ≤ (X : ℝ) * (K : ℝ) *
          ((1 / (Real.log R) ^ 2) *
            ∑ p ∈ PR, ((Real.log p) ^ 2 / (p : ℝ)) * selbergH K M (R / p)) +
        (X : ℝ) * (K : ℝ) *
          (∑ p ∈ PR, ((1 : ℝ) / (p : ℝ)) *
            ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => R / (p : ℝ) < (r : ℝ)),
              (etaLog R r) ^ 2 / selbergF K r) +
        (K : ℝ) * (PR.card : ℝ) * R ^ 4 := by
        refine (sum_le_sum hSp).trans (le_of_eq ?_)
        have hrow : ∀ p ∈ PR, ((X : ℝ) * ((K : ℝ) / (p : ℝ))) *
              ((Real.log p / Real.log R) ^ 2 * selbergH K M (R / p) +
                ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => R / (p : ℝ) < (r : ℝ)),
                  (etaLog R r) ^ 2 / selbergF K r) + (K : ℝ) * R ^ 4 =
            (((K : ℝ) * (X : ℝ) * (1 / (Real.log R) ^ 2)) *
              (((Real.log p) ^ 2 / (p : ℝ)) * selbergH K M (R / p)) +
              ((K : ℝ) * (X : ℝ)) * (((1 : ℝ) / (p : ℝ)) *
                ∑ r ∈ (sieveSupp M R).filter (fun r : ℕ => R / (p : ℝ) < (r : ℝ)),
                  (etaLog R r) ^ 2 / selbergF K r)) + (K : ℝ) * R ^ 4 := fun p _ => by ring
        rw [sum_congr rfl hrow, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
          sum_const, nsmul_eq_mul]
        ring
    _ ≤ (X : ℝ) * (K : ℝ) * (3300 * J) +
        (X : ℝ) * (K : ℝ) * ((500 * Real.log K + 900) * J) +
        (K : ℝ) * ((X : ℝ) * J) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf1 (by positivity))
          (mul_le_mul_of_nonneg_left (hswap2.trans hf2) (by positivity))) herr
    _ = (500 * Real.log K + 4201) * (K : ℝ) * (X : ℝ) * J := by ring

open scoped Classical in
/-- Final good-set weighted-average and pigeonhole extraction of `i ≠ j` with equal `ω`. -/
private lemma selberg_pigeonhole_finish {K M p₀ E₀ t₀ X : ℕ} {Bad : Finset (ℕ × ℕ)}
    {R J : ℝ} {A B A' B' : Fin K → ℕ} {w : ℕ → ℝ}
    (hK_def : sieveDim = K) (_hM2 : 2 ≤ M)
    (hA'_def : ∀ k, A' k = A k * M) (hB'_def : ∀ k, B' k = A k * t₀ + B k)
    (hB_pos : ∀ k, 0 < B k)
    (hno_M_dvd : ∀ (p : ℕ) (k : Fin K) (n : ℕ), p.Prime → p ∣ M → ¬ p ∣ A' k * n + B' k)
    (hA'_adm : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (∀ k, ¬ p ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i))
    (_hR_ge4 : 4 ≤ R) (_hJ_pos : 0 < J) (hX_ge : R ^ 11 ≤ (X : ℝ))
    (hw_nn : ∀ n, 0 ≤ w n)
    (hlin_ub : ∀ (k : Fin K) (n : ℕ), n ∈ Icc 1 X → ((A' k * n + B' k : ℕ) : ℝ) < R ^ 12)
    (_hS₁ : (7 / 8 : ℝ) * (X : ℝ) * J ≤ ∑ n ∈ Icc 1 X, w n)
    (hS₁_ub : ∑ n ∈ Icc 1 X, w n ≤ (17 / 16 : ℝ) * (X : ℝ) * J)
    (hBadSq : ∑ n ∈ (Icc 1 X).filter (fun n => ∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)),
      w n ≤ (3 / 16 : ℝ) * (X : ℝ) * J)
    (hBadFun : ∑ n ∈ (Icc 1 X).filter
      (fun n => ∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
        q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2)), w n ≤
      (3 / 16 : ℝ) * (X : ℝ) * J)
    (hS₂_small : ∑ p ∈ (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M),
      ∑ n ∈ (Icc 1 X).filter (fun n => p ∣ ∏ k : Fin K, (A' k * n + B' k)), w n ≤
      (500 * Real.log K + 4201) * (K : ℝ) * (X : ℝ) * J) :
    ∃ (t : ℕ) (i j : Fin K),
      1 ≤ t ∧ i ≠ j ∧
      Squarefree (A i * t + B i) ∧ Squarefree (A j * t + B j) ∧
      (A i * t + B i).primeFactors.card = (A j * t + B j).primeFactors.card ∧
      (∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → ¬ q ^ E₀ ∣ r.1 * t + r.2) := by
  have hK2 : 2 ≤ K := by subst hK_def; simp [sieveDim]
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A' k * n + B' k)
  let PR := (Icc 1 ⌊R⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ M)
  -- Good set weight `≥ (1 / 2) * X * J`!
  let isBad : ℕ → Prop := fun n =>
    (∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)) ∨
    (∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
      q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2))
  let Good := (Icc 1 X).filter (fun n => ¬ isBad n)
  have hS_good : (1 / 2 : ℝ) * (X : ℝ) * J ≤ ∑ n ∈ Good, w n := by
    have hsplit := sum_filter_add_sum_filter_not (Icc 1 X) isBad w
    have hbad_tot : ∑ n ∈ (Icc 1 X).filter isBad, w n ≤ (3 / 8 : ℝ) * (X : ℝ) * J := by
      have hpt : ∀ n ∈ Icc 1 X, (if isBad n then w n else 0) ≤
          (if (∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)) then w n else 0) +
          (if (∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
            q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2)) then w n else 0) := by
        intro n _; dsimp only [isBad]
        by_cases h1 : ∃ k : Fin K, ¬ Squarefree (A' k * n + B' k) <;>
          by_cases h2 : ∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
            q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2) <;>
          simp [h1, h2, hw_nn n]
      simp_rw [sum_filter] at hBadSq hBadFun ⊢
      have hsum_add : (∑ x ∈ Icc 1 X, ((if ∃ k, ¬ Squarefree (A' k * x + B' k) then w x else 0) + (if ∃ r ∈ Bad, ∃ q, q.Prime ∧ p₀ < q ∧ q ^ E₀ ∣ r.1 * M * x + (r.1 * t₀ + r.2) then w x else 0))) = (∑ x ∈ Icc 1 X, if ∃ k, ¬ Squarefree (A' k * x + B' k) then w x else 0) + (∑ x ∈ Icc 1 X, if ∃ r ∈ Bad, ∃ q, q.Prime ∧ p₀ < q ∧ q ^ E₀ ∣ r.1 * M * x + (r.1 * t₀ + r.2) then w x else 0) := sum_add_distrib
      have := (sum_le_sum hpt).trans (hsum_add.trans_le (add_le_add hBadSq hBadFun))
      linarith
    linarith
  have h_omega_split : ∀ n ∈ Icc 1 X,
      (∑ k : Fin K, ((A' k * n + B' k).primeFactors.card : ℝ)) ≤
        (∑ p ∈ PR, if p ∣ g n then (1 : ℝ) else 0) + 11 * (K : ℝ) := by
    intro n hn
    have hsplit_k : ∀ k : Fin K, ((A' k * n + B' k).primeFactors.card : ℝ) ≤
        (((A' k * n + B' k).primeFactors.filter (fun p => p ≤ ⌊R⌋₊)).card : ℝ) + 11 := by
      intro k
      have hcard_eq := card_filter_add_card_filter_not (s := (A' k * n + B' k).primeFactors) (fun p : ℕ => p ≤ ⌊R⌋₊)
      suffices hbig : ((A' k * n + B' k).primeFactors.filter (fun p => ¬ p ≤ ⌊R⌋₊)).card ≤ 11 by
        exact_mod_cast (show (A' k * n + B' k).primeFactors.card ≤ _ + 11 by omega)
      by_contra hgt; push Not at hgt
      set Sbig := (A' k * n + B' k).primeFactors.filter (fun p => ¬ p ≤ ⌊R⌋₊)
      have hpos_v : 0 < A' k * n + B' k := Nat.add_pos_right _ (by rw [hB'_def]; exact Nat.add_pos_right _ (hB_pos k))
      have hdvd : (∏ p ∈ Sbig, p) ∣ A' k * n + B' k :=
        prod_dvd_of_nat_coprime Sbig id
          (fun p₁ hp₁ p₂ hp₂ hne =>
            ((Nat.mem_primeFactors.mp (mem_filter.mp hp₁).1).1.coprime_iff_not_dvd.mpr fun hd =>
              hne (((Nat.mem_primeFactors.mp (mem_filter.mp hp₂).1).1.dvd_iff_eq
                (Nat.mem_primeFactors.mp (mem_filter.mp hp₁).1).1.ne_one).mp hd).symm))
          (fun p hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1)
      have hprod_le : ((∏ p ∈ Sbig, p : ℕ) : ℝ) < R ^ 12 :=
        (show ((∏ p ∈ Sbig, p : ℕ) : ℝ) ≤ (A' k * n + B' k : ℕ) by
          exact_mod_cast Nat.le_of_dvd hpos_v hdvd).trans_lt (hlin_ub k n hn)
      have hprod_ge : R ^ 12 ≤ ((∏ p ∈ Sbig, p : ℕ) : ℝ) := by
        calc R ^ 12 ≤ R ^ Sbig.card := pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt (by have hs : Sbig.card = ((A' k * n + B' k).primeFactors.filter (fun p => ⌊R⌋₊ < p)).card := congr_arg Finset.card (by ext p; simp only [Sbig, mem_filter, not_le]); omega))
          _ = ∏ _p ∈ Sbig, R := (prod_const R).symm
          _ ≤ ∏ p ∈ Sbig, (p : ℝ) := prod_le_prod (fun _ _ => by linarith) fun p hp =>
              (Nat.lt_of_floor_lt (Nat.lt_of_not_ge (mem_filter.mp hp).2)).le
          _ = ((∏ p ∈ Sbig, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      linarith
    have hsmall_disj : (∑ k : Fin K,
          (((A' k * n + B' k).primeFactors.filter (fun p => p ≤ ⌊R⌋₊)).card : ℝ)) ≤
        ∑ p ∈ PR, if p ∣ g n then (1 : ℝ) else 0 := by
      rw [← Nat.cast_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (show ∑ k : Fin K,
          ((A' k * n + B' k).primeFactors.filter (fun p => p ≤ ⌊R⌋₊)).card ≤
          (PR.filter (fun p => p ∣ g n)).card by
        rw [← card_biUnion]
        · refine card_le_card fun p hp => ?_
          rcases mem_biUnion.mp hp with ⟨k, _, hpk⟩
          rcases mem_filter.mp hpk with ⟨hpf, hpR⟩
          rcases Nat.mem_primeFactors.mp hpf with ⟨hpp, hpd, _⟩
          have hpM : ¬ p ∣ M := fun hd => hno_M_dvd p k n hpp hd hpd
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, hpR⟩, hpp, hpM⟩,
            hpd.trans (dvd_prod_of_mem _ (mem_univ k))⟩
        · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hpi hpj
          rcases Nat.mem_primeFactors.mp (mem_filter.mp hpi).1 with ⟨hpp, hdi, _⟩
          have hdj := (Nat.mem_primeFactors.mp (mem_filter.mp hpj).1).2.1
          have hpM : ¬ p ∣ M := fun hd => hno_M_dvd p i n hpp hd hdi
          have hcomb : (A' i : ℤ) * B' j - (A' j : ℤ) * B' i =
              (A' i : ℤ) * ((A' j * n + B' j : ℕ) : ℤ) -
              (A' j : ℤ) * ((A' i * n + B' i : ℕ) : ℤ) := by push_cast; ring
          exact (hA'_adm p hpp hpM).2 i j hij (hcomb ▸ dvd_sub
            (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdj) _)
            (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdi) _)))
    calc ∑ k : Fin K, ((A' k * n + B' k).primeFactors.card : ℝ)
        ≤ ∑ k : Fin K, ((((A' k * n + B' k).primeFactors.filter (fun p => p ≤ ⌊R⌋₊)).card : ℝ) + 11) :=
          sum_le_sum fun k _ => hsplit_k k
      _ = (∑ k : Fin K, (((A' k * n + B' k).primeFactors.filter (fun p => p ≤ ⌊R⌋₊)).card : ℝ)) +
            11 * (K : ℝ) := by rw [sum_add_distrib]; simp; ring
      _ ≤ _ := add_le_add_left hsmall_disj _
  -- Step 3: Extract `n₀ ∈ Good` with `∑ k, ω(A' k * n₀ + B' k) < 22000 * K`
  have hex_good : ∃ n₀ ∈ Good,
      (∑ k : Fin K, ((A' k * n₀ + B' k).primeFactors.card : ℝ)) < 22000 * (K : ℝ) := by
    by_contra hall; push Not at hall
    have hlb : 22000 * (K : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) * J) ≤
        ∑ n ∈ Good, w n * (∑ k : Fin K, ((A' k * n + B' k).primeFactors.card : ℝ)) := by
      calc 22000 * (K : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) * J)
          ≤ 22000 * (K : ℝ) * ∑ n ∈ Good, w n :=
            mul_le_mul_of_nonneg_left hS_good (by positivity)
        _ = ∑ n ∈ Good, w n * (22000 * (K : ℝ)) := by
            rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
        _ ≤ _ := sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hall n hn) (hw_nn n)
    have hub : ∑ n ∈ Good, w n * (∑ k : Fin K, ((A' k * n + B' k).primeFactors.card : ℝ)) ≤
        (500 * Real.log K + 4220) * (K : ℝ) * ((X : ℝ) * J) := by
      calc ∑ n ∈ Good, w n * (∑ k : Fin K, ((A' k * n + B' k).primeFactors.card : ℝ))
          ≤ ∑ n ∈ Icc 1 X, w n * (∑ k : Fin K, ((A' k * n + B' k).primeFactors.card : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun n _ _ => mul_nonneg (hw_nn n) (sum_nonneg fun _ _ => Nat.cast_nonneg _))
        _ ≤ ∑ n ∈ Icc 1 X, w n * ((∑ p ∈ PR, if p ∣ g n then (1 : ℝ) else 0) + 11 * (K : ℝ)) :=
            sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h_omega_split n hn) (hw_nn n)
        _ = (∑ p ∈ PR, ∑ n ∈ (Icc 1 X).filter (fun n => p ∣ g n), w n) +
              11 * (K : ℝ) * ∑ n ∈ Icc 1 X, w n := by
            simp_rw [mul_add, sum_add_distrib]
            congr 1
            · simp_rw [mul_sum, mul_ite, mul_one, mul_zero, sum_filter]; rw [sum_comm]
            · rw [← sum_mul, mul_comm]
        _ ≤ (500 * Real.log K + 4201) * (K : ℝ) * ((X : ℝ) * J) +
              11 * (K : ℝ) * ((17 / 16 : ℝ) * (X : ℝ) * J) :=
            add_le_add (by linarith [hS₂_small]) (by have := mul_le_mul_of_nonneg_left hS₁_ub (show 0 ≤ 11 * (K : ℝ) by positivity); linarith)
        _ ≤ (500 * Real.log K + 4220) * (K : ℝ) * ((X : ℝ) * J) := by
            have : 0 ≤ (K : ℝ) * ((X : ℝ) * J) := by positivity
            nlinarith
    have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX_ge
    have hK_pos : (0 : ℝ) < K := by positivity
    have hKXJ : 0 < (K : ℝ) * ((X : ℝ) * J) := by positivity
    have hlogb : 2 * (500 * Real.log K + 4220) < 22000 := hK_def ▸ sieveDim_log_bound
    nlinarith
  rcases hex_good with ⟨n₀, hn₀_good, hsum_lt⟩
  rcases mem_filter.mp hn₀_good with ⟨hn₀_I, hn₀_nbad⟩
  have hn₀_pos : 1 ≤ n₀ := (mem_Icc.mp hn₀_I).1
  have hsum_nat : ∑ k : Fin K, (A' k * n₀ + B' k).primeFactors.card < 22000 * K := by
    exact_mod_cast hsum_lt
  -- Step 4: Pigeonhole on `{k : Fin 131072 | ω(A' k * n₀ + B' k) < 44000}`
  let smallIdx : Finset (Fin K) := univ.filter fun k => (A' k * n₀ + B' k).primeFactors.card < 44000
  have hcard_gt : 44000 < smallIdx.card := by
    have hcompl : 44000 * (univ.filter fun k : Fin K =>
        ¬ (A' k * n₀ + B' k).primeFactors.card < 44000).card ≤
        ∑ k : Fin K, (A' k * n₀ + B' k).primeFactors.card := by
      calc 44000 * (univ.filter fun k : Fin K =>
            ¬ (A' k * n₀ + B' k).primeFactors.card < 44000).card
          = ∑ _k ∈ univ.filter (fun k : Fin K =>
              ¬ (A' k * n₀ + B' k).primeFactors.card < 44000), 44000 := by simp [mul_comm]
        _ ≤ ∑ k ∈ univ.filter (fun k : Fin K =>
              ¬ (A' k * n₀ + B' k).primeFactors.card < 44000),
              (A' k * n₀ + B' k).primeFactors.card :=
            sum_le_sum fun k hk => Nat.le_of_not_lt (mem_filter.mp hk).2
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
      (fun k => (A' k * n₀ + B' k).primeFactors.card < 44000)
    rw [card_fin] at htot
    change smallIdx.card + _ = K at htot
    have hK_val : K = 131072 := hK_def.symm
    omega
  have hcard_fin : Fintype.card (Fin 44000) < Fintype.card smallIdx := by simpa using hcard_gt
  obtain ⟨⟨i, _⟩, ⟨j, _⟩, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : smallIdx =>
      (⟨(A' x.1 * n₀ + B' x.1).primeFactors.card, (mem_filter.mp x.2).2⟩ : Fin 44000))
    hcard_fin
  have hij' : i ≠ j := fun h => hij (Subtype.ext h)
  have hcard_eq : (A' i * n₀ + B' i).primeFactors.card = (A' j * n₀ + B' j).primeFactors.card :=
    congr_arg Fin.val hfeq
  set t : ℕ := M * n₀ + t₀
  have ht1 : 1 ≤ t := by have : 0 < M * n₀ := Nat.mul_pos (by omega) hn₀_pos; omega
  have hrew_k : ∀ k : Fin K, A k * t + B k = A' k * n₀ + B' k := fun k => by
    rw [hA'_def, hB'_def]; dsimp only [t]; ring
  have hsq_all : ∀ k : Fin K, Squarefree (A' k * n₀ + B' k) := fun k => by
    by_contra hnsq; exact hn₀_nbad (Or.inl ⟨k, hnsq⟩)
  refine ⟨t, i, j, ht1, hij', (hrew_k i).symm ▸ hsq_all i, (hrew_k j).symm ▸ hsq_all j,
    by rw [hrew_k i, hrew_k j, hcard_eq], fun r hr q hqp hqp₀ hd => ?_⟩
  have hrew_r : r.1 * t + r.2 = (r.1 * M) * n₀ + (r.1 * t₀ + r.2) := by dsimp only [t]; ring
  exact hn₀_nbad (Or.inr ⟨r, hr, q, hqp, hqp₀, hrew_r ▸ hd⟩)


/-- Presieve `K` admissible linear forms modulo all primes `≤ Z₀` and all bad primes. -/
private lemma selberg_presieve {K Z₀ : ℕ} (_hK2 : 2 ≤ K) (hZ₀_ge2 : 2 ≤ Z₀)
    (A B : Fin K → ℕ) (Bad : Finset (ℕ × ℕ))
    (hA_pos : ∀ k, 0 < A k) (hcop_AB : ∀ k, Nat.Coprime (A k) (B k))
    (hdet_AB : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
    (hsmall_A : ∀ (k : Fin K) (q : ℕ), q.Prime → q ≤ K → q ∣ A k)
    (hBad_pos : ∀ r ∈ Bad, 0 < r.1) :
    ∃ (M t₀ : ℕ), 2 ≤ M ∧ Squarefree M ∧
      (∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M) ∧
      (∀ (p : ℕ) (k : Fin K) (n : ℕ), p.Prime → p ∣ M → ¬ p ∣ (A k * M) * n + (A k * t₀ + B k)) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ M →
        (∀ k, ¬ p ∣ A k * M) ∧
        ∀ i j, i ≠ j →
          ¬ (p : ℤ) ∣ (((A i * M : ℕ) : ℤ) * ((A j * t₀ + B j : ℕ) : ℤ) -
            ((A j * M : ℕ) : ℤ) * ((A i * t₀ + B i : ℕ) : ℤ))) ∧
      (∀ r ∈ Bad, ∀ p : ℕ, p.Prime → ¬ p ∣ M → ¬ p ∣ r.1 * M) := by
  let detProd : Finset ℕ := ((univ : Finset (Fin K × Fin K)).filter (fun p => p.1 ≠ p.2)).biUnion
    fun p => (Int.natAbs ((A p.1 : ℤ) * B p.2 - (A p.2 : ℤ) * B p.1)).primeFactors
  let aPrimes : Finset ℕ := (univ : Finset (Fin K)).biUnion fun k => (A k).primeFactors
  let badCPrimes : Finset ℕ := Bad.biUnion fun r => r.1.primeFactors
  let allExcl : Finset ℕ :=
    ((Icc 1 Z₀).filter Nat.Prime) ∪ detProd ∪ aPrimes ∪ badCPrimes
  have hallExcl_prime : ∀ p ∈ allExcl, p.Prime := by
    intro p hp
    simp only [allExcl, mem_union, mem_filter, detProd, aPrimes, badCPrimes, mem_biUnion] at hp
    rcases hp with ((⟨_, hpp⟩ | ⟨_, _, hpf⟩) | ⟨_, _, hpf⟩) | ⟨_, _, hpf⟩
    · exact hpp
    · exact (Nat.mem_primeFactors.mp hpf).1
    · exact (Nat.mem_primeFactors.mp hpf).1
    · exact (Nat.mem_primeFactors.mp hpf).1
  have hpresieve_local : ∀ p ∈ allExcl,
      ∃ r : ℕ, ∀ t : ℕ, t ≡ r [MOD p] → ∀ k : Fin K, ¬ p ∣ A k * t + B k := by
    intro p hp
    have hpp := hallExcl_prime p hp
    by_cases hpK : p ≤ K
    · refine ⟨0, fun t _ k hd => hpp.not_dvd_one ?_⟩
      have hpA := hsmall_A k p hpp hpK
      exact (hcop_AB k).gcd_eq_one ▸ Nat.dvd_gcd hpA
        ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpA t)).mpr hd)
    · push Not at hpK
      let bad : Finset ℕ := (univ : Finset (Fin K)).biUnion fun k =>
        (range p).filter fun r => p ∣ A k * r + B k
      have hlt : bad.card < (range p).card := by
        refine card_biUnion_le.trans_lt ?_
        have h1 : ∀ k ∈ (univ : Finset (Fin K)),
            ((range p).filter fun r => p ∣ A k * r + B k).card ≤ 1 := by
          intro k _
          refine card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
          have hd₁ := (mem_filter.mp hr₁).2
          by_cases hpA : p ∣ A k
          · exact absurd ((hcop_AB k).gcd_eq_one ▸ Nat.dvd_gcd hpA
              ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpA r₁)).mpr hd₁)) hpp.not_dvd_one
          · have hd₂ := (mem_filter.mp hr₂).2
            have hdiff : (p : ℤ) ∣ (A k : ℤ) * ((r₁ : ℤ) - r₂) := by
              have := dvd_sub (Int.natCast_dvd_natCast.mpr hd₁) (Int.natCast_dvd_natCast.mpr hd₂)
              rwa [show ((A k * r₁ + B k : ℕ) : ℤ) - (A k * r₂ + B k : ℕ) =
                (A k : ℤ) * ((r₁ : ℤ) - r₂) by push_cast; ring] at this
            have hdn : p ∣ A k * Int.natAbs ((r₁ : ℤ) - r₂) := by
              rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Int.natCast_natAbs]
              rw [← abs_of_nonneg (Int.natCast_nonneg (A k)), ← abs_mul, dvd_abs]; exact hdiff
            have hpr : p ∣ Int.natAbs ((r₁ : ℤ) - r₂) :=
              (hpp.coprime_iff_not_dvd.mpr hpA).dvd_of_dvd_mul_left hdn
            have hl₁ := mem_range.mp (mem_filter.mp hr₁).1
            have hl₂ := mem_range.mp (mem_filter.mp hr₂).1
            by_contra hne
            exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hpr) (by omega)
        calc ∑ k : Fin K, ((range p).filter fun r => p ∣ A k * r + B k).card
            ≤ ∑ _k : Fin K, 1 := sum_le_sum h1
          _ = K := by simp
          _ < (range p).card := by simpa using hpK
      obtain ⟨r₀, hr₀, hnb⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨r₀, fun t ht k hd => hnb ?_⟩
      have hmod : A k * t + B k ≡ A k * r₀ + B k [MOD p] := (ht.mul_left _).add_right _
      exact mem_biUnion.mpr ⟨k, mem_univ k, mem_filter.mpr ⟨hr₀,
        Nat.dvd_of_mod_eq_zero (hmod.symm.trans hd.modEq_zero_nat)⟩⟩
  let rP : ℕ → ℕ := fun p => if hp : p ∈ allExcl then Classical.choose (hpresieve_local p hp) else 0
  obtain ⟨t₀, ht₀⟩ := exists_crt_finset allExcl id rP
    (fun p hp => (hallExcl_prime p hp).pos)
    (fun p₁ hp₁ p₂ hp₂ hne => (hallExcl_prime p₁ hp₁).coprime_iff_not_dvd.mpr fun hd =>
      hne (((hallExcl_prime p₂ hp₂).dvd_iff_eq (hallExcl_prime p₁ hp₁).ne_one).mp hd).symm)
  let M : ℕ := ∏ p ∈ allExcl, p
  have h2_excl : 2 ∈ allExcl := mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hZ₀_ge2⟩, Nat.prime_two⟩)))
  have hM2 : 2 ≤ M := Nat.le_of_dvd (prod_pos fun p hp => (hallExcl_prime p hp).pos)
    (dvd_prod_of_mem id h2_excl)
  have hM_sq : Squarefree M := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun q hqp hq2 => ?_
    have hqm : q ∈ allExcl := by
      obtain ⟨s, hs, hds⟩ := (Prime.dvd_finsetProd_iff hqp.prime (g := fun x => x)).mp
        ((dvd_mul_left q q).trans hq2)
      rwa [← ((hallExcl_prime s hs).dvd_iff_eq hqp.ne_one).mp hds]
    have hMeq : M = q * ∏ s ∈ allExcl.erase q, s :=
      (mul_prod_erase allExcl (fun x => x) hqm).symm
    rw [hMeq] at hq2
    obtain ⟨s, hs, hds⟩ := (Prime.dvd_finsetProd_iff hqp.prime (g := fun x => x)).mp
      ((Nat.mul_dvd_mul_iff_left hqp.pos).mp hq2)
    exact (mem_erase.mp hs).1
      (((hallExcl_prime s (mem_erase.mp hs).2).dvd_iff_eq hqp.ne_one).mp hds)
  have hM_prime : ∀ p : ℕ, p.Prime → p ≤ Z₀ → p ∣ M := fun p hpp hle =>
    dvd_prod_of_mem id (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, hle⟩, hpp⟩))))
  let A' : Fin K → ℕ := fun k => A k * M
  let B' : Fin K → ℕ := fun k => A k * t₀ + B k
  have hno_M_dvd : ∀ (p : ℕ) (k : Fin K) (n : ℕ), p.Prime → p ∣ M → ¬ p ∣ A' k * n + B' k := by
    intro p k n hpp hpM
    obtain ⟨q, hq, hpdq⟩ := (Prime.dvd_finsetProd_iff hpp.prime (g := fun x => x)).mp hpM
    have hpeq : p = q := (((hallExcl_prime q hq).dvd_iff_eq hpp.ne_one).mp hpdq).symm
    subst hpeq
    have hrew : A' k * n + B' k = A k * (M * n + t₀) + B k := by dsimp only [A', B']; ring
    rw [hrew]
    have hmod : M * n + t₀ ≡ rP p [MOD p] := by
      rcases hpM with ⟨c, hc⟩
      have h1 : M * n + t₀ ≡ t₀ [MOD p] :=
        Nat.modEq_iff_dvd.mpr ⟨-(c * n : ℤ), by rw [hc]; push_cast; ring⟩
      have h2 : M * n + t₀ ≡ rP p [MOD p] := h1.trans (ht₀ p hq)
      exact h2
    exact Classical.choose_spec (hpresieve_local p hq) (M * n + t₀) (by dsimp only [rP] at hmod; rwa [dif_pos hq] at hmod) k
  have hA'_adm : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (∀ k, ¬ p ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i) := by
    intro p hpp hpM
    refine ⟨fun k hd => ?_, fun i j hij hd => ?_⟩
    · rcases hpp.dvd_mul.mp hd with hpA | hpM'
      · exact hpM (dvd_prod_of_mem id (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨k, mem_univ k, Nat.mem_primeFactors.mpr ⟨hpp, hpA, (hA_pos k).ne'⟩⟩))))
      · exact hpM hpM'
    · have hid : (A' i : ℤ) * B' j - (A' j : ℤ) * B' i =
          (M : ℤ) * ((A i : ℤ) * B j - (A j : ℤ) * B i) := by dsimp only [A', B']; push_cast; ring
      rw [hid] at hd
      have hdn : p ∣ M * Int.natAbs ((A i : ℤ) * B j - (A j : ℤ) * B i) := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Int.natCast_natAbs]
        rw [← abs_of_nonneg (Int.natCast_nonneg M), ← abs_mul, dvd_abs]; exact hd
      rcases hpp.dvd_mul.mp hdn with hpM' | hpD
      · exact hpM hpM'
      · have hne : (A i : ℤ) * B j - (A j : ℤ) * B i ≠ 0 := fun h0 =>
          hdet_AB i j hij (by exact_mod_cast sub_eq_zero.mp h0)
        exact hpM (dvd_prod_of_mem id (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩,
            Nat.mem_primeFactors.mpr ⟨hpp, hpD, (Int.natAbs_pos.mpr hne).ne'⟩⟩)))))
  have hbad_c_ndvd : ∀ r ∈ Bad, ∀ p : ℕ, p.Prime → ¬ p ∣ M → ¬ p ∣ r.1 * M := by
    intro r hr p hpp hpM hd
    rcases hpp.dvd_mul.mp hd with hpc | hpm
    · exact hpM (dvd_prod_of_mem id (mem_union_right _ (mem_biUnion.mpr
        ⟨r, hr, Nat.mem_primeFactors.mpr ⟨hpp, hpc, (hBad_pos r hr).ne'⟩⟩)))
    · exact hpM hpm
  exact ⟨M, t₀, hM2, hM_sq, hM_prime, hno_M_dvd, hA'_adm, hbad_c_ndvd⟩

/-- Unique linear-congruence root modulo `p ^ e` when `p ∤ a`. -/
private lemma exists_unique_root_prime_pow (p e a b : ℕ) (hpp : p.Prime) (hpa : ¬ p ∣ a) :
    ∃ r₀ < p ^ e, ∀ n : ℕ, p ^ e ∣ a * n + b ↔ n % (p ^ e) = r₀ := by
  have hcop : Nat.Coprime a (p ^ e) := (hpp.coprime_iff_not_dvd.mpr hpa).symm.pow_right e
  have hu := (ZMod.isUnit_iff_coprime a (p ^ e)).mpr hcop
  have hpe_pos : 0 < p ^ e := pow_pos hpp.pos e
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  let rz : ZMod (p ^ e) := hu.unit⁻¹ * (-(b : ZMod (p ^ e)))
  refine ⟨rz.val, ZMod.val_lt rz, fun n => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
  constructor
  · intro h0
    have hab : (a : ZMod (p ^ e)) * (n : ZMod (p ^ e)) = -(b : ZMod (p ^ e)) :=
      eq_neg_of_add_eq_zero_left h0
    have hnz : (n : ZMod (p ^ e)) = rz := by
      dsimp only [rz]; rw [← hab, ← mul_assoc]
      have hinv : (↑(hu.unit⁻¹) : ZMod (p ^ e)) * (a : ZMod (p ^ e)) = 1 := by
        calc (↑(hu.unit⁻¹) : ZMod (p ^ e)) * (a : ZMod (p ^ e))
            = (↑(hu.unit⁻¹) : ZMod (p ^ e)) * ↑hu.unit := by rw [IsUnit.unit_spec hu]
          _ = ↑(hu.unit⁻¹ * hu.unit) := (Units.val_mul _ _).symm
          _ = 1 := by rw [inv_mul_cancel, Units.val_one]
      rw [hinv, one_mul]
    have := congr_arg ZMod.val hnz
    rwa [ZMod.val_natCast] at this
  · intro hmod
    have hnz : (n : ZMod (p ^ e)) = rz := by
      rw [← ZMod.natCast_zmod_val rz, ← hmod, ZMod.natCast_mod]
    rw [hnz]; dsimp only [rz]
    rw [← mul_assoc]
    change (↑hu.unit * ↑(hu.unit⁻¹)) * (-(b : ZMod (p ^ e))) + (b : ZMod (p ^ e)) = 0
    rw [Units.mul_inv, one_mul, neg_add_cancel]

/-- Shifted Selberg second-moment upper bound along `n ≡ r₀ [MOD p ^ e]` for `p ∤ M`. -/
private lemma selberg_prime_mod_bound {K M X : ℕ} {R : ℝ} {A' B' : Fin K → ℕ}
    (_hK2 : 2 ≤ K) (hM_2K : ∀ q : ℕ, q.Prime → q ≤ 2 * K → q ∣ M)
    (hA'_adm : ∀ q : ℕ, q.Prime → ¬ q ∣ M →
      (∀ k, ¬ q ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (q : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i))
    (hR_ge4 : 4 ≤ R) (heta_out : ∀ s : ℕ, R < (s : ℝ) → etaLog R s = 0)
    (heta_shift_le1 : ∀ (p r : ℕ), |etaLog R r - etaLog R (p * r)| ≤ 1)
    (p e r₀ : ℕ) (hpp : p.Prime) (hpM : ¬ p ∣ M) (_he : 1 ≤ e) (hr₀ : r₀ < p ^ e)
    (hpg : p ∣ ∏ k : Fin K, (A' k * r₀ + B' k)) :
    ∑ n ∈ (Icc 1 X).filter (fun n => n % (p ^ e) = r₀),
      (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ ∏ k : Fin K, (A' k * n + B' k)),
        selbergLam K M R (etaLog R) d) ^ 2 ≤
      ((X : ℝ) / ((p ^ e : ℕ) : ℝ)) *
        (∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r) +
      R ^ 4 := by
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A' k * n + B' k)
  let w : ℕ → ℝ := fun n =>
    (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ g n),
      selbergLam K M R (etaLog R) d) ^ 2

  have hpK : K < p := by
    by_contra hle; push Not at hle
    exact hpM (hM_2K p hpp (by omega))
  have hM'_2K : ∀ q : ℕ, q.Prime → q ≤ 2 * K → q ∣ p * M :=
    fun q hqp hle => dvd_mul_of_dvd_right (hM_2K q hqp hle) p
  have hA'_pM : ∀ q : ℕ, q.Prime → ¬ q ∣ p * M →
      (∀ k, ¬ q ∣ A' k) ∧ ∀ i j, i ≠ j → ¬ (q : ℤ) ∣ ((A' i : ℤ) * B' j - (A' j : ℤ) * B' i) :=
    fun q hqp hq => hA'_adm q hqp fun h => hq (dvd_mul_of_dvd_right h p)
  have hrew : ∀ n ∈ (Icc 1 X).filter (fun n => n % (p ^ e) = r₀),
      w n = (∑ d ∈ (sieveSupp (p * M) R).filter (fun d => d ∣ g n),
        selbergLam K (p * M) R (fun r => etaLog R r - etaLog R (p * r)) d) ^ 2 := by
    intro n hn
    have hmod : n ≡ r₀ [MOD p] := by
      have h1 : n ≡ r₀ [MOD p ^ e] := by
        change n % p ^ e = r₀ % p ^ e
        rw [(mem_filter.mp hn).2, Nat.mod_eq_of_lt hr₀]
      exact h1.of_dvd (dvd_pow_self p (by omega))
    have hpgn : p ∣ g n := by
      rw [Prime.dvd_finsetProd_iff hpp.prime] at hpg ⊢
      rcases hpg with ⟨k, hk, hdk⟩
      have hm' : A' k * n + B' k ≡ A' k * r₀ + B' k [MOD p] := (hmod.mul_left _).add_right _
      exact ⟨k, hk, Nat.dvd_of_mod_eq_zero (hm'.trans hdk.modEq_zero_nat)⟩
    dsimp only [w]
    rw [selberg_weight_eq_of_prime_dvd (by omega) hpp hpM hpK (etaLog R) heta_out hpgn]
  rw [sum_congr rfl hrew]
  have hm := selberg_moment_approx (K := K) (M' := p * M) (X := X) (q := p ^ e) (r₀ := r₀)
    (R := R) (by omega) hM'_2K A' B' hA'_pM (pow_pos hpp.pos e) hr₀
    (fun q hqp hqd => Or.inl (by
      have hqp' : q = p := ((hpp.dvd_iff_eq hqp.ne_one).mp (hqp.dvd_of_dvd_pow hqd)).symm
      exact hqp' ▸ dvd_mul_right p M))
    (heta_shift_le1 p) (by linarith [hR_ge4])
  linarith [(abs_le.mp hm).2]

/-- Upper bound `< R ^ 12` on linear values `a * n + b` for `n ∈ Icc 1 X`, `X ≤ 2 * R ^ 11`. -/
private lemma linear_val_lt_pow12 {a b X n : ℕ} {R : ℝ} (_hR4 : 4 ≤ R)
    (hX_le : (X : ℝ) ≤ 2 * R ^ 11) (_ha : 4 * (a : ℝ) + 4 ≤ R) (_hb : 4 * (b : ℝ) + 4 ≤ R)
    (hn : n ∈ Icc 1 X) : ((a * n + b : ℕ) : ℝ) < R ^ 12 := by
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hn).2
  have hR11 : (1 : ℝ) ≤ R ^ 11 := one_le_pow₀ (by linarith)
  have h1 : (a : ℝ) * n ≤ (a : ℝ) * (2 * R ^ 11) :=
    mul_le_mul_of_nonneg_left (hnX.trans hX_le) (Nat.cast_nonneg a)
  have h2 : (b : ℝ) ≤ (b : ℝ) * R ^ 11 := le_mul_of_one_le_right (Nat.cast_nonneg b) hR11
  have h3 : (2 * (a : ℝ) + (b : ℝ)) < R := by
    linarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg a, show (0 : ℝ) ≤ b from Nat.cast_nonneg b]
  calc ((a * n + b : ℕ) : ℝ) = (a : ℝ) * n + (b : ℝ) := by push_cast; ring
    _ ≤ (2 * (a : ℝ) + (b : ℝ)) * R ^ 11 := by linarith
    _ < R * R ^ 11 := mul_lt_mul_of_pos_right h3 (pow_pos (by linarith) 11)
    _ = R ^ 12 := by ring

/-- **Main Selberg-Sieve Equal-ω Theorem**: among `K = 131072` admissible linear forms
`A k * t + B k`, there exist `t ≥ 1` and `i ≠ j` where both are squarefree with the same
number of prime factors, while every `(c, d) ∈ Bad` avoids `q ^ E₀` for all primes `q > p₀`. -/
theorem selberg_equal_omega
    (A B : Fin sieveDim → ℕ) (Bad : Finset (ℕ × ℕ)) (p₀ E₀ : ℕ)
    (hE₀ : 25 ≤ E₀)
    (hA_pos : ∀ k, 0 < A k) (hB_pos : ∀ k, 0 < B k)
    (hcop_AB : ∀ k, Nat.Coprime (A k) (B k))
    (hdet_AB : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
    (hsmall_A : ∀ k, ∀ q : ℕ, q.Prime → q ≤ sieveDim → q ∣ A k)
    (hBad_pos : ∀ r ∈ Bad, 0 < r.1)
    (hp₀_card : 32 * (Bad.card + 1) ≤ p₀)
    (hBad_val : ∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → ¬ q ^ (E₀ - 3) ∣ r.1) :
    ∃ (t : ℕ) (i j : Fin sieveDim),
      1 ≤ t ∧ i ≠ j ∧
      Squarefree (A i * t + B i) ∧ Squarefree (A j * t + B j) ∧
      (A i * t + B i).primeFactors.card = (A j * t + B j).primeFactors.card ∧
      (∀ r ∈ Bad, ∀ q : ℕ, q.Prime → p₀ < q → ¬ q ^ E₀ ∣ r.1 * t + r.2) := by
  classical
  generalize hK_def : sieveDim = K at *
  have hK2 : 2 ≤ K := by subst hK_def; simp [sieveDim]
  -- Step 1: Presieve all primes `≤ Z₀` and all primes dividing cross-determinants or `A k`
  let Z₀ : ℕ := max (max (512 * K ^ 4) (p₀ + 1)) (2048 * (Bad.card + 1) * (K + 1) ^ 2)
  have hZ₀_64 : 64 * K ^ 4 ≤ Z₀ := by
    have : 64 * K ^ 4 ≤ 512 * K ^ 4 := by omega
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hZ₀_512 : 512 * K ^ 4 ≤ Z₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hZ₀_p₀ : p₀ < Z₀ := lt_of_lt_of_le (Nat.lt_succ_self p₀)
    ((le_max_right _ _).trans (le_max_left _ _))
  have hZ₀_bad : 2048 * (Bad.card + 1) * (K + 1) ^ 2 ≤ Z₀ := le_max_right _ _
  have hZ₀_ge2 : 2 ≤ Z₀ :=
    (show 2 ≤ 512 * K ^ 4 by have := Nat.one_le_pow 4 K (by omega); omega).trans hZ₀_512
  obtain ⟨M, t₀, hM2, hM_sq, hM_prime, hno_M_dvd, hA'_adm, hbad_c_ndvd⟩ :=
    selberg_presieve hK2 hZ₀_ge2 A B Bad hA_pos hcop_AB hdet_AB hsmall_A hBad_pos
  have hM_2K : ∀ p : ℕ, p.Prime → p ≤ 2 * K → p ∣ M := fun p hpp hle =>
    hM_prime p hpp (hle.trans (by
      have : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K (by omega)
      nlinarith))
  let A' : Fin K → ℕ := fun k => A k * M
  let B' : Fin K → ℕ := fun k => A k * t₀ + B k
  -- Step 2: Choose large `R` and `X = ⌈R ^ 11⌉₊`
  obtain ⟨R₁, hR₁, hfirst⟩ := first_prime_sum_bound hK2 hM2 hZ₀_64 hM_prime
  obtain ⟨R₂, hR₂, hsecond⟩ := second_prime_sum_bound hK2 hM2 hZ₀_64 hM_prime
  obtain ⟨CJ, hCJ, hJ_lb⟩ := selbergJ_lower hK2 hM2 hZ₀_64 hM_prime
  obtain ⟨CT, hCT, hT_ap⟩ := coprimeDivSum_approx hM2 K (by omega)
  set α : ℝ := (Nat.totient M : ℝ) / M
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))
  let cJ : ℝ := (1 / 6 : ℝ) * α ^ K / ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2)
  have hcJ_pos : 0 < cJ := by positivity
  let cT : ℝ := α ^ K / (K.factorial : ℝ)
  let maxAB' : ℕ := max (univ.sup A') (univ.sup B')
  let maxBad' : ℕ := Bad.sup fun r => max (r.1 * M) (r.1 * t₀ + r.2)
  let L₀ : ℝ := max 4 (max (4 * (CJ + 1) * 2 ^ K / cJ) (4 * (CT + 1) * 2 ^ K / cT))
  obtain ⟨R, hR_ge1, hR_ge2, hR_ge4, hlogR_ge, hR_maxAB, hR_cJ, hR_16K⟩ :
      ∃ R : ℝ, R₁ ≤ R ∧ R₂ ≤ R ∧ 4 ≤ R ∧ L₀ ≤ Real.log R ∧
        4 * (maxAB' : ℝ) + 4 * (maxBad' : ℝ) + 16 ≤ R ∧
        64 * ((K : ℝ) + (Bad.card : ℝ) + 2) / cJ + 32 * (K : ℝ) ≤ R ∧
        32 * (K : ℝ) ≤ R := by
    let R0 : ℝ := max (max R₁ R₂)
      (max (Real.exp L₀)
        (max (4 * (maxAB' : ℝ) + 4 * (maxBad' : ℝ) + 16)
          (64 * ((K : ℝ) + (Bad.card : ℝ) + 2) / cJ + 32 * (K : ℝ))))
    have hr1 : R₁ ≤ R0 := (le_max_left _ _).trans (le_max_left _ _)
    have hr2 : R₂ ≤ R0 := (le_max_right _ _).trans (le_max_left _ _)
    have hre : Real.exp L₀ ≤ R0 := (le_max_left _ _).trans (le_max_right _ _)
    have hrm : 4 * (maxAB' : ℝ) + 4 * (maxBad' : ℝ) + 16 ≤ R0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hrc : 64 * ((K : ℝ) + (Bad.card : ℝ) + 2) / cJ + 32 * (K : ℝ) ≤ R0 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hnum_nn : (0 : ℝ) ≤ 64 * ((K : ℝ) + (Bad.card : ℝ) + 2) :=
      mul_nonneg (by norm_num) (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by norm_num))
    refine ⟨R0, hr1, hr2, hR₁.trans hr1, ?_, hrm, hrc, by linarith [div_nonneg hnum_nn hcJ_pos.le]⟩
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hre
  have hlogR_ge1 : 1 ≤ Real.log R := by
    have : (4 : ℝ) ≤ L₀ := le_max_left _ _; linarith
  have hlogR_pos : 0 < Real.log R := by linarith
  let J : ℝ := ∑ r ∈ sieveSupp M R, (etaLog R r) ^ 2 / selbergF K r
  have hJ_34 : (3 / 4 : ℝ) * cJ * (Real.log R) ^ K ≤ J := by
    have h1log : (1 + Real.log R) ^ (K - 1) ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) := by
      calc (1 + Real.log R) ^ (K - 1)
          ≤ (2 * Real.log R) ^ (K - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (2 : ℝ) ^ (K - 1) * (Real.log R) ^ (K - 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1))
              (by positivity)
    have hL' : 4 * (CJ + 1) * 2 ^ K ≤ cJ * Real.log R := (mul_comm (Real.log R) cJ) ▸
      (div_le_iff₀ hcJ_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hlogR_ge)
    have hpk : (Real.log R) ^ K = Real.log R * (Real.log R) ^ (K - 1) := by
      conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
    have herr : CJ * (1 + Real.log R) ^ (K - 1) ≤ (1 / 4 : ℝ) * cJ * (Real.log R) ^ K := by
      calc CJ * (1 + Real.log R) ^ (K - 1)
          ≤ (CJ * 2 ^ K) * (Real.log R) ^ (K - 1) := by
            have := mul_le_mul_of_nonneg_left h1log hCJ; linarith
        _ ≤ ((1 / 4 : ℝ) * cJ * Real.log R) * (Real.log R) ^ (K - 1) :=
            mul_le_mul_of_nonneg_right (by
              have h1' : 4 * (CJ * 2 ^ K) ≤ 4 * (CJ + 1) * 2 ^ K := by
                rw [show 4 * (CJ + 1) * (2 : ℝ) ^ K = 4 * (CJ * 2 ^ K) + 4 * 2 ^ K by ring]
                linarith [show (0 : ℝ) ≤ 2 ^ K by positivity]
              have h2' : 0 ≤ cJ * Real.log R := mul_nonneg hcJ_pos.le hlogR_pos.le
              linarith [h1'.trans hL', h2'])
              (by positivity)
        _ = (1 / 4 : ℝ) * cJ * (Real.log R) ^ K := by rw [hpk]; ring
    have heq : (1 / 6 : ℝ) * α ^ K * (Real.log R) ^ K /
        ((K.factorial : ℝ) * ((K : ℝ) + 1) ^ 2) = cJ * (Real.log R) ^ K := by
      dsimp only [cJ]; ring
    linarith [hJ_lb R hR_ge4]
  have hJ_half : (1 / 2 : ℝ) * cJ * (Real.log R) ^ K ≤ J :=
    (mul_le_mul_of_nonneg_right (by linarith [hcJ_pos]) (by positivity)).trans hJ_34
  have hJ_ge_cJ : (1 / 2 : ℝ) * cJ ≤ J := by
    have : (1 : ℝ) ≤ (Real.log R) ^ K := one_le_pow₀ hlogR_ge1
    exact (le_mul_of_one_le_right (by positivity) this).trans hJ_half
  have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_ge_cJ
  have hH_le_J : selbergH K M R ≤ 24 * ((K : ℝ) + 1) ^ 2 * J := by
    have h1log : (1 + Real.log R) ^ (K - 1) ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) := by
      calc (1 + Real.log R) ^ (K - 1)
          ≤ (2 * Real.log R) ^ (K - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (2 : ℝ) ^ (K - 1) * (Real.log R) ^ (K - 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ K * (Real.log R) ^ (K - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1))
              (by positivity)
    have hcT_pos : 0 < cT := by positivity
    have hL' : 4 * (CT + 1) * 2 ^ K ≤ cT * Real.log R := (mul_comm (Real.log R) cT) ▸
      (div_le_iff₀ hcT_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hlogR_ge)
    have hpk : (Real.log R) ^ K = Real.log R * (Real.log R) ^ (K - 1) := by
      conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
    have herr : CT * (1 + Real.log R) ^ (K - 1) ≤ (1 / 2 : ℝ) * cT * (Real.log R) ^ K := by
      calc CT * (1 + Real.log R) ^ (K - 1)
          ≤ (CT * 2 ^ K) * (Real.log R) ^ (K - 1) := by
            have := mul_le_mul_of_nonneg_left h1log hCT; linarith
        _ ≤ ((1 / 2 : ℝ) * cT * Real.log R) * (Real.log R) ^ (K - 1) :=
            mul_le_mul_of_nonneg_right (by
              have h1' : 4 * (CT * 2 ^ K) ≤ 4 * (CT + 1) * 2 ^ K := by
                rw [show 4 * (CT + 1) * (2 : ℝ) ^ K = 4 * (CT * 2 ^ K) + 4 * 2 ^ K by ring]
                linarith [show (0 : ℝ) ≤ 2 ^ K by positivity]
              have h2' : 0 ≤ cT * Real.log R := mul_nonneg hcT_pos.le hlogR_pos.le
              linarith [h1'.trans hL', h2'])
              (by positivity)
        _ = (1 / 2 : ℝ) * cT * (Real.log R) ^ K := by rw [hpk]; ring
    have h1 := (selbergH_bounds hK2 hZ₀_64 hM_prime (by linarith [hR_ge4] : (1 : ℝ) ≤ R)).2
    have h2 := (abs_le.mp (hT_ap R (by linarith [hR_ge4]))).2
    have hT_le : coprimeDivSum M K R ≤ (3 / 2 : ℝ) * cT * (Real.log R) ^ K := by
      have : α ^ K * (Real.log R) ^ K / K.factorial = cT * (Real.log R) ^ K := by
        dsimp only [cT]; ring
      linarith
    have hcTcJ : cT = 6 * ((K : ℝ) + 1) ^ 2 * cJ := by
      dsimp only [cT, cJ]
      have h1' : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hkf : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
      field_simp [h1', hkf]
    calc selbergH K M R ≤ 3 * cT * (Real.log R) ^ K := by linarith
      _ = 24 * ((K : ℝ) + 1) ^ 2 * ((3 / 4 : ℝ) * cJ * (Real.log R) ^ K) := by rw [hcTcJ]; ring
      _ ≤ 24 * ((K : ℝ) + 1) ^ 2 * J := mul_le_mul_of_nonneg_left hJ_34 (by positivity)
  let X : ℕ := ⌈R ^ 11⌉₊
  have hX_ge : R ^ 11 ≤ (X : ℝ) := Nat.le_ceil _
  have hX_le : (X : ℝ) ≤ 2 * R ^ 11 := by
    have h1 : (X : ℝ) ≤ R ^ 11 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ R ^ 11 := one_le_pow₀ (by linarith)
    linarith
  have hR_err : ((K : ℝ) + (Bad.card : ℝ) + 2) * R ^ 10 ≤ (1 / 32 : ℝ) * (X : ℝ) * J := by
    have hRb : 64 * ((K : ℝ) + (Bad.card : ℝ) + 2) / cJ ≤ R := by
      have := (hR_cJ : _ ≤ R)
      have : (0 : ℝ) ≤ 16 * (K : ℝ) := by positivity
      linarith
    have h1 : 64 * ((K : ℝ) + (Bad.card : ℝ) + 2) ≤ R * cJ := (div_le_iff₀ hcJ_pos).mp hRb
    have h2 : ((K : ℝ) + (Bad.card : ℝ) + 2) ≤ (1 / 32 : ℝ) * R * J := by nlinarith
    calc ((K : ℝ) + (Bad.card : ℝ) + 2) * R ^ 10
        ≤ ((1 / 32 : ℝ) * R * J) * R ^ 10 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 / 32 : ℝ) * R ^ 11 * J := by ring
      _ ≤ (1 / 32 : ℝ) * (X : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_ge (by norm_num)) hJ_pos.le
  let g : ℕ → ℕ := fun n => ∏ k : Fin K, (A' k * n + B' k)
  let w : ℕ → ℝ := fun n =>
    (∑ d ∈ (sieveSupp M R).filter (fun d => d ∣ g n),
      selbergLam K M R (etaLog R) d) ^ 2
  have hw_nn : ∀ n, 0 ≤ w n := fun _ => sq_nonneg _
  have heta_out : ∀ s : ℕ, R < (s : ℝ) → etaLog R s = 0 := fun s hs => by
    simp only [etaLog]; rw [if_neg (fun h => not_lt_of_ge h.2 hs)]
  have heta_shift_le1 : ∀ (p r : ℕ), |etaLog R r - etaLog R (p * r)| ≤ 1 := fun p r => by
    have h1 := etaLog_bounds (by linarith : 2 ≤ R) r
    have h2 := etaLog_bounds (by linarith : 2 ≤ R) (p * r)
    rw [abs_le]; constructor <;> linarith
  -- Bound 1: `S₁ = ∑_{n ∈ Icc 1 X} w n ≥ (7 / 8) * X * J`
  have hS₁ : (7 / 8 : ℝ) * (X : ℝ) * J ≤ ∑ n ∈ Icc 1 X, w n ∧
      ∑ n ∈ Icc 1 X, w n ≤ (17 / 16 : ℝ) * (X : ℝ) * J := by
    have hm := selberg_moment_approx (K := K) (M' := M) (X := X) (q := 1) (r₀ := 0) (R := R)
      (by omega) hM_2K A' B' hA'_adm zero_lt_one zero_lt_one
      (fun p hpp h1 => absurd h1 hpp.not_dvd_one) (abs_etaLog_le_one (show (2 : ℝ) ≤ R by linarith [hR_ge4]))
      (by linarith [hR_ge4])
    have hfilt : (Icc 1 X).filter (fun n => n % 1 = 0) = Icc 1 X :=
      filter_true_of_mem fun n _ => Nat.mod_one n
    rw [hfilt, Nat.cast_one, div_one] at hm
    have hlb : -R ^ 4 ≤ (∑ n ∈ Icc 1 X, w n) - (X : ℝ) * J := by simpa only [w, g, J] using (abs_le.mp hm).1
    have hub_m : (∑ n ∈ Icc 1 X, w n) - (X : ℝ) * J ≤ R ^ 4 := by simpa only [w, g, J] using (abs_le.mp hm).2
    have hR4 : R ^ 4 ≤ (1 / 32 : ℝ) * (X : ℝ) * J := by
      refine le_trans ?_ hR_err
      have hkb : (1 : ℝ) ≤ (K : ℝ) + (Bad.card : ℝ) + 2 := by
        linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K, show (0 : ℝ) ≤ (Bad.card : ℝ) from Nat.cast_nonneg Bad.card]
      calc R ^ 4 = 1 * R ^ 4 := (one_mul _).symm
        _ ≤ ((K : ℝ) + (Bad.card : ℝ) + 2) * R ^ 10 :=
            mul_le_mul hkb (pow_le_pow_right₀ (by linarith [hR_ge4]) (by omega))
              (pow_nonneg (by linarith [hR_ge4]) 4) (by linarith [hkb])
    have hXJ_nn : 0 ≤ (X : ℝ) * J := mul_nonneg (Nat.cast_nonneg X) hJ_pos.le
    exact ⟨by linarith, by linarith⟩
  have hprime_mod_bound := selberg_prime_mod_bound (X := X) hK2 hM_2K hA'_adm hR_ge4 heta_out heta_shift_le1
  -- Also coarse bound `∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p*r))^2 / selbergF K r ≤ selbergH K M R`
  have hJp_coarse : ∀ p : ℕ,
      ∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r ≤
        selbergH K M R := fun p => by
    calc ∑ r ∈ sieveSupp (p * M) R, (etaLog R r - etaLog R (p * r)) ^ 2 / selbergF K r
        ≤ ∑ r ∈ sieveSupp (p * M) R, 1 / selbergF K r := by
          apply sum_le_sum; intro r hr
          have hf_pos : 0 < selbergF K r := lt_of_lt_of_le zero_lt_one
            (selbergF_pos (by omega) hM_2K (mem_filter.mp hr).2.2.coprime_mul_left_right)
          have h1 : (etaLog R r - etaLog R (p * r)) ^ 2 ≤ 1 := by
            exact (sq_abs _).symm.trans_le (pow_le_one₀ (abs_nonneg _) (heta_shift_le1 p r))
          exact div_le_div_of_nonneg_right h1 hf_pos.le
      _ ≤ selbergH K M R := sum_le_sum_of_subset_of_nonneg
          (fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1,
            (mem_filter.mp hr).2.2.coprime_mul_left_right⟩)
          (fun r hr _ => div_nonneg zero_le_one
            (lt_of_lt_of_le zero_lt_one (selbergF_pos (by omega) hM_2K (mem_filter.mp hr).2.2)).le)
  have hex_root_pe := exists_unique_root_prime_pow
  -- Bound 2: Bad set weight `≤ (3 / 8) * X * J`
  let isBad : ℕ → Prop := fun n =>
    (∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)) ∨
    (∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧ q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2))
  have hR_bigAB : 4 * (maxAB' : ℝ) + 4 * (maxBad' : ℝ) + 16 ≤ R :=
    hR_maxAB
  have hlin_ub : ∀ (k : Fin K) (n : ℕ), n ∈ Icc 1 X → ((A' k * n + B' k : ℕ) : ℝ) < R ^ 12 :=
    fun k _ hn => linear_val_lt_pow12 hR_ge4 hX_le
      (by have : (A' k : ℝ) ≤ maxAB' := by exact_mod_cast (le_sup (f := A') (mem_univ k)).trans (le_max_left _ _)
          linarith [show (0 : ℝ) ≤ maxBad' from Nat.cast_nonneg _])
      (by have : (B' k : ℝ) ≤ maxAB' := by exact_mod_cast (le_sup (f := B') (mem_univ k)).trans (le_max_right _ _)
          linarith [show (0 : ℝ) ≤ maxBad' from Nat.cast_nonneg _]) hn
  have hbad_lin_ub : ∀ r ∈ Bad, ∀ n ∈ Icc 1 X,
      (((r.1 * M) * n + (r.1 * t₀ + r.2) : ℕ) : ℝ) < R ^ 12 :=
    fun r hr _ hn => linear_val_lt_pow12 hR_ge4 hX_le
      (by have : ((r.1 * M : ℕ) : ℝ) ≤ maxBad' := by
            exact_mod_cast (le_max_left _ _).trans (le_sup (f := fun r : ℕ × ℕ => max (r.1 * M) (r.1 * t₀ + r.2)) hr)
          linarith [show (0 : ℝ) ≤ maxAB' from Nat.cast_nonneg _])
      (by have : ((r.1 * t₀ + r.2 : ℕ) : ℝ) ≤ maxBad' := by
            exact_mod_cast (le_max_right _ _).trans (le_sup (f := fun r : ℕ × ℕ => max (r.1 * M) (r.1 * t₀ + r.2)) hr)
          linarith [show (0 : ℝ) ≤ maxAB' from Nat.cast_nonneg _]) hn
  -- Bound bad squarefree sum: `p ∈ (Z₀, R]` + `p ∈ (R, R^6]`
  have hBadSq : ∑ n ∈ (Icc 1 X).filter (fun n => ∃ k : Fin K, ¬ Squarefree (A' k * n + B' k)),
      w n ≤ (3 / 16 : ℝ) * (X : ℝ) * J :=
    selberg_bad_sq_bound hK2 hZ₀_512 (fun k => Nat.add_pos_right _ (hB_pos k)) hM_prime hM_2K hR_16K hno_M_dvd hA'_adm hR_ge4 hJ_pos hX_ge hX_le
      ((mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Bad.card : ℝ) from Nat.cast_nonneg Bad.card])
        (pow_nonneg (by linarith [hR_ge4]) 10)).trans hR_err)
      hw_nn (fun _ => rfl) rfl hH_le_J hprime_mod_bound hJp_coarse hex_root_pe hlin_ub
  -- Bound bad funnel sum: every prime `q > p₀` with `q ^ E₀ ∣ ...` satisfies `q ≤ ⌊R⌋₊`
  -- and determines a unique residue class mod `q ^ 2`.
  have hBadFun : ∑ n ∈ (Icc 1 X).filter
      (fun n => ∃ r ∈ Bad, ∃ q : ℕ, q.Prime ∧ p₀ < q ∧
        q ^ E₀ ∣ (r.1 * M) * n + (r.1 * t₀ + r.2)), w n ≤
      (3 / 16 : ℝ) * (X : ℝ) * J :=
    selberg_bad_fun_bound hK2 hE₀ hM2 hM_sq hp₀_card hZ₀_p₀ hZ₀_bad hBad_pos hBad_val
      hM_prime hM_2K hA'_adm hbad_c_ndvd hR_ge4 hJ_pos hX_ge hR_err hH_le_J heta_out rfl
      hprime_mod_bound hJp_coarse hex_root_pe hbad_lin_ub
  exact selberg_pigeonhole_finish hK_def hM2 (fun _ => rfl) (fun _ => rfl) hB_pos
    hno_M_dvd hA'_adm hR_ge4 hJ_pos hX_ge hw_nn hlin_ub hS₁.1 hS₁.2 hBadSq hBadFun
    (selberg_small_prime_bound hK2 hM_2K hA'_adm hR_ge4 hlogR_pos hJ_pos
      (Nat.cast_nonneg X) hw_nn heta_out
      ((mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Bad.card : ℝ) from Nat.cast_nonneg Bad.card])
        (pow_nonneg (by linarith [hR_ge4]) 10)).trans hR_err)
      hprime_mod_bound (hfirst R hR_ge1) (hsecond R hR_ge2))

end OeisA077214Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a077214.main := by
  intro M
  obtain ⟨M', A, B, Bad, p₀, E₀, hMM', hM'2, hE₀, hAp, hBp, hcop, hdet, hsm,
    hBp', hp₀c, hBv, hfin⟩ :=
    _root_.OeisA077214Proof.algebraic_setup _root_.OeisA077214Proof.sieveDim M
      (by simp [_root_.OeisA077214Proof.sieveDim])
  obtain ⟨t, i, j, ht, hij, hsqi, hsqj, hcard, hbad⟩ :=
    _root_.OeisA077214Proof.selberg_equal_omega A B Bad p₀ E₀ hE₀ hAp hBp hcop hdet hsm
      hBp' hp₀c hBv
  obtain ⟨x, hx, hA, hB, hC⟩ := hfin t i j ht hij hsqi hsqj hcard hbad
  obtain ⟨n, hn⟩ := _root_.OeisA077214Proof.funnel_gap (by omega) hx hA hB hC
  exact ⟨n, lt_of_le_of_lt hMM' hn⟩
