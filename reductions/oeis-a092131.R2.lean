import OMAStatements.S_oeis_a092131

-- Reduction oeis-a092131.R2 of A092131: Distance from 2^n to the next prime.
-- Credit: @yuka30240
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The exceptional prime in the reflection argument is P = k*2^m+1 itself.
For n = d*t-m the obstruction modulo q is (2^d)^t = 1-P. Restricting
to unit indices modulo M gives a test using orders only. A witness beyond
the finite sieve bound, or a power of two at k+1, bypasses that test.
An arithmetic progression then makes every smaller odd shift divisible
by the corresponding full value at the seed, even below the fourth root.

The other three estimates use only counts sifted to the fourth root.
An incidence of a larger divisor up to the square root accounts for
each surviving composite. A simultaneous earlier survivor accounts
for each possible earlier prime. The two upper bounds leave one eighth
of the count up to additive constants.

The four estimates are hypotheses. No prime distribution in these
exponential sequences is assumed as a theorem. The estimates together
would suffice even for arbitrarily large isolated exponents when k > 1.

The reflection issue is discussed in Helm, Moore, Samidoost and Woltman,
Resolution of the mixed Sierpinski problem, Integers 8 (2008), A61, p. 2.
Thanks to the earlier reflection notes on the desk, in particular those
by PetrouilFan and wzwzwz9394, and to Rickxscz for the gap lemma.
-/

namespace OMA.R_oeis_a092131_R2
open Finset OMA.S_oeis_a092131

/-- Only the case where k+1 is not a power of two and all witnesses are covered.
At a unit index t modulo M, a prime can obstruct at most M/e indices, where
e is the order of 2^d, and only when that order matches the reflected residue. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → (¬ ∃ c : ℕ, k+1 = 2^c) → (∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime) →
  ∀ B : ℕ, (∀ m : ℕ, 1 ≤ m → (k*2^m+1).Prime → k*2^m+1 ≤ B) →
    let F := (Icc 3 B).filter Nat.Prime
    ∃ m d M : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime ∧ m+2 ≤ d ∧ 1 < M ∧
      (2 : ZMod (k*2^m+1))^d ≠ 1 ∧
      (∀ q ∈ F, orderOf ((2 : ZMod q)^d) ∣ M) ∧
      (∑ q ∈ F, if orderOf ((2 : ZMod q)^d) = orderOf (-((k*2^m : ℕ) : ZMod q)) ∧
        1 < orderOf ((2 : ZMod q)^d) then M / orderOf ((2 : ZMod q)^d) else 0) < M.totient

/-- From local avoidance at every fixed bound, with all smaller shifts screened
out, to an unbounded count sifted to the fourth root, dropping all smaller shifts. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → (∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime) →
    (∀ B : ℕ, ∃ n : ℕ, B < n ∧ 2 ≤ n ∧ (∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ 2^n+k) ∧
      ∀ j : ℕ, j < k → Odd j → ∃ d : ℕ, 1 < d ∧ d ∣ 2^n+j ∧ d^4 ≤ 2^n+j) →
    ∀ K : ℕ, ∃ N : ℕ,
      let R := (Icc 2 N).filter (fun n => ∀ d ∈ (2^n+k).divisors, 1 < d → 2^n+k < d^4)
      K < R.card

/-- A one-offset estimate for divisor incidences in the fourth-root to
square-root band. The additive constant may depend on k. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → (∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime) →
    ∃ C : ℕ, ∀ N : ℕ,
      let R := (Icc 2 N).filter (fun n => ∀ d ∈ (2^n+k).divisors, 1 < d → 2^n+k < d^4)
      4 * (∑ n ∈ R, ((2^n+k).divisors.filter (fun d => 1 < d ∧ d^2 ≤ 2^n+k)).card)
        ≤ 3 * R.card + C

/-- A two-offset estimate for simultaneous fourth-root roughness. No primality
condition is imposed on either exponential value. -/
def H4 : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → (∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime) →
    ∃ C : ℕ, ∀ N : ℕ,
      let R := (Icc 2 N).filter (fun n => ∀ d ∈ (2^n+k).divisors, 1 < d → 2^n+k < d^4)
      8 * (∑ n ∈ R, ((range k).filter (fun j => Odd j ∧
        ∀ d ∈ (2^n+j).divisors, 1 < d → 2^n+j < d^4)).card) ≤ R.card + C

/-- A single residue class occupies at most M/e places in a complete period. -/
lemma residue_size {T : Finset ℕ} {M e : ℕ} (hM : 0 < M) (he : e ∣ M)
    (ht : ∀ i ∈ T, i < M) (hs : ∀ i ∈ T, ∀ j ∈ T, i ≡ j [MOD e]) :
    T.card ≤ M/e := by
  have hpos := Nat.pos_of_dvd_of_pos he hM
  have sub : T.image (fun i => i/e) ⊆ range (M/e) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    rw [mem_range, Nat.div_lt_iff_lt_mul hpos, Nat.div_mul_cancel he]
    exact ht i hi
  have hinj : Set.InjOn (fun i => i/e) ↑T := by
    intro i hi j hj hij
    have hh : i % e = j % e := hs i hi j hj
    change i/e = j/e at hij
    calc
      i = i%e + e*(i/e) := (Nat.mod_add_div i e).symm
      _ = j := by rw [hh, hij, Nat.mod_add_div]
  simpa only [card_image_iff.mpr hinj, card_range] using card_le_card sub

lemma coprime_index {t M : ℕ} (hM : 1 < M) (hc : M.Coprime t) : 0 < t := by
  by_contra! h
  apply hM.ne'
  exact hc.eq_one_of_dvd (by rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)

/-- The orbit of a generator at unit indices only visits elements of the same order.
A given element is hit at most once per period. -/
lemma unit_bound {G : Type} [Monoid G] [DecidableEq G] {M : ℕ} (x y : G) (hM : 1 < M)
    (he : orderOf x ∣ M) (hsep : y = 1 → x ≠ 1) :
    (((range M).filter fun t => M.Coprime t).filter fun t => x^t = y).card ≤
      if orderOf x = orderOf y ∧ 1 < orderOf x then M / orderOf x else 0 := by
  have hp : 0 < orderOf x := Nat.pos_of_dvd_of_pos he (by omega)
  have hfin := orderOf_pos_iff.mp hp
  split
  · apply residue_size (by omega) he
    · intro i hi
      exact mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    intro i hi j hj
    exact hfin.pow_eq_pow_iff_modEq.mp
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rename_i hbad
  apply Nat.le_zero.mpr
  by_contra! h
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨ht,hi⟩ := mem_filter.mp hi
  have hc := (mem_filter.mp ht).2
  have heq : orderOf x = orderOf y := by
    rw [← hi, orderOf_pow' _ (coprime_index hM hc).ne', (hc.of_dvd_left he).gcd_eq_one,
      Nat.div_one]
  apply hbad
  refine ⟨heq, ?_⟩
  by_contra! hle
  have hx := orderOf_eq_one_iff.mp (by omega : orderOf x = 1)
  exact hsep (by rw [← hi, hx, one_pow]) hx

/-- When a prime of the reflected family is the covering prime itself, its
residue after reflection is one. The period is chosen to move away from it. -/
lemma separate {k m d q : ℕ} (hp : (k*2^m+1).Prime) (hq : q.Prime)
    (hm : (2 : ZMod (k*2^m+1))^d ≠ 1) :
    -((k*2^m : ℕ) : ZMod q) = 1 → (2 : ZMod q)^d ≠ 1 := by
  intro h
  have hd : q ∣ k*2^m+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    exact add_eq_zero_iff_neg_eq.mpr h
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  subst q
  exact hm

lemma missed {M : ℕ} (F : Finset ℕ) (V : ℕ → Finset ℕ)
    (h : ∑ q ∈ F, (V q).card < M.totient) :
    ∃ t < M, M.Coprime t ∧ ∀ q ∈ F, t ∉ V q := by
  let U := (range M).filter fun t => M.Coprime t
  have hl : (F.biUnion V).card < U.card := card_biUnion_le.trans_lt h
  have hn : ¬ U ⊆ F.biUnion V := fun hs => hl.not_ge (card_le_card hs)
  obtain ⟨t,ht,hv⟩ := not_subset.mp hn
  exact ⟨t, mem_range.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2,
    fun q hq he => hv (mem_biUnion.mpr ⟨q,hq,he⟩)⟩

/-- A finite-order criterion for avoiding all the indicated primes. -/
lemma escape {F : Finset ℕ} {k m d M : ℕ} (hf : ∀ q ∈ F, q.Prime)
    (hp : (k*2^m+1).Prime) (hd : m+2 ≤ d) (hM : 1 < M)
    (hm : (2 : ZMod (k*2^m+1))^d ≠ 1)
    (he : ∀ q ∈ F, orderOf ((2 : ZMod q)^d) ∣ M)
    (hs : (∑ q ∈ F, if orderOf ((2 : ZMod q)^d) = orderOf (-((k*2^m : ℕ) : ZMod q)) ∧
      1 < orderOf ((2 : ZMod q)^d) then M / orderOf ((2 : ZMod q)^d) else 0) < M.totient) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ q ∈ F, ¬q ∣ 2^n+k := by
  let V := fun q : ℕ => ((range M).filter fun t => M.Coprime t).filter
    fun t => ((2 : ZMod q)^d)^t = -((k*2^m : ℕ) : ZMod q)
  have h : ∑ q ∈ F, (V q).card < M.totient :=
    lt_of_le_of_lt (sum_le_sum (fun q hq =>
      unit_bound _ _ hM (he q hq) (separate hp (hf q hq) hm))) hs
  obtain ⟨t,ht,hc,hv⟩ := missed F V h
  have hdt : m+2 ≤ d*t := hd.trans (Nat.le_mul_of_pos_right d (coprime_index hM hc))
  refine ⟨d*t-m, by omega, ?_⟩
  intro q hq hw
  apply hv q hq
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ht,hc⟩, ?_⟩
  have hw' : q ∣ 2^(d*t) + k*2^m := by
    have hx := dvd_mul_of_dvd_left hw (2^m)
    rw [add_mul, ← pow_add, Nat.sub_add_cancel (by omega : m ≤ d*t)] at hx
    exact hx
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_mul] at hw'
  exact eq_neg_of_add_eq_zero_left hw'

lemma shift {q b : ℕ} (hc : Nat.Coprime 2 q) (hq : 0 < q) (hb : q ≤ b) (a t : ℕ) :
    2^(a+b.factorial*t) ≡ 2^a [MOD q] := by
  obtain ⟨s,hs⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr hq) ((Nat.totient_le q).trans hb)
  rw [hs, Nat.mul_assoc, pow_add, pow_mul]
  simpa using ((Nat.ModEq.pow_totient hc).pow (s*t)).mul_left (2^a)

/-- Every smaller odd shift has the corresponding full value at the seed as a
proper divisor on this progression. The seed need not itself give a prime. -/
lemma carry {k a b : ℕ} (ha : 2 ≤ a) (hb : 2^a+k ≤ b) {t : ℕ} (ht : 0 < t)
    {j : ℕ} (hj : j < k) (ho : Odd j) :
    2^a+j ∣ 2^(a+b.factorial*t)+j ∧ ¬(2^(a+b.factorial*t)+j).Prime := by
  have hd : 2 ∣ 2^a := dvd_pow_self _ (by omega)
  have hc : Nat.Coprime 2 (2^a+j) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    exact ho.not_two_dvd_nat ((Nat.dvd_add_right hd).mp h)
  have hlt : 2^a+j < 2^(a+b.factorial*t)+j :=
    Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) (by
      have := Nat.mul_pos b.factorial_pos ht
      omega)) j
  have h := ((shift hc (by positivity) (by omega : 2^a+j ≤ b) a t).add_right j).dvd_iff
    (dvd_refl (2^a+j))
  have hdv := h.mpr (dvd_refl _)
  refine ⟨hdv, fun hp => ?_⟩
  have hne := Nat.one_lt_two_pow (n := a) (by omega)
  rcases (Nat.dvd_prime hp).mp hdv with h1 | h1 <;> omega

/-- The zero exponent already gives an odd-prime-free residue for k+1 a power
of two. Translate it to a positive exponent without changing any local residue. -/
lemma mersenne_seed {k c : ℕ} (he : k+1 = 2^c) (B : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ q : ℕ, q.Prime → 2 < q → q ≤ B → ¬q ∣ 2^a+k := by
  refine ⟨B.factorial*2, Nat.le_mul_of_pos_left _ B.factorial_pos, ?_⟩
  intro q hp hq hb hd
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr hq.ne
  have h : 2^(B.factorial*2) ≡ 1 [MOD q] := by simpa using shift hc hp.pos hb 0 2
  have hd' := ((h.add_right k).dvd_iff (dvd_refl q)).mp hd
  rw [Nat.add_comm, he] at hd'
  exact hq.ne' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd'))

/-- Reflection without the exceptional equality. An omitted witness prime
alone suffices to avoid the full finite set. -/
lemma outside {B k m : ℕ} (hp : (k*2^m+1).Prime) (hl : B < k*2^m+1) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ q : ℕ, q.Prime → 2 < q → q ≤ B → ¬q ∣ 2^a+k := by
  let u := B.factorial*(m+2)
  have hu : m+2 ≤ u := Nat.le_mul_of_pos_left _ B.factorial_pos
  refine ⟨u-m, by omega, ?_⟩
  intro q hq h2 hb hw
  have hc : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr h2.ne
  have he : 2^u ≡ 1 [MOD q] := by simpa [u] using shift hc hq.pos hb 0 (m+2)
  have hd : q ∣ 2^u + k*2^m := by
    have hx := dvd_mul_of_dvd_left hw (2^m)
    rw [add_mul, ← pow_add, Nat.sub_add_cancel (by omega : m ≤ u)] at hx
    exact hx
  have h := ((he.add_right (k*2^m)).dvd_iff (dvd_refl q)).mp hd
  rw [Nat.add_comm] at h
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  omega

lemma large_shift {B k a : ℕ} (ha : 2 ≤ a)
    (hf : ∀ q : ℕ, q.Prime → 2 < q → q ≤ B → ¬q ∣ 2^a+k)
    (hk : Odd k) :
    ∃ n : ℕ, B < n ∧ 2 ≤ n ∧ (∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ 2^n+k) ∧
      ∀ j : ℕ, j < k → Odd j →
      ∃ d : ℕ, 1 < d ∧ d ∣ 2^n+j ∧ d^4 ≤ 2^n+j := by
  let b := B+2^a+k
  let t := 4*b+1
  let n := a+b.factorial*t
  have ht : 0 < t := Nat.succ_pos _
  have htn : t ≤ n := (Nat.le_mul_of_pos_left t b.factorial_pos).trans
    (Nat.le_add_left _ a)
  have hb : 2^a+k ≤ b := by unfold b; omega
  have hB : B ≤ b := (Nat.le_add_right B (2^a)).trans (Nat.le_add_right _ k)
  have hn : 2 ≤ n := ha.trans (Nat.le_add_right a _)
  refine ⟨n, by unfold t at htn; omega, hn, ?_, ?_⟩
  · intro q hq hqb hqk
    by_cases hq2 : 2 = q
    · subst q
      exact hk.not_two_dvd_nat ((Nat.dvd_add_right (dvd_pow_self 2
        (by omega : n ≠ 0))).mp hqk)
    have hc := (Nat.coprime_primes Nat.prime_two hq).mpr hq2
    have hx := shift hc hq.pos (hqb.trans hB) a t
    exact hf q hq (lt_of_le_of_ne hq.two_le hq2) hqb
      (((hx.add_right k).dvd_iff (dvd_refl q)).mp hqk)
  intro j hj ho
  have hd : 2^a+j ≤ 2^b := (show 2^a+j ≤ b by omega).trans Nat.lt_two_pow_self.le
  refine ⟨2^a+j, (Nat.one_lt_two_pow (by omega : a ≠ 0)).trans_le (Nat.le_add_right _ _),
    (carry ha hb ht hj ho).1, ?_⟩
  have hnp : b*4 ≤ n := by unfold t at htn; omega
  calc
    _ ≤ (2^b)^4 := Nat.pow_le_pow_left hd _
    _ = 2^(b*4) := (pow_mul _ _ _).symm
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) hnp
    _ ≤ _ := Nat.le_add_right _ _

/-- Either some prime witness lies beyond the sieve, or only the exceptional
order inequality is needed. In both cases all smaller shifts can be handled. -/
lemma local_sift (h : H1) {k : ℕ} (hk : 1 < k) (ho : Odd k)
    (hw : ∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 2 ≤ n ∧ (∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ 2^n+k) ∧
      ∀ j : ℕ, j < k → Odd j →
      ∃ d : ℕ, 1 < d ∧ d ∣ 2^n+j ∧ d^4 ≤ 2^n+j := by
  by_cases hm : ∃ c : ℕ, k+1 = 2^c
  · obtain ⟨c,hc⟩ := hm
    obtain ⟨a,ha,hf⟩ := mersenne_seed hc B
    exact large_shift ha hf ho
  by_cases hB : ∀ m : ℕ, 1 ≤ m → (k*2^m+1).Prime → k*2^m+1 ≤ B
  · obtain ⟨m,d,M,_,hp,hd,hM,hm,he,hs⟩ := h k hk ho hm hw B hB
    obtain ⟨a,ha,hf⟩ := escape (fun _ hq => (mem_filter.mp hq).2) hp hd hM hm he hs
    exact large_shift ha (fun q hq h2 hb => hf q
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,hb⟩,hq⟩)) ho
  push Not at hB
  obtain ⟨m,_,hp,hl⟩ := hB
  obtain ⟨a,ha,hf⟩ := outside hp hl
  exact large_shift ha hf ho

lemma no_small_factor {w : ℕ} (hw : 1 < w)
    (h : (w.divisors.filter (fun d => 1 < d ∧ d^2 ≤ w)).card = 0) : w.Prime := by
  by_contra hn
  have he : w.minFac ∈ w.divisors := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,by omega⟩
  have hc : 0 < (w.divisors.filter (fun d => 1 < d ∧ d^2 ≤ w)).card :=
    card_pos.mpr ⟨w.minFac, mem_filter.mpr ⟨he, (Nat.minFac_prime hw.ne').one_lt,
      Nat.minFac_sq_le_self (by omega) hn⟩⟩
  omega

lemma prime_survives {w : ℕ} (hp : w.Prime) :
    ∀ d ∈ w.divisors, 1 < d → w < d^4 := by
  intro d hd h1
  have he := (Nat.dvd_prime hp).mp (Nat.mem_divisors.mp hd).1
  rcases he with he | rfl
  · omega
  simpa using Nat.pow_lt_pow_right h1 (by decide : 1 < 4)

/-- The slack is one eighth of R, up to two additive constants. -/
lemma clear_index (R : Finset ℕ) (f g : ℕ → ℕ) {C D : ℕ}
    (hR : 2*C+D < R.card) (hf : 4*(∑ n ∈ R, f n) ≤ 3*R.card+C)
    (hg : 8*(∑ n ∈ R, g n) ≤ R.card+D) :
    ∃ n ∈ R, f n = 0 ∧ g n = 0 := by
  by_contra! he
  have h : R.card ≤ (∑ n ∈ R, f n) + (∑ n ∈ R, g n) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _n ∈ R, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun n hn => by
        specialize he n hn
        omega
  omega

lemma no_earlier {k n : ℕ}
    (h : ((range k).filter (fun j => Odd j ∧
      ∀ d ∈ (2^n+j).divisors, 1 < d → 2^n+j < d^4)).card = 0) :
    ∀ j : ℕ, j < k → Odd j → ¬ (2^n+j).Prime := by
  intro j hj ho hp
  have he := card_eq_zero.mp h
  have hm : j ∈ ((range k).filter (fun j => Odd j ∧
      ∀ d ∈ (2^n+j).divisors, 1 < d → 2^n+j < d^4)) :=
    mem_filter.mpr ⟨mem_range.mpr hj, ho, prime_survives hp⟩
  rw [he] at hm
  exact notMem_empty _ hm

-- The last step is Rickxscz's gap lemma from the original reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad30327ae240c0f6206cb99a632f2f101bc2673a/reductions/oeis-a092131.R1.lean#L50-L70 (via LTS Wiki)
lemma a_eq_of_gap {n k : ℕ} (hn : 2 ≤ n) (hp : (2 ^ n + k).Prime)
    (hcomp : ∀ j : ℕ, j < k → Odd j → ¬ (2 ^ n + j).Prime) : a n = k := by
  unfold a nextPrime
  suffices hfind : Nat.find (Nat.exists_infinite_primes (2 ^ n)) = 2 ^ n + k by
    rw [hfind, Nat.add_sub_cancel_left]
  rw [Nat.find_eq_iff]
  refine ⟨⟨Nat.le_add_right _ _, hp⟩, ?_⟩
  intro m hm ⟨hle, hmprime⟩
  have hjlt : m - 2 ^ n < k := by omega
  have hm_eq : 2 ^ n + (m - 2 ^ n) = m := by omega
  rcases Nat.even_or_odd (m - 2 ^ n) with ⟨t, ht⟩ | hodd
  · have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2m : 2 ∣ m := by
      rw [← hm_eq, ht, ← two_mul]
      exact dvd_add h2pow (dvd_mul_right 2 t)
    have hm2 : m = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmprime).mp h2m).symm
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · exact hcomp (m - 2 ^ n) hjlt hodd (hm_eq.symm ▸ hmprime)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a092131.main := by
  intro h1 h2 h3 h4 k ho hns
  have hw : ∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime := by
    by_contra! hh
    exact hns ⟨ho,hh⟩
  have hp := ho.pos
  by_cases hk : 1 < k
  · obtain ⟨C,hC⟩ := h3 k hk ho hw
    obtain ⟨D,hD⟩ := h4 k hk ho hw
    obtain ⟨N,hN⟩ := h2 k hk ho hw (local_sift h1 hk ho hw) (2*C+D)
    let R := (Icc 2 N).filter (fun n => ∀ d ∈ (2^n+k).divisors, 1 < d → 2^n+k < d^4)
    let f := fun n : ℕ => ((2^n+k).divisors.filter (fun d => 1 < d ∧ d^2 ≤ 2^n+k)).card
    let g := fun n : ℕ => ((range k).filter (fun j => Odd j ∧
      ∀ d ∈ (2^n+j).divisors, 1 < d → 2^n+j < d^4)).card
    obtain ⟨n,hn,hf,hg⟩ := clear_index R f g hN (hC N) (hD N)
    have ha := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hgt : 1 < 2^n+k := hk.trans_le (Nat.le_add_left _ _)
    exact ⟨n, by omega, a_eq_of_gap ha (no_small_factor hgt hf) (no_earlier hg)⟩
  have he : k = 1 := by omega
  subst k
  exact ⟨2,by decide,a_eq_of_gap (by decide) (by decide) (fun j hj h => by
    have := h.pos
    omega)⟩

end OMA.R_oeis_a092131_R2
