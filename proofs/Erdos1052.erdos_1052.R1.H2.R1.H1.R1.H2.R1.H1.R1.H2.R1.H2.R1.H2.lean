import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2

Hypothesis H2 of the reduction `...H2.R1`: in this branch the number of distinct prime factors of
`n` is uniformly bounded.

The branch is in fact empty, so `K = 0` works. The merged parent step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2` (proofs/...H2.lean, by @Jiho Lee)
derives `False` from exactly the hypotheses below (its `kill_z5_e2`): an exact branch-and-bound
search tree over the set `P` of simple odd primes, tracking a known subset `X ⊆ P` and threshold `N`
such that every prime in `P` below `N` belongs to `X`. Starting from `X = [3, 7, 13]` and `N = 11`:
- `up_kill` rules out `X` when its weight alone reaches `2`;
- `up_jump` advances `N` directly to `N'` whenever any single prime below `N'` would push the weight
  of `X` to at least `2`;
- `extend` advances `N` to `N' < 2 * N` by ruling out all candidate primes `2 ^ i * 5 ^ j * d - 1`
  in `[N, N')` (with `d` a product of distinct open primes in `X`) via explicit composite factors;
- `low_kill` rules out states where the weight of `X` times the path bound over open primes
  (with per-open lower bound `max N (2 * c - 1)`), remaining ledger of `5` (at most `1` since
  `5 ∣ 2 ^ a + 1` already supplies one factor of `5`), and Mersenne tail bound (using the next
  Mersenne prime `≥ N`) falls strictly below `2 * 2 ^ 43 / (2 ^ 43 + 1)`.

Proofs are not importable modules, so the parent's development is reproduced here verbatim
(credited to @Jiho Lee); only the final theorem is new: it feeds the two extra hypotheses of this
step to `kill_z5_e2` and eliminates, so `n.primeFactors.card ≤ 0`.
-/

namespace OMA.P_Erdos1052_z5_e2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime
  five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. Computable checks and certificate tree.

def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 * succProd X) % 25 == 0 then 0 else 1

def nextMersenne (N : ℕ) : ℕ :=
  if N ≤ 3 then 3
  else if N ≤ 7 then 7
  else if N ≤ 31 then 31
  else if N ≤ 127 then 127
  else if N ≤ 8191 then 8191
  else if N ≤ 131071 then 131071
  else if N ≤ 524287 then 524287
  else if N ≤ 2147483647 then 2147483647
  else N

def openNum (X : List ℕ) (N : ℕ) : ℕ :=
  ((opens X).map (fun c => max N (2 * c - 1) + 1)).prod

def openDen (X : List ℕ) (N : ℕ) : ℕ :=
  ((opens X).map (fun c => max N (2 * c - 1) - 1)).prod

def candOk (X F : List ℕ) (N N' v : ℕ) : Bool :=
  decide (v < N) || decide (N' ≤ v) || decide (v ∈ X) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

def checkDoubles (X F : List ℕ) (N N' : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, cur =>
    if N' < cur then true
    else candOk X F N N' (cur - 1) && checkDoubles X F N N' fuel (2 * cur)

def winOk (X F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) && decide (N' < 2 ^ 40) &&
    (subProds (opens X)).all (fun d => [0, 1].all (fun j =>
      (5 ^ j * succProd X) % 25 == 0 ||
        checkDoubles X F N N' 40 (2 * (5 ^ j * d))))

def upOk (X : List ℕ) : Bool := decide (2 * 25 * X.prod ≤ 26 * succProd X)

def upJumpOk (X : List ℕ) (N N' : ℕ) : Bool :=
  decide (N ≤ N') && decide (1 ≤ N') &&
    decide (2 * 25 * X.prod * (N' - 1) ≤ 26 * succProd X * N')

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  let M := nextMersenne N
  let L := ledgerLeft X
  decide (5 ≤ N) &&
    decide ((2 ^ 43 + 1) * 26 * succProd X * openNum X N * (N + 1) ^ L * (M + 1) <
      2 * 2 ^ 43 * 25 * X.prod * openDen X N * (N - 1) ^ L * (M - 3))

inductive ProofTree where
  | up
  | low
  | led
  | jump (N' : ℕ) (t : ProofTree)
  | ext (N' : ℕ) (F : List ℕ) (t : ProofTree)
  | br (p : ℕ) (F : List ℕ) (t1 t2 : ProofTree)

def checkTree (X : List ℕ) (N : ℕ) : ProofTree → Bool
  | .up => upOk X
  | .low => lowOk X N
  | .led => decide (succProd X % 25 = 0)
  | .jump N' t => upJumpOk X N N' && checkTree X N' t
  | .ext N' F t => winOk X F N N' && checkTree X N' t
  | .br p F t1 t2 =>
    decide (N ≤ p) && decide (p ∉ X) && winOk X F N p &&
      checkTree (p :: X) (p + 1) t1 && checkTree X (p + 1) t2

-- Section 2. Context and state.

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 26 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  h13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  led : ¬ 5 ^ 2 ∣ ∏ p ∈ P, (p + 1)
  hm : 43 ≤ m

def St (P : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl_step {P : Finset ℕ} {X : List ℕ} {p : ℕ} (h : St P X p) (hp : p ∈ P) (hpX : p ∉ X) :
    St P (p :: X) (p + 1) := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hpX, hXn⟩, fun q hq hqp => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact hXP x hx
  · by_cases hlt : q < p
    · exact List.mem_cons_of_mem _ (hcl q hq hlt)
    · have : q = p := by omega
      subst this
      exact List.mem_cons_self

theorem excl_step {P : Finset ℕ} {X : List ℕ} {p : ℕ} (h : St P X p) (hp : p ∉ P) :
    St P X (p + 1) := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  refine ⟨hXP, hXn, fun q hq hqp => ?_⟩
  have hne : q ≠ p := fun e => hp (e ▸ hq)
  exact hcl q hq (by omega)

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h13, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem checkDoubles_spec (X F : List ℕ) (N N' : ℕ) :
    ∀ fuel cur, checkDoubles X F N N' fuel cur = true →
      ∀ k < fuel, 2 ^ k * cur ≤ N' → candOk X F N N' (2 ^ k * cur - 1) = true
  | 0, _, _, _, hk, _ => by omega
  | fuel + 1, cur, hchk, k, hk, hle => by
    unfold checkDoubles at hchk
    split_ifs at hchk with hgt
    · have h1 : cur ≤ 2 ^ k * cur := Nat.le_mul_of_pos_left cur (by positivity)
      omega
    · rw [Bool.and_eq_true] at hchk
      rcases k with _ | k
      · simpa using hchk.1
      · have hle' : 2 ^ k * (2 * cur) ≤ N' := by
          have : 2 ^ (k + 1) * cur = 2 ^ k * (2 * cur) := by rw [pow_succ]; ring
          omega
        have := checkDoubles_spec X F N N' fuel (2 * cur) hchk.2 k (by omega) hle'
        rwa [show 2 ^ (k + 1) * cur = 2 ^ k * (2 * cur) by rw [pow_succ]; ring]

private lemma not_prime_of_dvd_between {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega

theorem mersenne_ge {q N : ℕ} (hq : q.Prime) (hpow : ∃ k, q + 1 = 2 ^ k) (hN : N ≤ q) :
    nextMersenne N ≤ q := by
  by_cases hbig : 2147483647 ≤ q
  · unfold nextMersenne
    split_ifs <;> omega
  · obtain ⟨k, hk⟩ := hpow
    have hk31 : k < 31 := by
      by_contra hge
      have h1 : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      omega
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hcases : q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
      interval_cases k
      · norm_num at hq_eq; subst hq_eq; norm_num at hq
      · norm_num at hq_eq; subst hq_eq; norm_num at hq
      · omega
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 23) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 47) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 31) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 233) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
    unfold nextMersenne
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem nextMersenne_ge_five {N : ℕ} (hN : 5 ≤ N) : 5 ≤ nextMersenne N := by
  unfold nextMersenne
  split_ifs <;> omega

-- Section 4. Window extension and kills.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {N N' : ℕ}
    (h : St P X N) (hchk : winOk X F N N' = true) : St P X N' := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  refine ⟨hXP, hXn, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hN2, hN40⟩, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun h5 => hd (h5 ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hc5⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hc5 p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun h13 => C.h13 p hp (h13 ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hc5 p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hc5⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hc5 p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hj2 : j < 2 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 2 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hi40 : i ≤ 40 := by
    by_contra hi
    have h1 : 2 ^ 41 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ i ≤ p + 1 := by
      rw [hiu]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0)
    norm_num at h1 hN40
    omega
  have h1 := hall d hmem j (by interval_cases j <;> decide)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · have h2 : 5 ^ 2 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · have hcur : 2 ^ (i - 1) * (2 * (5 ^ j * d)) = p + 1 := by
      have : 2 ^ (i - 1) * 2 = 2 ^ i := by
        rw [← pow_succ, Nat.sub_add_cancel hi1]
      calc 2 ^ (i - 1) * (2 * (5 ^ j * d)) = (2 ^ (i - 1) * 2) * (5 ^ j * d) := by ring
        _ = 2 ^ i * (5 ^ j * d) := by rw [this]
        _ = p + 1 := by rw [← hjd, ← hiu]
    have h2 := checkDoubles_spec X F N N' 40 (2 * (5 ^ j * d)) h1 (i - 1) (by omega) (by omega)
    rw [hcur, show p + 1 - 1 = p by omega] at h2
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2
    rcases h2 with ((h2 | h2) | h2) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · exact hpN h2
    · omega
    · exact hpX h2
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 25 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
            (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem up_jump {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N N' : ℕ}
    (h : St P X N) (hchk : upJumpOk X N N' = true) : St P X N' := by
  simp only [upJumpOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hNN', hN'1⟩, hnum⟩ := hchk
  obtain ⟨hXP, hXn, hcl⟩ := h
  refine ⟨hXP, hXn, fun p hp hpN' => ?_⟩
  by_contra hpX
  obtain ⟨k, rfl⟩ : ∃ k, N' = k + 1 := ⟨N' - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hnum
  have hp_le : p * (k + 1) ≤ (p + 1) * k := by nlinarith
  have hmul : 2 * 25 * (p * X.prod) * (k + 1) ≤ 26 * ((p + 1) * succProd X) * (k + 1) :=
    calc 2 * 25 * (p * X.prod) * (k + 1)
        = 2 * 25 * X.prod * (p * (k + 1)) := by ring
      _ ≤ 2 * 25 * X.prod * ((p + 1) * k) := Nat.mul_le_mul_left _ hp_le
      _ = (2 * 25 * X.prod * k) * (p + 1) := by ring
      _ ≤ (26 * succProd X * (k + 1)) * (p + 1) := Nat.mul_le_mul_right _ hnum
      _ = 26 * ((p + 1) * succProd X) * (k + 1) := by ring
  have hup : 2 * 25 * (p :: X).prod ≤ 26 * succProd (p :: X) := by
    simp only [List.prod_cons, succProd, List.map_cons]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hst : St P (p :: X) N :=
    ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact hXP x hx,
      List.nodup_cons.mpr ⟨hpX, hXn⟩,
      fun q hq hqN => List.mem_cons_of_mem _ (hcl q hq hqN)⟩
  exact up_kill C hst (decide_eq_true hup)

theorem led_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X N) (hchk : decide (succProd X % 25 = 0) = true) : False := by
  obtain ⟨hXP, hXn, -⟩ := h
  have h25 : 5 ^ 2 ∣ succProd X := Nat.dvd_of_mod_eq_zero (decide_eq_true_eq.mp hchk)
  have h1 := prod_mul_dvd hXP hXn (T := ∅) (Finset.empty_subset _) (fun _ hq => absurd hq (Finset.notMem_empty _))
  rw [Finset.prod_empty, one_mul] at h1
  exact C.led (h25.trans h1)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 26 * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * 25 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem open_prod_eq {N : ℕ} (hN : 5 ≤ N) : ∀ l : List ℕ,
    (l.map (fun c => (((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1))).prod =
      (((l.map (fun c => max N (2 * c - 1) + 1)).prod : ℕ) : ℚ) /
        (((l.map (fun c => max N (2 * c - 1) - 1)).prod : ℕ) : ℚ)
  | [] => by simp
  | c :: t => by
    have ih := open_prod_eq hN t
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    set m := max N (2 * c - 1)
    have hm : 5 ≤ m := le_trans hN (le_max_left _ _)
    have hsub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm1 : (0 : ℚ) < (m : ℚ) - 1 := by
      have : (5 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    have hdt : (0 : ℚ) < (((t.map (fun c => max N (2 * c - 1) - 1)).prod : ℕ) : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
        have : 5 ≤ max N (2 * x - 1) := le_trans hN (le_max_left _ _)
        omega)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]
    field_simp

theorem final_ineq {S Pi ON OD N M L : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M) (hPi : 0 < Pi) (hOD : 0 < OD)
    (h : (2 ^ 43 + 1) * 26 * S * ON * (N + 1) ^ L * (M + 1) <
      2 * 2 ^ 43 * 25 * Pi * OD * (N - 1) ^ L * (M - 3)) :
    (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) * ((S : ℚ) / Pi) *
      (((ON : ℚ) / OD) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ L * (((M : ℚ) + 1) / ((M : ℚ) - 3))) < 2 := by
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hM3 : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ M)]; norm_num
  rw [hN1, hM3] at hq
  have hNq : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hODq : (0 : ℚ) < OD := by exact_mod_cast hOD
  have hNm1 : (0 : ℚ) < (N : ℚ) - 1 := by linarith
  have hMm3 : (0 : ℚ) < (M : ℚ) - 3 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) * ((S : ℚ) / Pi) *
      (((ON : ℚ) / OD) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ L * (((M : ℚ) + 1) / ((M : ℚ) - 3))) =
      (((2 : ℚ) ^ 43 + 1) * 26 * S * ON * ((N : ℚ) + 1) ^ L * ((M : ℚ) + 1)) /
        (2 ^ 43 * 25 * Pi * OD * ((N : ℚ) - 1) ^ L * ((M : ℚ) - 3)) := by
    rw [div_pow]
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hn5 : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hn5 hcN, C.s1 _ hc hc2 (hn5 hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hc5, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hc5 q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hc5, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun h13 => C.h13 q hqP (h13 ▸ (hg q).1)) fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc5 q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  -- class A: per-open lower bound max N (2 * c - 1)
  have hAinj : Set.InjOn g (R.filter (fun q => g q ≠ 1) : Set ℕ) := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hc5, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hc5 q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hAimg : (R.filter (fun q => g q ≠ 1)).image g ⊆ (opens X).toFinset := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hqR h1)
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (openNum X N : ℚ) / (openDen X N : ℚ) := by
    have hstep1 : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ q ∈ R.filter (fun q => g q ≠ 1),
          ((((max N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max N (2 * g q - 1) : ℕ) : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, -, -, -, h2⟩ := hgp q (hRP q hqR) h1
      have hqN := hQN q (hRQ q hqR)
      exact B_anti (by omega) (max_le hqN (by omega))
    have hstep2 : ∏ q ∈ R.filter (fun q => g q ≠ 1),
          ((((max N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max N (2 * g q - 1) : ℕ) : ℚ) - 1)) =
        ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) :=
      (Finset.prod_image (f := fun c => ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)))
        (fun x hx y hy he => hAinj hx hy he)).symm
    have hge1 : ∀ c ∈ (opens X).toFinset,
        (1 : ℚ) ≤ (((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1) := by
      intro c _
      have hm : (5 : ℚ) ≤ (max N (2 * c - 1) : ℕ) := by exact_mod_cast (le_trans hN5 (le_max_left _ _))
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hstep3 : ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) ≤
        ∏ c ∈ (opens X).toFinset,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) := by
      rw [← Finset.prod_sdiff hAimg]
      have h1 : (1 : ℚ) ≤ ∏ c ∈ (opens X).toFinset \ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) :=
        Finset.one_le_prod fun c hc => hge1 c (Finset.mem_sdiff.mp hc).1
      have h0 : (0 : ℚ) ≤ ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) :=
        Finset.prod_nonneg fun c hc => le_trans zero_le_one (hge1 c (hAimg hc))
      nlinarith
    have hstep4 : ∏ c ∈ (opens X).toFinset,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) =
        (openNum X N : ℚ) / (openDen X N : ℚ) := by
      have hop_nd : (opens X).Nodup := hXn.filter _
      rw [List.prod_toFinset _ hop_nd]
      exact open_prod_eq hN5 (opens X)
    exact (hstep1.trans (hstep2.le.trans hstep3)).trans hstep4.le
  -- class B: leaves with 5 | q + 1, counted by the ledger
  have hledB : ¬ 5 ^ 2 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1
    · have hd1 : 5 ^ 2 ∣ 5 ^ 1 * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
      exact hd1.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 (by omega)) _)
    · exact (pow_dvd_pow 5 (by omega : 2 ≤ _)).mul_right _
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ledgerLeft X := by
    have h1 : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^
          ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    exact h1.trans (pow_le_pow_right₀ hBN1 hcardB)
  -- class C: Mersenne leaves, bounded using nextMersenne N
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, h5⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact h5 (this ▸ hcd)
  have hM5 : 5 ≤ nextMersenne N := nextMersenne_ge_five hN5
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((nextMersenne N : ℚ) + 1) / ((nextMersenne N : ℚ) - 3) := by
    refine tail_bound _ _ (nextMersenne N) rfl (by omega)
      (fun q hq => by
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact mersenne_ge (C.hP q (hRP q hqR)).1 (hpow q hq) (hQN q (hRQ q hqR)))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hODpos : 0 < openDen X N := by
    unfold openDen
    exact List.prod_pos fun a ha => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
      have : 5 ≤ max N (2 * c - 1) := le_trans hN5 (le_max_left _ _)
      omega
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((openNum X N : ℚ) / (openDen X N : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ledgerLeft X *
        (((nextMersenne N : ℚ) + 1) / ((nextMersenne N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    have hAB := mul_le_mul hprodA hprodB
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (by positivity)
    exact mul_le_mul hAB hprodC
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (by positivity)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hM5 hPipos hODpos hnum
  have hm43 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 43 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((openNum X N : ℚ) / (openDen X N : ℚ)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ledgerLeft X *
          (((nextMersenne N : ℚ) + 1) / ((nextMersenne N : ℚ) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) ≤ (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          (((openNum X N : ℚ) / (openDen X N : ℚ)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ledgerLeft X *
            (((nextMersenne N : ℚ) + 1) / ((nextMersenne N : ℚ) - 3))) :=
      mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ) *
          (((openNum X N : ℚ) / (openDen X N : ℚ)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ledgerLeft X *
            (((nextMersenne N : ℚ) + 1) / ((nextMersenne N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

theorem checkTree_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : ProofTree) (X : List ℕ) (N : ℕ), St P X N → checkTree X N t = true → False
  | .up, X, N, h, hchk => up_kill C h hchk
  | .low, X, N, h, hchk => low_kill C h hchk
  | .led, X, N, h, hchk => led_kill C h hchk
  | .jump N' t, X, N, h, hchk => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    exact checkTree_sound C t X N' (up_jump C h hchk.1) hchk.2
  | .ext N' F t, X, N, h, hchk => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    exact checkTree_sound C t X N' (extend C h hchk.1) hchk.2
  | .br p F t1 t2, X, N, h, hchk => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨-, hpX⟩, hwin⟩, ht1⟩, ht2⟩ := hchk
    have hp := extend C h hwin
    by_cases hmem : p ∈ P
    · exact checkTree_sound C t1 (p :: X) (p + 1) (incl_step hp hmem hpX) ht1
    · exact checkTree_sound C t2 X (p + 1) (excl_step hp hmem) ht2

-- Section 5. Certificate data.

def FF : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71, 73, 79, 83, 89, 97, 103, 109, 113, 127, 131, 137, 139, 149, 157, 173, 181, 211, 229, 233, 241, 257, 311, 313, 317, 397, 401, 541, 569, 659, 673, 797, 887, 929, 967, 1249, 1307, 1381, 1483, 1531, 2731, 3109, 7417, 9241, 16699, 20897, 23039]
def certIn11 : ProofTree :=
  (.jump 14 (.br 19 FF (.jump 49 (.ext 97 FF (.br 127 FF (.br 151 FF (.jump 171 (.ext 341 FF (.ext 681 FF (.ext 1118 FF .low)))) (.ext 303 FF (.ext 502 FF .low))) (.br 151 FF (.ext 303 FF .low) (.ext 202 FF .low))))) (.br 31 FF (.br 43 FF (.jump 59 (.br 61 FF (.jump 1681 (.br 1951 FF (.jump 12123 (.br 13759 FF (.jump 101912 (.br 131071 FF (.jump 458097 (.br 524287 FF (.jump 3628547 (.br 3995647 FF (.jump 39494330 (.br 67108351 FF (.jump 95980204 (.ext 191960407 FF (.ext 383920813 FF (.br 536866807 FF (.ext 1073733615 FF (.ext 1195207774 FF .low)) (.ext 935010213 FF .low))))) (.ext 134216703 FF (.ext 268433405 FF (.ext 341044764 FF .low))))) (.br 4194271 FF (.jump 26901976 (.br 33554167 FF (.jump 135695634 (.br 255721471 FF (.jump 289106813 (.br 511442941 FF (.jump 665036489 (.br 1073733343 FF (.jump 1747191950 (.br 2147483647 FF (.jump 9373329901 (.ext 18746659801 FF (.ext 37493319601 FF (.ext 74986639201 FF (.ext 131366606056 FF .low))))) (.ext 4294967295 FF (.ext 8589934589 FF (.ext 17179869177 FF (.ext 20970468818 FF .low)))))) (.ext 2147466687 FF (.br 2147483647 FF (.ext 4294967295 FF (.ext 8589934589 FF (.ext 13488750518 FF .low))) (.ext 4294967295 FF (.ext 7981041287 FF .low)))))) (.ext 1022885883 FF (.br 1073733343 FF (.ext 2147466687 FF (.br 2147483647 FF (.ext 4294967295 FF (.ext 6790103278 FF .low)) (.ext 4294967295 FF (.ext 4747801537 FF .low)))) (.ext 2147466687 FF (.br 2147483647 FF (.ext 4294967295 FF (.ext 4677339984 FF .low)) (.ext 3469395783 FF .low))))))) (.ext 511442943 FF (.ext 1022885885 FF (.br 1073733343 FF (.ext 1646535416 FF .low) (.ext 1452782302 FF .low)))))) (.ext 67108335 FF (.ext 134216669 FF (.ext 226569639 FF .low))))) (.ext 8388543 FF (.ext 16777085 FF (.br 16777183 FF (.ext 33554367 FF (.ext 37361373 FF .low)) (.ext 29225916 FF .low))))))) (.ext 1048575 FF (.ext 2097149 FF (.ext 2750931 FF .low))))) (.br 249727 FF (.ext 499455 FF (.br 524287 FF (.br 1048573 FF (.ext 2008603 FF .low) (.ext 1538940 FF .low)) (.ext 688926 FF .low))) (.ext 499455 FF (.br 524287 FF (.ext 667134 FF .low) .low))))) (.br 15607 FF (.jump 54296 (.br 81919 FF (.jump 161016 (.ext 322031 FF (.br 499423 FF (.br 524287 FF (.br 655351 FF (.jump 1290319 (.ext 2580637 FF (.ext 5161273 FF (.br 5242807 FF (.br 10485613 FF (.ext 15319243 FF .low) (.ext 13736222 FF .low)) (.ext 10347424 FF .low))))) (.br 1048573 FF (.ext 2097147 FF (.ext 4194293 FF (.ext 5946358 FF .low))) (.ext 2097147 FF (.ext 3479717 FF .low)))) (.br 655351 FF (.ext 1310703 FF (.ext 2238397 FF .low)) (.ext 1310703 FF (.ext 1426402 FF .low)))) (.br 524287 FF (.br 655351 FF (.br 1048573 FF (.ext 2097147 FF (.ext 4194293 FF (.ext 4391331 FF .low))) (.ext 2097147 FF (.ext 2882418 FF .low))) (.br 1048573 FF (.ext 2097147 FF (.ext 2389722 FF .low)) (.ext 1859883 FF .low))) (.br 655351 FF (.ext 1267067 FF .low) (.ext 966387 FF .low)))))) (.br 131071 FF (.ext 262143 FF (.br 499423 FF (.br 524287 FF (.br 1048573 FF (.br 1310719 FF (.ext 1742421 FF .low) (.ext 1609864 FF .low)) (.br 1310719 FF (.ext 1495093 FF .low) (.ext 1454182 FF .low))) (.ext 884727 FF .low)) (.br 524287 FF (.br 1048573 FF (.ext 1147501 FF .low) (.ext 1126250 FF .low)) (.ext 741677 FF .low)))) (.ext 262143 FF (.br 499423 FF (.br 524287 FF .low .low) (.br 524287 FF .low .low)))))) (.br 20479 FF (.jump 29709 (.ext 59417 FF (.ext 118833 FF (.br 131071 FF (.br 249727 FF (.ext 499455 FF (.br 524287 FF .low .low)) (.ext 434753 FF .low)) (.ext 230498 FF .low))))) (.br 39019 FF (.ext 78039 FF (.br 131071 FF .low .low)) (.ext 78039 FF (.br 81919 FF (.br 131071 FF .low .low) (.ext 115449 FF .low)))))))) (.ext 3903 FF (.br 5119 FF (.br 5503 FF (.br 8191 FF (.jump 10438 (.br 16381 FF (.jump 28769 (.br 31231 FF (.jump 364903 (.br 524287 FF (.jump 1200327 (.ext 2400653 FF (.br 2620927 FF (.ext 5241855 FF (.ext 10483709 FF (.br 16777183 FF (.ext 24206505 FF .low) (.ext 22237087 FF .low)))) (.ext 5241855 FF (.ext 10483709 FF (.ext 12030169 FF .low)))))) (.ext 1048575 FF (.ext 2097149 FF (.br 2620927 FF (.ext 3037198 FF .low) (.ext 2921208 FF .low)))))) (.ext 62463 FF (.ext 124925 FF (.br 131071 FF (.ext 262143 FF (.br 499711 FF (.ext 516188 FF .low) (.ext 512806 FF .low))) (.ext 262143 FF (.ext 294877 FF .low))))))) (.br 31231 FF (.ext 62463 FF (.ext 124925 FF (.br 131071 FF (.ext 195616 FF .low) (.ext 142462 FF .low)))) (.ext 62463 FF (.ext 122539 FF .low))))) (.ext 16383 FF (.br 31231 FF (.ext 32435 FF .low) (.ext 32024 FF .low)))) (.br 8191 FF (.br 16381 FF (.br 20983 FF (.ext 41967 FF (.ext 43388 FF .low)) (.br 31231 FF (.ext 49219 FF .low) (.ext 43024 FF .low))) (.br 20983 FF (.ext 26373 FF .low) (.br 31231 FF (.ext 32796 FF .low) (.ext 32391 FF .low)))) (.ext 16258 FF .low))) (.br 5503 FF (.br 8191 FF (.br 16381 FF (.br 20479 FF (.br 31231 FF (.ext 62463 FF (.ext 67383 FF .low)) (.ext 53071 FF .low)) (.br 31231 FF (.ext 44270 FF .low) (.ext 40086 FF .low))) (.br 20479 FF (.br 31231 FF (.ext 40438 FF .low) (.ext 36820 FF .low)) (.ext 30697 FF .low))) (.ext 15679 FF .low)) (.br 8191 FF (.br 13759 FF .low (.br 16381 FF (.ext 18737 FF .low) (.ext 18087 FF .low))) (.ext 10631 FF .low))))))) (.br 79 FF (.jump 234 (.ext 467 FF (.br 631 FF (.br 991 FF (.ext 1983 FF (.ext 3965 FF (.ext 5017 FF .low))) (.ext 1983 FF (.ext 2722 FF .low))) (.br 991 FF (.ext 1983 FF (.ext 2159 FF .low)) (.ext 1584 FF .low))))) (.br 127 FF (.ext 255 FF (.ext 509 FF (.br 619 FF (.ext 756 FF .low) (.br 859 FF .low (.ext 939 FF .low))))) (.ext 255 FF (.ext 367 FF .low)))))) (.br 61 FF (.br 79 FF (.jump 91 (.br 127 FF (.jump 316 (.br 487 FF (.jump 900 (.ext 1799 FF (.ext 3597 FF (.ext 7193 FF (.br 8191 FF (.ext 9564 FF .low) .low))))) (.br 631 FF (.jump 633 (.ext 1265 FF (.br 1951 FF (.ext 3903 FF (.ext 7805 FF (.br 8191 FF (.ext 10104 FF .low) .low))) (.br 2683 FF (.ext 5367 FF (.br 8191 FF .low .low)) (.ext 5367 FF (.ext 7336 FF .low)))))) (.ext 1263 FF (.br 1951 FF (.ext 3639 FF .low) (.br 2683 FF .low (.ext 2992 FF .low))))))) (.br 157 FF (.jump 215 (.br 313 FF (.jump 682 (.ext 1363 FF (.br 1951 FF (.br 2503 FF (.ext 5007 FF (.br 8191 FF (.br 15607 FF (.br 16381 FF (.br 20023 FF (.ext 33867 FF .low) (.ext 26329 FF .low)) (.br 20023 FF (.ext 22971 FF .low) (.ext 21897 FF .low))) (.br 16381 FF (.br 20023 FF (.ext 22200 FF .low) (.ext 21423 FF .low)) (.ext 19893 FF .low))) (.ext 11446 FF .low))) (.ext 5007 FF (.br 8191 FF (.ext 8830 FF .low) .low))) (.br 2503 FF (.br 2683 FF (.ext 5367 FF (.br 8191 FF (.ext 9528 FF .low) .low)) (.ext 5367 FF (.br 8191 FF .low .low))) (.br 2683 FF (.ext 5367 FF (.ext 6606 FF .low)) (.ext 5367 FF (.ext 6134 FF .low))))))) (.br 487 FF (.ext 975 FF (.ext 1949 FF (.ext 2835 FF .low))) (.ext 975 FF (.ext 1440 FF .low))))) (.ext 315 FF (.br 487 FF (.ext 624 FF .low) (.ext 571 FF .low)))))) (.br 109 FF (.br 127 FF (.jump 151 (.ext 301 FF (.br 487 FF (.ext 975 FF (.ext 1475 FF .low)) (.ext 975 FF (.ext 981 FF .low))))) (.ext 255 FF (.ext 287 FF .low))) (.br 127 FF (.ext 255 FF (.br 439 FF .low (.br 487 FF (.ext 539 FF .low) (.ext 525 FF .low)))) (.ext 255 FF (.ext 260 FF .low))))) (.br 79 FF (.br 127 FF (.br 157 FF (.br 313 FF (.ext 627 FF (.ext 852 FF .low)) (.ext 627 FF (.ext 636 FF .low))) (.ext 315 FF (.ext 423 FF .low))) (.br 157 FF (.ext 285 FF .low) (.ext 225 FF .low))) (.br 109 FF (.br 127 FF (.ext 255 FF (.ext 269 FF .low)) .low) (.br 127 FF (.ext 254 FF .low) (.ext 153 FF .low)))))) (.br 43 FF (.br 79 FF (.br 127 FF (.br 157 FF (.ext 268 FF .low) (.ext 203 FF .low)) .low) (.br 127 FF .low .low)) (.br 79 FF (.br 127 FF .low .low) (.ext 101 FF .low))))))

def certOut11 : ProofTree :=
  (.br 19 FF (.br 23 FF (.br 31 FF (.br 37 FF (.jump 158 (.ext 315 FF (.br 367 FF (.br 733 FF (.br 991 FF (.ext 1983 FF (.ext 3965 FF (.br 7927 FF (.ext 7977 FF .low) (.ext 7960 FF .low)))) (.ext 1983 FF (.br 2293 FF .low (.ext 3405 FF .low)))) (.br 991 FF (.ext 1983 FF (.ext 2835 FF .low)) (.ext 1920 FF .low))) (.ext 735 FF (.br 991 FF (.ext 1045 FF .low) (.ext 1027 FF .low)))))) (.br 61 FF (.ext 123 FF (.br 127 FF (.br 151 FF (.jump 435 (.br 487 FF (.jump 4036 (.br 4831 FF (.jump 24520 (.ext 49039 FF (.br 94207 FF (.br 131071 FF (.br 154591 FF (.ext 309183 FF (.br 524287 FF (.ext 816104 FF .low) (.ext 622354 FF .low))) (.ext 309183 FF (.br 524287 FF (.ext 534131 FF .low) .low))) (.br 154591 FF (.ext 309183 FF (.ext 497825 FF .low)) (.ext 309183 FF (.ext 354948 FF .low)))) (.br 131071 FF (.br 154591 FF (.ext 309183 FF (.br 524287 FF .low .low)) (.ext 309183 FF (.ext 391788 FF .low))) (.br 154591 FF (.ext 296794 FF .low) (.ext 241303 FF .low)))))) (.br 8191 FF (.br 15583 FF (.jump 16258 (.br 16381 FF (.jump 2149383 (.br 2991103 FF (.jump 7637965 (.ext 15275929 FF (.br 18824263 FF (.br 23928823 FF (.jump 27768996 (.br 33548287 FF (.jump 161196614 (.ext 322393227 FF (.ext 644786453 FF (.ext 1289572905 FF (.ext 1382219224 FF .low))))) (.ext 67096575 FF (.ext 134193149 FF (.ext 175702530 FF .low))))) (.br 33548287 FF (.ext 67096575 FF (.ext 130063114 FF .low)) (.ext 67096575 FF (.ext 79010545 FF .low)))) (.br 19788247 FF (.br 23928823 FF (.jump 25907228 (.ext 51814455 FF (.ext 103628909 FF (.ext 163325266 FF .low)))) (.ext 47857647 FF (.ext 76406732 FF .low))) (.br 23928823 FF (.br 33548287 FF (.ext 67096575 FF (.ext 134193149 FF (.ext 139218146 FF .low))) (.ext 67096575 FF (.br 79152991 FF .low (.ext 91667899 FF .low)))) (.br 33548287 FF (.ext 67096575 FF (.ext 80600979 FF .low)) (.ext 61985636 FF .low))))))) (.ext 5982207 FF (.ext 11964413 FF (.br 18824263 FF .low (.br 19788247 FF .low (.ext 21580238 FF .low))))))) (.ext 32763 FF (.ext 65525 FF (.br 94207 FF (.br 131071 FF (.br 262111 FF (.ext 357071 FF .low) (.ext 336739 FF .low)) (.ext 231132 FF .low)) (.br 131071 FF (.ext 258924 FF .low) (.ext 185597 FF .low))))))) (.br 16381 FF (.ext 32763 FF (.ext 65525 FF (.br 94207 FF (.br 131071 FF (.br 147073 FF (.ext 294147 FF (.ext 312866 FF .low)) (.ext 294147 FF (.ext 309582 FF .low))) (.br 147073 FF (.ext 180362 FF .low) (.ext 215558 FF .low))) (.br 131071 FF (.br 147073 FF (.ext 213154 FF .low) (.ext 239537 FF .low)) (.br 147073 FF .low (.ext 175420 FF .low)))))) (.ext 32763 FF (.ext 65525 FF (.br 94207 FF (.ext 108208 FF .low) (.ext 105084 FF .low)))))) (.br 15583 FF (.ext 31167 FF (.ext 52264 FF .low)) (.ext 31167 FF (.ext 36826 FF .low)))))) (.ext 975 FF (.br 1471 FF (.br 1951 FF (.ext 3903 FF (.br 4831 FF (.br 8191 FF (.br 9661 FF (.ext 14342 FF .low) (.ext 12793 FF .low)) (.ext 9057 FF .low)) (.br 8191 FF (.ext 9612 FF .low) .low))) (.ext 3903 FF (.br 4831 FF (.br 8191 FF .low .low) (.ext 7074 FF .low)))) (.br 1951 FF (.ext 3903 FF (.br 4831 FF (.ext 6786 FF .low) (.ext 6163 FF .low))) (.ext 3903 FF (.ext 4419 FF .low))))))) (.ext 303 FF (.br 367 FF (.br 487 FF (.br 607 FF (.br 733 FF (.jump 895 (.br 1213 FF (.jump 3403 (.ext 6805 FF (.br 8191 FF (.br 15583 FF (.br 16381 FF (.jump 21469 (.ext 42937 FF (.ext 85873 FF (.br 131071 FF (.ext 262143 FF (.br 308101 FF (.ext 322209 FF .low) (.ext 383142 FF .low))) (.ext 256744 FF .low))))) (.ext 32763 FF (.ext 65525 FF (.ext 129693 FF .low)))) (.br 16381 FF (.ext 32763 FF (.ext 65525 FF (.ext 124640 FF .low))) (.ext 32763 FF (.ext 65525 FF (.ext 70784 FF .low))))) (.br 15583 FF (.ext 31167 FF (.ext 40165 FF .low)) (.ext 30378 FF .low))))) (.ext 2427 FF (.ext 4853 FF (.br 8191 FF (.ext 9488 FF .low) .low))))) (.br 1213 FF (.ext 2427 FF (.ext 4853 FF (.ext 6845 FF .low))) (.ext 2427 FF (.ext 4015 FF .low)))) (.br 733 FF (.ext 1467 FF (.ext 2933 FF (.ext 3516 FF .low))) (.ext 1467 FF (.ext 2199 FF .low)))) (.br 607 FF (.br 733 FF (.br 1213 FF (.br 1951 FF (.ext 3903 FF (.ext 5951 FF .low)) (.ext 3903 FF (.ext 4309 FF .low))) (.br 1951 FF (.ext 3624 FF .low) (.ext 2985 FF .low))) (.br 1213 FF (.br 1951 FF (.ext 2734 FF .low) (.ext 2485 FF .low)) (.br 1951 FF (.ext 1988 FF .low) (.ext 1979 FF .low)))) (.br 733 FF (.ext 1467 FF (.ext 1849 FF .low)) (.ext 1406 FF .low)))) (.br 487 FF (.br 607 FF (.br 1213 FF (.br 1471 FF (.ext 2346 FF .low) (.ext 1958 FF .low)) (.br 1471 FF (.ext 1789 FF .low) (.ext 1698 FF .low))) (.ext 1215 FF (.ext 1258 FF .low))) (.br 607 FF (.ext 1173 FF .low) (.ext 952 FF .low)))))) (.br 151 FF (.ext 303 FF (.br 367 FF (.br 487 FF (.br 733 FF (.ext 1467 FF (.ext 1706 FF .low)) (.ext 1230 FF .low)) (.br 733 FF (.ext 952 FF .low) (.ext 866 FF .low))) (.br 487 FF (.ext 722 FF .low) (.ext 622 FF .low)))) (.ext 303 FF (.br 367 FF (.ext 371 FF .low) (.ext 370 FF .low)))))) (.ext 123 FF (.br 127 FF (.br 151 FF (.ext 303 FF (.br 367 FF (.ext 476 FF .low) (.ext 443 FF .low))) (.ext 303 FF (.ext 325 FF .low))) (.br 151 FF (.ext 208 FF .low) (.ext 185 FF .low)))))) (.br 37 FF (.br 73 FF (.br 127 FF (.ext 255 FF (.br 367 FF (.ext 374 FF .low) (.ext 372 FF .low))) (.ext 167 FF .low)) (.br 127 FF (.ext 184 FF .low) .low)) (.ext 75 FF (.ext 122 FF .low)))) (.br 31 FF (.br 37 FF (.br 47 FF (.br 61 FF (.jump 86 (.br 127 FF (.jump 268 (.br 487 FF (.jump 593 (.br 751 FF (.jump 2811 (.ext 5621 FF (.br 6007 FF (.br 8191 FF (.jump 14883 (.br 15583 FF (.jump 331004 (.br 444517 FF (.jump 1296208 (.br 1994623 FF (.jump 3701876 (.ext 7403751 FF (.ext 14807501 FF (.ext 29615001 FF (.ext 29820645 FF .low))))) (.ext 3989247 FF (.ext 7978493 FF (.ext 10394764 FF .low))))) (.br 524287 FF (.jump 897859 (.br 1048447 FF (.jump 6251188 (.ext 12502375 FF (.br 16777183 FF (.br 24412447 FF (.ext 48824895 FF (.br 77585077 FF (.ext 155170155 FF (.ext 179170172 FF .low)) (.ext 155170155 FF (.ext 173794060 FF .low)))) (.ext 48824895 FF (.br 49209343 FF (.br 77585077 FF (.ext 152664244 FF .low) (.ext 153490506 FF .low)) (.br 77585077 FF (.br 97649791 FF .low (.ext 110005068 FF .low)) (.br 97649791 FF (.ext 102536864 FF .low) (.ext 121824844 FF .low)))))) (.br 24412447 FF (.ext 48824895 FF (.br 77585077 FF .low (.ext 85364929 FF .low))) (.ext 48824895 FF (.br 49209343 FF (.br 77585077 FF .low (.ext 85132360 FF .low)) (.ext 75898047 FF .low))))))) (.br 1048573 FF (.jump 6246712 (.ext 12493423 FF (.br 24412447 FF (.ext 48824895 FF (.ext 85281492 FF .low)) (.ext 48824895 FF (.br 49209343 FF (.ext 85049376 FF .low) (.ext 75843069 FF .low)))))) (.br 1778071 FF (.jump 1813718 (.br 1994623 FF (.jump 19997613 (.ext 39995225 FF (.br 56898271 FF (.ext 113796543 FF (.ext 227593085 FF (.br 255311743 FF (.ext 351889309 FF .low) (.ext 327139680 FF .low)))) (.ext 113796543 FF (.ext 207713617 FF .low))))) (.ext 3989247 FF (.ext 7978493 FF (.ext 15956985 FF (.br 16777183 FF (.ext 18592483 FF .low) (.ext 18198662 FF .low))))))) (.br 1994623 FF (.ext 3989247 FF (.ext 7978493 FF (.ext 15956985 FF (.br 16777183 FF (.ext 20352474 FF .low) (.ext 19654401 FF .low))))) (.ext 3989247 FF (.ext 7978493 FF (.ext 10792357 FF .low)))))))) (.br 1048447 FF (.br 1778071 FF (.br 1994623 FF (.br 2096893 FF (.ext 4193787 FF (.ext 8387573 FF (.ext 15243714 FF .low))) (.ext 4193787 FF (.ext 7986404 FF .low))) (.br 2096893 FF (.ext 4193787 FF (.ext 7796099 FF .low)) (.ext 4193787 FF (.ext 5322511 FF .low)))) (.br 1994623 FF (.br 2096893 FF (.ext 4193787 FF (.ext 8387573 FF (.ext 9197825 FF .low))) (.ext 4193787 FF (.ext 6393415 FF .low))) (.br 2096893 FF (.ext 4193787 FF (.ext 6295004 FF .low)) (.ext 4193787 FF (.ext 4841543 FF .low))))) (.br 1778071 FF (.br 1994623 FF (.ext 3989247 FF (.ext 4091039 FF .low)) (.ext 3167173 FF .low)) (.br 1994623 FF (.ext 3967167 FF .low) (.ext 3312083 FF .low))))))) (.br 16381 FF (.jump 162679 (.ext 325357 FF (.br 444517 FF (.br 524287 FF (.br 1048573 FF (.ext 2097147 FF (.ext 4194293 FF (.ext 8388585 FF (.ext 9665973 FF .low)))) (.ext 2097147 FF (.ext 4194293 FF (.ext 5029591 FF .low)))) (.ext 1048575 FF (.ext 2053608 FF .low))) (.br 524287 FF (.br 1048573 FF (.br 1778071 FF (.ext 3556143 FF (.ext 3674067 FF .low)) (.ext 3556143 FF (.ext 3653873 FF .low))) (.br 1778071 FF (.ext 2569828 FF .low) (.ext 2831616 FF .low))) (.ext 1048575 FF (.ext 1627283 FF .low)))))) (.ext 32763 FF (.br 36037 FF (.br 72073 FF (.br 131071 FF (.br 262111 FF (.br 524221 FF (.br 524287 FF (.br 1048573 FF (.ext 1190590 FF .low) (.ext 1164308 FF .low)) (.ext 776224 FF .low)) (.br 524287 FF (.ext 970235 FF .low) (.ext 708141 FF .low))) (.ext 524223 FF (.br 524287 FF (.ext 708118 FF .low) (.ext 557518 FF .low)))) (.br 262111 FF (.br 524221 FF (.br 524287 FF .low .low) (.br 524287 FF .low .low)) (.ext 445968 FF .low))) (.br 131071 FF (.br 262111 FF (.ext 483283 FF .low) (.ext 413500 FF .low)) (.ext 251468 FF .low))) (.br 37591 FF (.br 75181 FF (.br 131071 FF (.br 262111 FF (.br 524221 FF (.br 524287 FF (.ext 974149 FF .low) (.ext 665170 FF .low)) (.br 524287 FF (.ext 831430 FF .low) (.ext 631226 FF .low))) (.ext 524223 FF (.br 524287 FF (.ext 631208 FF .low) .low))) (.br 262111 FF (.ext 498801 FF .low) (.ext 406934 FF .low))) (.br 131071 FF (.br 262111 FF (.ext 451963 FF .low) (.ext 394775 FF .low)) (.ext 242716 FF .low))) (.ext 75183 FF (.br 131071 FF (.ext 225718 FF .low) (.ext 167892 FF .low))))))))) (.br 9397 FF (.jump 12069 (.br 15583 FF (.jump 53511 (.ext 107021 FF (.br 131071 FF (.ext 262143 FF (.ext 524285 FF (.br 524287 FF (.br 1048573 FF (.ext 1104728 FF .low) (.ext 1093021 FF .low)) (.ext 723569 FF .low)))) (.ext 262143 FF (.ext 524285 FF (.br 524287 FF .low .low)))))) (.br 18793 FF (.jump 33729 (.ext 67457 FF (.br 131071 FF (.br 150343 FF (.ext 300687 FF (.br 524287 FF (.ext 692598 FF .low) .low)) (.ext 300687 FF (.br 524287 FF .low .low))) (.br 150343 FF (.ext 300687 FF (.ext 390440 FF .low)) (.ext 272496 FF .low))))) (.ext 37587 FF (.ext 75173 FF (.ext 114636 FF .low)))))) (.br 15583 FF (.ext 31167 FF (.br 37591 FF (.br 75181 FF (.ext 96673 FF .low) (.ext 88263 FF .low)) (.ext 75183 FF (.ext 84584 FF .low)))) (.ext 31167 FF (.br 36037 FF (.ext 38740 FF .low) (.br 37591 FF (.ext 37898 FF .low) (.ext 50394 FF .low))))))) (.br 8191 FF (.br 9397 FF (.br 15583 FF (.jump 15856 (.br 16381 FF (.jump 494082 (.br 524287 FF (.jump 8576036 (.br 16777183 FF (.jump 17544096 (.br 33548287 FF (.jump 36776264 (.ext 73552527 FF (.ext 147105053 FF (.ext 294210105 FF (.ext 394809162 FF .low))))) (.ext 67096575 FF (.ext 134193149 FF (.ext 181368146 FF .low))))) (.br 33548287 FF (.ext 67096575 FF (.ext 117739238 FF .low)) (.ext 67096575 FF (.ext 87152628 FF .low))))) (.ext 1048575 FF (.br 1994623 FF (.ext 3989247 FF (.br 4811263 FF (.ext 5429606 FF .low) (.ext 5260584 FF .low))) (.ext 3956300 FF .low))))) (.br 18793 FF (.jump 101435 (.br 131071 FF (.jump 448608 (.br 524287 FF (.jump 3107860 (.br 4194271 FF (.jump 11998401 (.br 16777183 FF (.jump 42123572 (.br 49211527 FF (.jump 292463072 (.ext 584926143 FF (.ext 1169852285 FF (.br 2147483647 FF (.ext 4294967295 FF (.ext 5417374644 FF .low)) (.ext 4094619145 FF .low))))) (.ext 98423055 FF (.ext 196846109 FF (.ext 393692217 FF (.ext 548523323 FF .low)))))) (.br 33554167 FF (.br 49211527 FF (.ext 98423055 FF (.ext 196846109 FF (.ext 318890982 FF .low))) (.ext 98423055 FF (.ext 196846109 FF (.ext 232202091 FF .low)))) (.br 49211527 FF (.ext 98423055 FF (.ext 163502254 FF .low)) (.ext 98423055 FF (.ext 147272371 FF .low)))))) (.br 6152191 FF (.jump 6280572 (.ext 12561143 FF (.br 16777183 FF (.ext 33554367 FF (.br 49217527 FF (.br 67108351 FF (.br 98435053 FF (.ext 196870107 FF (.ext 229115120 FF .low)) (.ext 191894382 FF .low)) (.br 98435053 FF (.ext 175077049 FF .low) (.ext 154967333 FF .low))) (.br 67108351 FF (.ext 134216703 FF (.ext 144835938 FF .low)) (.ext 122757578 FF .low)))) (.ext 33554367 FF (.br 49217527 FF (.br 67108351 FF (.ext 92038742 FF .low) (.ext 85673308 FF .low)) (.br 67108351 FF (.ext 78397032 FF .low) (.ext 76259037 FF .low))))))) (.ext 12304383 FF (.br 16777183 FF (.ext 33554367 FF (.ext 46101124 FF .low)) (.ext 33554367 FF (.ext 37511476 FF .low))))))) (.br 1048447 FF (.br 1994623 FF (.br 2096893 FF (.jump 3366092 (.br 4194271 FF (.jump 17047392 (.br 33554167 FF (.jump 34653107 (.ext 69306213 FF (.ext 138612425 FF (.br 255311743 FF (.ext 417512081 FF .low) (.ext 370443324 FF .low))))) (.ext 67108335 FF (.ext 134216669 FF (.ext 176064894 FF .low))))) (.br 6152191 FF (.jump 7432915 (.ext 14865829 FF (.ext 29731657 FF (.br 49217527 FF (.br 67108351 FF (.ext 96408028 FF .low) (.ext 86920591 FF .low)) (.br 67108351 FF (.ext 77766990 FF .low) (.ext 75372740 FF .low)))))) (.ext 12304383 FF (.ext 24608765 FF (.ext 33873312 FF .low)))))) (.ext 4193787 FF (.br 4194271 FF (.br 6152191 FF (.ext 12304383 FF (.ext 24608765 FF (.ext 26943323 FF .low))) (.ext 12304383 FF (.ext 18737358 FF .low))) (.br 6152191 FF (.ext 12304383 FF (.ext 16405010 FF .low)) (.ext 12304383 FF (.ext 12951462 FF .low)))))) (.br 2096893 FF (.ext 4193787 FF (.br 4194271 FF (.br 6152191 FF (.ext 12304383 FF (.ext 24608765 FF (.ext 25277977 FF .low))) (.ext 12304383 FF (.ext 17916492 FF .low))) (.br 6152191 FF (.ext 12304383 FF (.ext 15772331 FF .low)) (.ext 12304383 FF (.ext 12553897 FF .low))))) (.ext 4193787 FF (.br 4194271 FF (.br 6152191 FF (.ext 11268344 FF .low) (.ext 9661454 FF .low)) (.br 6152191 FF (.ext 8435492 FF .low) (.ext 7852614 FF .low)))))) (.br 1994623 FF (.ext 3989247 FF (.br 4194271 FF (.br 6152191 FF (.ext 6493672 FF .low) (.ext 6404797 FF .low)) (.ext 5794063 FF .low))) (.ext 3989247 FF (.br 4194271 FF (.ext 4570354 FF .low) (.ext 4489837 FF .low))))))) (.br 150343 FF (.jump 311808 (.br 524287 FF (.jump 769377 (.br 1048447 FF (.jump 2890487 (.ext 5780973 FF (.br 6152191 FF (.ext 12304383 FF (.br 16777183 FF (.ext 33554367 FF (.br 49217527 FF (.ext 98382514 FF .low) (.ext 82000018 FF .low))) (.ext 33554367 FF (.br 49217527 FF (.ext 56769789 FF .low) (.ext 55079439 FF .low))))) (.ext 12304383 FF (.br 16777183 FF (.ext 33554367 FF (.ext 35150016 FF .low)) (.ext 29061349 FF .low)))))) (.br 1048573 FF (.jump 2889530 (.ext 5779059 FF (.br 6152191 FF (.ext 12304383 FF (.ext 24608765 FF (.br 49217527 FF (.ext 56723656 FF .low) (.ext 55044691 FF .low)))) (.ext 12304383 FF (.ext 24608765 FF (.ext 29051672 FF .low)))))) (.br 1202743 FF (.jump 2135287 (.ext 4270573 FF (.br 6152191 FF (.br 9621943 FF (.br 16777183 FF (.ext 33554367 FF (.br 49217527 FF (.ext 80204614 FF .low) (.ext 71234805 FF .low))) (.ext 33554367 FF (.br 49217527 FF (.ext 50204066 FF .low) (.ext 50003607 FF .low)))) (.br 16777183 FF (.ext 33554367 FF (.ext 40931617 FF .low)) (.ext 32903972 FF .low))) (.br 9621943 FF (.br 16777183 FF (.ext 32878547 FF .low) (.ext 27583979 FF .low)) (.br 16777183 FF (.ext 23038233 FF .low) (.ext 21438140 FF .low)))))) (.br 1994623 FF (.ext 3989247 FF (.br 6152191 FF (.ext 12304383 FF (.ext 15772886 FF .low)) (.ext 12304383 FF (.ext 12554249 FF .low)))) (.ext 3989247 FF (.br 6152191 FF (.ext 8223656 FF .low) (.ext 7704809 FF .low)))))))) (.br 1048447 FF (.br 1202743 FF (.br 1994623 FF (.br 2096893 FF (.jump 2254097 (.ext 4508193 FF (.br 6152191 FF (.br 9621943 FF (.ext 19243887 FF (.ext 38487773 FF (.ext 45635757 FF .low))) (.ext 19243887 FF (.ext 28650192 FF .low))) (.br 9621943 FF (.ext 19243887 FF (.ext 23679510 FF .low)) (.ext 18108809 FF .low))))) (.ext 4193787 FF (.br 6152191 FF (.br 9621943 FF (.ext 10370104 FF .low) (.ext 10108116 FF .low)) (.ext 8708243 FF .low)))) (.br 2096893 FF (.ext 4193787 FF (.br 6152191 FF (.br 9621943 FF (.ext 9751911 FF .low) (.ext 9708200 FF .low)) (.ext 8482469 FF .low))) (.ext 4193787 FF (.ext 5633733 FF .low)))) (.br 1994623 FF (.br 2096893 FF (.ext 4193787 FF (.br 6152191 FF (.ext 6328320 FF .low) (.ext 6283349 FF .low))) (.ext 4193787 FF (.ext 4571162 FF .low))) (.br 2096893 FF (.ext 4193787 FF (.ext 4508175 FF .low)) (.ext 3553266 FF .low)))) (.br 1202743 FF (.br 1994623 FF (.ext 3989247 FF (.ext 4272452 FF .low)) (.ext 3370112 FF .low)) (.br 1994623 FF (.ext 2724121 FF .low) (.ext 2495912 FF .low)))))) (.br 262111 FF (.br 524221 FF (.br 524287 FF (.br 1048573 FF (.br 1994623 FF (.ext 3989247 FF (.br 6152191 FF (.ext 12304383 FF (.ext 16420447 FF .low)) (.ext 12304383 FF (.ext 12961082 FF .low)))) (.ext 3989247 FF (.br 6152191 FF (.ext 8440592 FF .low) (.ext 7856149 FF .low)))) (.br 1994623 FF (.ext 3989247 FF (.ext 5796372 FF .low)) (.ext 3989247 FF (.ext 4491224 FF .low)))) (.ext 1048575 FF (.ext 1935212 FF .low))) (.br 524287 FF (.br 1048573 FF (.br 1994623 FF (.ext 3673461 FF .low) (.ext 3144181 FF .low)) (.br 1994623 FF (.ext 2554720 FF .low) (.ext 2418874 FF .low))) (.ext 1048575 FF (.ext 1324174 FF .low)))) (.ext 524223 FF (.br 524287 FF (.br 1048447 FF (.br 1048573 FF (.ext 1451243 FF .low) (.ext 1324122 FF .low)) (.br 1048573 FF (.ext 1324072 FF .low) (.ext 1257969 FF .low))) (.ext 811633 FF .low))))))) (.ext 37587 FF (.ext 75173 FF (.br 131071 FF (.ext 199104 FF .low) (.ext 144303 FF .low))))))) (.br 16381 FF (.br 18793 FF (.jump 77015 (.br 131071 FF (.jump 186739 (.ext 373477 FF (.br 524287 FF (.br 1048573 FF (.ext 2097147 FF (.br 4194271 FF (.ext 4961917 FF .low) (.ext 4815040 FF .low))) (.ext 2097147 FF (.ext 3482432 FF .low))) (.ext 1048575 FF (.ext 1868036 FF .low))))) (.br 150343 FF (.jump 157901 (.ext 315801 FF (.br 524287 FF (.br 1048573 FF (.br 1202743 FF (.ext 2405487 FF (.ext 3789677 FF .low)) (.ext 2405487 FF (.ext 2881695 FF .low))) (.br 1202743 FF (.ext 2405487 FF (.ext 2783636 FF .low)) (.ext 2260472 FF .low))) (.ext 1048575 FF (.br 1202743 FF (.ext 1285254 FF .low) (.ext 1263583 FF .low)))))) (.ext 300687 FF (.br 524287 FF (.ext 872607 FF .low) (.ext 616208 FF .low)))))) (.ext 37587 FF (.ext 75173 FF (.br 131071 FF (.ext 184732 FF .low) (.ext 136601 FF .low))))) (.br 18793 FF (.ext 37587 FF (.ext 75173 FF (.br 131071 FF (.br 150343 FF (.ext 158572 FF .low) (.ext 156432 FF .low)) .low))) (.ext 37587 FF (.ext 75173 FF (.ext 82713 FF .low)))))) (.br 15583 FF (.br 16381 FF (.ext 32763 FF (.br 37591 FF (.br 75181 FF (.br 131071 FF (.ext 175270 FF .low) .low) (.br 131071 FF (.ext 135720 FF .low) .low)) (.ext 75183 FF (.ext 128342 FF .low)))) (.ext 32763 FF (.br 37591 FF (.ext 69965 FF .low) (.ext 71963 FF .low)))) (.br 16381 FF (.ext 32763 FF (.br 36037 FF (.ext 69293 FF .low) (.br 37591 FF (.ext 67505 FF .low) (.ext 70380 FF .low)))) (.ext 32763 FF (.br 36037 FF (.ext 40642 FF .low) (.br 37591 FF (.ext 40020 FF .low) (.ext 49230 FF .low))))))) (.br 9397 FF (.br 15583 FF (.br 18793 FF (.ext 37587 FF (.ext 59161 FF .low)) (.ext 37587 FF (.ext 38803 FF .low))) (.br 18793 FF (.ext 35595 FF .low) (.ext 27423 FF .low))) (.br 15583 FF (.ext 30478 FF .low) (.ext 24600 FF .low))))))) (.ext 1503 FF (.ext 3005 FF (.ext 6009 FF (.ext 6678 FF .low)))))) (.br 751 FF (.ext 1503 FF (.br 1951 FF (.ext 3903 FF (.ext 5690 FF .low)) (.ext 3903 FF (.ext 4170 FF .low)))) (.ext 1503 FF (.br 1951 FF (.ext 2698 FF .low) (.ext 2463 FF .low)))))) (.ext 255 FF (.br 487 FF (.ext 573 FF .low) (.ext 541 FF .low))))) (.br 73 FF (.br 127 FF (.jump 156 (.ext 311 FF (.ext 621 FF (.br 751 FF (.br 991 FF (.ext 1983 FF (.ext 2245 FF .low)) (.ext 1750 FF .low)) (.br 991 FF (.ext 1545 FF .low) (.ext 1355 FF .low)))))) (.ext 255 FF (.ext 437 FF .low))) (.br 127 FF (.ext 255 FF (.ext 411 FF .low)) (.ext 220 FF .low)))) (.br 61 FF (.br 73 FF (.br 127 FF (.br 191 FF (.ext 383 FF (.br 487 FF (.ext 975 FF (.ext 1949 FF (.ext 2337 FF .low))) (.ext 975 FF (.ext 1462 FF .low)))) (.ext 383 FF (.br 383 FF (.br 487 FF (.ext 975 FF (.ext 1325 FF .low)) (.ext 975 FF (.ext 989 FF .low))) (.br 487 FF (.br 761 FF .low (.ext 911 FF .low)) (.ext 748 FF .low))))) (.br 191 FF (.ext 383 FF (.ext 451 FF .low)) (.ext 324 FF .low))) (.br 127 FF (.br 191 FF (.ext 383 FF (.ext 420 FF .low)) (.ext 330 FF .low)) (.ext 187 FF .low))) (.br 73 FF (.br 127 FF (.br 191 FF (.ext 364 FF .low) (.ext 297 FF .low)) (.ext 173 FF .low)) (.br 127 FF (.ext 184 FF .low) .low)))) (.br 47 FF (.br 61 FF (.ext 123 FF (.br 127 FF (.br 151 FF (.ext 303 FF (.ext 344 FF .low)) (.ext 268 FF .low)) (.br 151 FF (.ext 164 FF .low) (.ext 159 FF .low)))) (.ext 123 FF (.br 127 FF (.br 151 FF (.ext 160 FF .low) (.ext 157 FF .low)) .low))) (.br 61 FF (.br 113 FF (.br 127 FF .low .low) (.br 127 FF (.ext 140 FF .low) .low)) (.br 113 FF .low (.br 127 FF .low .low))))) (.br 37 FF (.br 47 FF (.br 73 FF (.br 127 FF .low .low) (.br 127 FF .low .low)) (.br 73 FF (.ext 94 FF .low) (.ext 82 FF .low))) (.br 47 FF (.ext 61 FF .low) (.ext 53 FF .low))))) (.br 23 FF (.br 31 FF (.br 61 FF (.br 79 FF (.br 127 FF (.ext 152 FF .low) .low) (.br 127 FF .low .low)) (.br 79 FF (.br 127 FF .low .low) (.ext 115 FF .low))) (.ext 48 FF .low)) (.br 29 FF (.br 31 FF (.br 61 FF (.ext 71 FF .low) (.ext 66 FF .low)) .low) (.br 31 FF (.br 47 FF (.br 61 FF (.br 79 FF (.ext 124 FF .low) (.ext 97 FF .low)) (.ext 77 FF .low)) (.br 59 FF .low (.br 61 FF (.ext 65 FF .low) (.ext 64 FF .low)))) .low))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem okIn11 : checkTree [11, 3, 7, 13] 12 certIn11 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem okOut11 : checkTree [3, 7, 13] 12 certOut11 = true := by decide +kernel

-- Section 6. Entry point.

theorem kill_z5_e2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 2) (h43 : 43 ≤ padicValNat 2 n)
    (hm : padicValNat 2 n % 4 = 2) (h3 : 3 ∣ n) : False := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  set m := padicValNat 2 n
  set P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  have h5notP : 5 ∉ P := fun hx => (Finset.mem_filter.mp hx).2 (Finset.mem_singleton_self 5)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ 2 → c ∈ ({5} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ := facts hP hK E
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h13P : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
  have h3P : 3 ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num, ?_⟩, hnz (by norm_num)⟩
    exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, h.2.ne'⟩
  have hled : ¬ 5 ^ 2 ∣ ∏ p ∈ P, (p + 1) := by
    intro h25
    have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm
    have h125 : 5 ^ 3 ∣ (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) := by
      have h1 : 5 * 5 ^ 2 ∣ (2 ^ m + 1) * ∏ p ∈ P, (p + 1) := mul_dvd_mul h5m h25
      have h2 : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) ∣ (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) := by
        exact ⟨1 + 5 ^ 2, by ring⟩
      exact (show 5 ^ 3 = 5 * 5 ^ 2 by norm_num).symm ▸ (h1.trans h2)
    rw [E] at h125
    have h5rhs : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
      have : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
        convert h125 using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5 ^ 2)).mp this
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h5rhs with h52 | h5prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h52)
      omega
    · obtain ⟨q, hqP, h5q⟩ := (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 5).prime _).mp h5prod
      have hqeq : 5 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP q hqP).1).mp h5q
      exact h5notP (hqeq ▸ hqP)
  have C : Ctx P m :=
    ⟨hP, by simpa using E,
      fun c hc hc2 hc5 => S1 c hc hc2 (hnz hc5),
      fun c hc hc2 hc5 => S3 c hc hc2 (hnz hc5),
      fun c hc hc2 hc5 => S6 c hc hc2 (hnz hc5),
      fun p hp => S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) p hp,
      hled, h43⟩
  have h0 : St P [3, 7, 13] 11 := by
    refine ⟨fun x hx => ?_, by decide, fun p hp hlt => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h3P
      · exact h7P
      · exact h13P
    · have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      have hp5 : p ≠ 5 := fun e => h5notP (e ▸ hp)
      have hp_lo := hpp.two_le
      interval_cases p <;> first | (norm_num at hpp; done) | contradiction | decide
  by_cases h11 : 11 ∈ P
  · exact checkTree_sound C certIn11 [11, 3, 7, 13] 12 (incl_step h0 h11 (by decide)) okIn11
  · exact checkTree_sound C certOut11 [3, 7, 13] 12 (excl_step h0 h11) okOut11

end OMA.P_Erdos1052_z5_e2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, fun n h hS he h43 hm h3 _ _ => ?_⟩
  exact (OMA.P_Erdos1052_z5_e2.kill_z5_e2 h hS he h43 hm h3).elim
