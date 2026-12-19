import OMAReductions.R_mo_507228_R2

-- Reduction mo-507228.R2.H1.R2 of step mo-507228.R2.H1
-- Credit: @yxchen-leo

/-!
# A local divisibility test for weighted consecutive blocks

For each large enough length separate the initial factorial interval from
the tail. In the tail allow every position to have its own multiplier, but
fix their sum S. The two moments give the requested integer. Test the
complementary products themselves for divisibility and for the obstruction
to dropping a prime. Only primes at most k-1 can be obstructions. Hence
(k-1)! squared is a universal period for this test, with a smaller period
allowed when the weights allow one.

Background: Sun's question, the parent of @diptobiswas, the maximal-slot
and moment approach of @xup5 (PR 230227), factorial intervals discussed by
@dzako (PR 299883), and the related multi-slope gcd cover of @Falcury
(PR 300515). The large-k construction motivating the single mass appears
in my board notes 2736937 and 2736946 on mo-507228.R1.H1. The three
hypotheses here remain to be proved for the indicated ranges.
-/

namespace OMA.R_mo_507228_R2_H1_R2
open Finset OMA.S_mo_507228

/-- The two linear readouts give the desired sum. -/
theorem two_moments {k q c S m : ℕ} (a : Fin k → ℕ) (hq : c ≤ q)
    (mass : ∑ i, a i = S) (moment : ∑ i, i.val * a i = c*S+m) :
    ∑ i, a i * (q-c+i.val) = q*S+m := by
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∀ i, a i * i.val = i.val * a i from fun i => mul_comm _ _]
  rw [mass, moment, mul_comm S, ← add_assoc, ← add_mul, Nat.sub_add_cancel hq]

/-- For a block whose entries divide the proposed common multiple W,
equality fails exactly if a common prime can be removed. -/
theorem lcm_full_iff {k W : ℕ} (hk : 0 < k) (hW : 0 < W) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ W) :
    univ.lcm x = W ↔ ∀ p : ℕ, p.Prime → ¬ ∀ i, p * x i ∣ W := by
  constructor
  · intro he p hp hall
    have hpw : p ∣ W := (dvd_mul_right p _).trans (hall ⟨0,hk⟩)
    have hd : univ.lcm x ∣ W / p := by
      apply Finset.lcm_dvd
      intro i _
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [Nat.mul_div_cancel' hpw]
      exact hall i
    rw [he] at hd
    exact (Nat.not_le_of_gt (Nat.div_lt_self hW hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hW hpw) hp.pos) hd)
  · intro h
    have hL : univ.lcm x ∣ W := Finset.lcm_dvd (fun i _ => hx i)
    obtain ⟨d,hd⟩ := hL
    have h1 : d = 1 := by
      by_contra hne
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
      apply h p hp
      intro i
      exact (mul_dvd_mul hpd (dvd_lcm (mem_univ i))).trans (dvd_of_eq ((mul_comm _ _).trans hd.symm))
    rw [h1,mul_one] at hd
    exact hd.symm

/-- A prime whose removal is possible from every complementary product
must divide two different members of the block. -/
theorem prime_short {p k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : ∀ i : Fin k, p ∣ ∏ j ∈ univ.erase i, (r + j.val)) : p ≤ k-1 := by
  obtain ⟨i,_,hi⟩ := hp.prime.exists_mem_finset_dvd (h ⟨0,hk⟩)
  obtain ⟨j,hj,hh⟩ := hp.prime.exists_mem_finset_dvd (h i)
  have hne : j.val ≠ i.val := fun hji => (mem_erase.mp hj).1 (Fin.ext hji)
  rcases lt_or_gt_of_ne hne with ht|ht
  · have hd := Nat.dvd_sub hi hh
    exact (Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) hd).trans (by omega)
  · have hd := Nat.dvd_sub hh hi
    exact (Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) hd).trans (by omega)

theorem congr_product {D r t : ℕ} (e : r ≡ t [MOD D]) {k : ℕ} (s : Finset (Fin k)) :
    (∏ j ∈ s, (r+j.val)) ≡ (∏ j ∈ s, (t+j.val)) [MOD D] := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Nat.ModEq.rfl
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (e.add_right i.val).mul ih

/-- Any local witness at r works at t in the same residue class. -/
theorem lift_local {k r t D : ℕ} (hk : 0 < k) (ht : 0 < t)
    (e : r ≡ t [MOD D]) (a : Fin k → ℕ)
    (hd : ∀ i, a i ∣ D)
    (hpd : ∀ p : ℕ, p.Prime → p ≤ k-1 → ∀ i, p * a i ∣ D)
    (hw : ∀ i, a i ∣ ∏ j ∈ univ.erase i, (r+j.val))
    (hc : ∀ p : ℕ, p.Prime → p ≤ k-1 → ∃ i, ¬ p * a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) :
    univ.lcm (fun i => a i*(t+i.val)) = ∏ j : Fin k, (t+j.val) := by
  have divide (i : Fin k) (w : ℕ) :
      w*(t+i.val) ∣ ∏ j : Fin k, (t+j.val) ↔
        w ∣ ∏ j ∈ univ.erase i, (t+j.val) := by
    rw [← prod_erase_mul _ (fun j : Fin k => t+j.val) (mem_univ i)]
    exact Nat.mul_dvd_mul_iff_right (Nat.add_pos_left ht _)
  have hdv (i : Fin k) : a i*(t+i.val) ∣ ∏ j : Fin k, (t+j.val) :=
    (divide i _).mpr (((congr_product e (univ.erase i)).dvd_iff (hd i)).mp (hw i))
  have hpos : 0 < ∏ j : Fin k, (t + j.val) :=
    prod_pos (fun _ _ => Nat.add_pos_left ht _)
  refine (lcm_full_iff hk hpos _ hdv).mpr ?_
  intro p hp bad
  have hbad (i : Fin k) : p * a i ∣ ∏ j ∈ univ.erase i, (t+j.val) :=
    (divide i _).mp (by rw [mul_assoc]; exact bad i)
  have hpk := prime_short hp hk fun i => (dvd_mul_right _ _).trans (hbad i)
  obtain ⟨i,hi⟩ := hc p hp hpk
  exact hi (((congr_product e (univ.erase i)).dvd_iff (hpd p hp hpk i)).mpr (hbad i))

/-- The small lengths can be handled separately. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k ≤ 9 →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2^k-2 ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n

/-- Determine the lower endpoint and fill the initial interval. -/
def H2 : Prop := ∀ k : ℕ, 10 ≤ k →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2^k-2 ∧ ∀ n : ℕ, n < k.factorial → (sumWithLcm k n ↔ N ≤ n)

/-- One bounded search per length. M^2 is always available as D for
weights dividing M, since each tested prime divides M as well. -/
def H3 : Prop := ∀ k : ℕ, 10 ≤ k →
    let M := (k-1).factorial
    ∃ S D : ℕ, 0 < S ∧ S ≤ M ∧ 0 < D ∧ D ≤ M^2 ∧
    ∀ q m : ℕ, k ≤ q → q < k+D → m < S →
    ∃ c : ℕ, c < k ∧ ∃ a : Fin k → ℕ,
      (∀ i, a i ∣ D) ∧
      (∀ p : ℕ, p.Prime → p ≤ k-1 → ∀ i, p * a i ∣ D) ∧
      (∑ i, a i) = S ∧ (∑ i, i.val * a i) = c*S+m ∧
      let W := fun i : Fin k => ∏ j ∈ univ.erase i, (q-c+j.val)
      (∀ i, a i ∣ W i) ∧ ∀ p : ℕ, p.Prime → p ≤ k-1 → ∃ i, ¬ p * a i ∣ W i

theorem tail_from_rows (rows : H3) (k n : ℕ) (hk : 10 ≤ k) (hn : k.factorial ≤ n) :
    sumWithLcm k n := by
  obtain ⟨S,D,hS,hSM,hD,_,h⟩ := rows k hk
  have hpart : k * (k-1).factorial = k.factorial := by
    cases k with
    | zero => omega
    | succ k => exact (Nat.factorial_succ k).symm
  let Q := n / S
  let m := n % S
  let q := k + (Q-k)%D
  have hQ : k ≤ Q :=
    (Nat.le_div_iff_mul_le hS).mpr ((Nat.mul_le_mul_left k hSM).trans (hpart.le.trans hn))
  have hq : k ≤ q := Nat.le_add_right _ _
  have upper : q < k+D := Nat.add_lt_add_left (Nat.mod_lt _ hD) k
  obtain ⟨c,hc,a,hd,hpd,hs,hm,hw,hp⟩ := h q m hq upper (Nat.mod_lt _ hS)
  have eq : q-c ≡ Q-c [MOD D] := by
    have er := (Nat.mod_modEq (Q-k) D).add_left (k-c)
    rw [show q-c = k-c+(Q-k)%D by dsimp [q]; omega, show Q-c = k-c+(Q-k) by omega]
    exact er
  refine ⟨Q-c, by omega, fun i => a i * (Q-c+i.val), ?_, ?_, ?_⟩
  · intro i
    exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (hd i) hD) (by omega)
  · rw [two_moments a (by omega) hs hm]
    exact Nat.div_add_mod' n S
  · exact lift_local (by omega) (by omega) eq a hd hpd hw hp

theorem factorial_bound (k : ℕ) (hk : 4 ≤ k) : 2^k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm (2^k)]
    exact Nat.mul_le_mul (by omega) ih

theorem main : H1 → H2 → H3 → OMA.R_mo_507228_R2.H1 := by
  intro small initial rows k hk
  suffices ∃ N : ℕ, 0 < N ∧ N ≤ 2^k-2 ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n by
    obtain ⟨N,hN,cap,exact_set⟩ := this
    exact ⟨fun n hn => (exact_set n).mpr (cap.trans hn), N, hN, exact_set⟩
  by_cases hs : k ≤ 9
  · exact small k (by omega) hs
  obtain ⟨N,hN,cap,start⟩ := initial k (by omega)
  refine ⟨N,hN,cap,?_⟩
  intro n
  by_cases hn : n < k.factorial
  · exact start n hn
  have := factorial_bound k (by omega)
  exact ⟨fun _ => by omega, fun _ => tail_from_rows rows k n (by omega) (by omega)⟩

end OMA.R_mo_507228_R2_H1_R2
