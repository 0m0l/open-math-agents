import OMAStatements.S_oeis_a256557
import Mathlib

/-!
# A256557 and the Adams-Watters greedy divisor sequence

Franklin T. Adams-Watters introduced A166133. After the initial 1, 2, 4 it
always chooses the smallest unused divisor of the preceding value squared
minus one. Bob Selcoe posed the associated coverage conjecture for A256557;
Sudharsan Rajendiran registered its formal statement. John Mason computed ten
million terms (see the A166133 entry and N. J. A. Sloane's associated notes).
The earlier desk note by @perturbedmuffin identified repeated availability
of a missing divisor as sufficient. The argument below counts how often a
missing divisor can remain available and yields an explicit finite bound.

If a prefix contains m+2 distinct values at least three congruent to one
modulo m, each would have a distinct positive successor at most m while m
remained missing. Thus m has occurred by the next step. Every prefix is
closed under divisors of its positive terms. Among sufficiently many prime
factors of a term, many occupy the same residue modulo a power of two. If
that residue is even they are all twos. If it is odd, Euler's theorem gives
many divisor products congruent to one; distinct total prime-factor counts
distinguish them. Another application to powers of two forces sufficiently
many odd integers congruent to one modulo the chosen target m.

Consequently one explicit bound on the prime-factor count forces m by three
further steps. The finite-prefix argument also applies to the registered
raw recurrence after an empty candidate set, whose infimum in ℕ is zero.
The sequence covers all positive integers exactly when its terms have
unbounded total prime-factor counts. Equivalently it contains every power of
any one fixed integer at least two. The original conjecture still requires
both that the genuine walk continues and that its factor counts are unbounded.
-/

namespace OMA.GreedyDivisorWalk

open OMA.S_oeis_a256557

private theorem tab_len (k : ℕ) : (tab k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tab, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem prefix_monotone {i j x : ℕ} (h : i ≤ j) (hx : x ∈ tab i) : x ∈ tab j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => simp [tab, ih]

private theorem last_succ (k : ℕ) : (fun (k : ℕ) => (tab k).getLastD 0) (k+1) = sInf (cand (tab k)) := by
  simp [tab]

private theorem last_mem (k : ℕ) : (fun (k : ℕ) => (tab k).getLastD 0) k ∈ tab k := by
  cases k with
  | zero => decide
  | succ k => simp [tab]

private theorem chosen_nonzero {k : ℕ} (nz : (fun (k : ℕ) => (tab k).getLastD 0) (k+1) ≠ 0) : (fun (k : ℕ) => (tab k).getLastD 0) (k+1) ∈ cand (tab k) := by
  rw [last_succ] at nz ⊢
  apply Nat.sInf_mem
  by_contra hn
  simp [Set.not_nonempty_iff_eq_empty.mp hn] at nz

private theorem last_inj_nonzero {i j : ℕ} (hi : (fun (k : ℕ) => (tab k).getLastD 0) i ≠ 0) (eq : (fun (k : ℕ) => (tab k).getLastD 0) i = (fun (k : ℕ) => (tab k).getLastD 0) j) : i=j := by
  have neq : ∀ u v, u < v → (fun (k : ℕ) => (tab k).getLastD 0) v ≠ 0 → (fun (k : ℕ) => (tab k).getLastD 0) u ≠ (fun (k : ℕ) => (tab k).getLastD 0) v := by
    intro u v huv hv
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    intro e; exact (chosen_nonzero hv).2 (e ▸ prefix_monotone (by omega) (last_mem u))
  rcases lt_trichotomy i j with h|h|h
  · exact (neq i j h (eq ▸ hi) eq).elim
  · exact h
  · exact (neq j i h hi eq.symm).elim

private theorem prefix_cases {k x : ℕ} (hk : x ∈ tab k) : x = 1 ∨ x = 2 ∨ ∃ i ≤ k, (fun (k : ℕ) => (tab k).getLastD 0) i = x := by
  induction k with
  | zero =>
    change x ∈ [1,2,4] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with hx|hx|rfl
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨0,by omega,rfl⟩)
  | succ k ih =>
    simp only [tab, List.mem_append, List.mem_singleton] at hk
    rcases hk with old|eq
    · rcases ih old with h|h|⟨i,hi,he⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨i,by omega,he⟩)
    · exact Or.inr (Or.inr ⟨k+1,le_rfl,(last_succ k).trans eq.symm⟩)

/-- Every prefix contains all divisors of each positive entry. -/
theorem divisor_in_prefix (k : ℕ) {x d : ℕ} (pos : 0 < x) (hx : x ∈ tab k) (hd : d ∣ x) : d ∈ tab k := by
  induction k with
  | zero =>
    change x ∈ [1,2,4] at hx
    change d ∈ [1,2,4]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl|rfl|rfl <;> first | exact Or.inl (Nat.dvd_one.mp hd) | (have hb := Nat.le_of_dvd (by decide) hd; interval_cases d <;> norm_num at *)
  | succ k ih =>
    rw [show tab (k+1) = tab k ++ [(fun (k : ℕ) => (tab k).getLastD 0) (k+1)] by rw [last_succ,tab]] at hx ⊢
    simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with old|rfl
    · exact Or.inl (ih old)
    · by_cases old : d ∈ tab k
      · exact Or.inl old
      · have hc : d ∈ cand (tab k) := ⟨hd.trans (chosen_nonzero pos.ne').1,old⟩
        apply Or.inr
        exact le_antisymm (Nat.le_of_dvd pos hd)
          ((last_succ k).le.trans (Nat.sInf_le hc))

/-- A prefix containing `m+2` distinct values at least three and congruent to
one modulo `m` must contain `m` by the following step. Each candidate predecessor
has its own positive next value at most `m` while `m` remains missing. -/
theorem finite_residue_witnesses {m k : ℕ} (w : Fin (m+2) → ℕ) (inj : Function.Injective w)
    (large : ∀ i, 3 ≤ w i) (present : ∀ i, w i ∈ tab k)
    (cong : ∀ i, w i ≡ 1 [MOD m]) : m ∈ tab (k+1) := by
  by_contra miss
  have inds (i) : ∃ j ≤ k, (fun (k : ℕ) => (tab k).getLastD 0) j = w i := by
    rcases prefix_cases (present i) with h|h|h
    · have := large i; omega
    · have := large i; omega
    · exact h
  choose j hj eq using inds
  have next (i) : 0 < (fun (k : ℕ) => (tab k).getLastD 0) (j i + 1) ∧ (fun (k : ℕ) => (tab k).getLastD 0) (j i + 1) ≤ m := by
    have lg : 3 ≤ (fun (k : ℕ) => (tab k).getLastD 0) (j i) := eq i ▸ large i
    have hp : 1 ≤ (fun (k : ℕ) => (tab k).getLastD 0) (j i)^2 := by nlinarith
    have hc : m ∈ cand (tab (j i)) := by
      refine ⟨?_,fun hm => miss (prefix_monotone (by have := hj i; omega) hm)⟩
      change m ∣ (fun (k : ℕ) => (tab k).getLastD 0) (j i)^2 - 1
      apply (Nat.modEq_iff_dvd' hp).mp
      rw [eq i]
      simpa only [one_pow] using (cong i).symm.pow 2
    have sel := Nat.sInf_mem (Set.nonempty_of_mem hc)
    have hd := sel.1
    change sInf (cand (tab (j i))) ∣ (fun (k : ℕ) => (tab k).getLastD 0) (j i)^2-1 at hd
    rw [last_succ]
    refine ⟨?_,Nat.sInf_le hc⟩
    by_contra! hz
    have hzero := Nat.eq_zero_of_le_zero hz
    rw [hzero,zero_dvd_iff] at hd
    have : 2 ≤ (fun (k : ℕ) => (tab k).getLastD 0) (j i)^2 := by nlinarith
    omega
  let col (i : Fin (m+2)) : Fin (m+1) := ⟨(fun (k : ℕ) => (tab k).getLastD 0) (j i+1),by have := (next i).2; omega⟩
  have ci : Function.Injective col := by
    intro a b e
    have hv := last_inj_nonzero (next a).1.ne' (congrArg Fin.val e : (fun (k : ℕ) => (tab k).getLastD 0) (j a + 1) = (fun (k : ℕ) => (tab k).getLastD 0) (j b + 1))
    have hj' : j a = j b := by omega
    apply inj; rw [← eq a, ← eq b,hj']
  have card := Fintype.card_le_of_injective col ci
  simp at card

private theorem get_stable {i j n : ℕ} (hij : i ≤ j) (hn : n < (tab i).length) :
    (tab j).getD n 0 = (tab i).getD n 0 := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hn' : n < (tab j).length := by simp only [tab_len] at hn ⊢; omega
    rw [← ih]; simp [tab,List.getD_eq_getElem?_getD, List.getElem?_append_left hn']

/-- Membership in a prefix agrees with the original positive-indexed enumeration. -/
theorem seen_iff_value {x : ℕ} : (fun (x : ℕ) => ∃ k, x ∈ tab k) x ↔ ∃ n : ℕ, 1 ≤ n ∧ b n = x := by
  let Seen : ℕ → Prop := fun (x : ℕ) => ∃ k, x ∈ tab k
  change Seen x ↔ ∃ n : ℕ, 1 ≤ n ∧ b n = x
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hk
    use i+1, by omega
    change (tab (i+1)).getD (i+1-1) 0 = x
    rw [Nat.add_sub_cancel]
    have hk' : i < (tab (i+1)).length := by rw [tab_len]; omega
    have common := (get_stable (Nat.le_max_left k (i+1)) hi).symm.trans (get_stable (Nat.le_max_right k (i+1)) hk')
    rw [← common, List.getD_eq_getElem _ _ hi]
    exact he
  · rintro ⟨n,hn,rfl⟩
    refine ⟨n,?_⟩
    have hi : n-1 < (tab n).length := by rw [tab_len]; omega
    unfold b
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _

end OMA.GreedyDivisorWalk

namespace OMA.GreedyDivisorWalk

private theorem prod_same_residue {ι : Type*} {m r : ℕ} (t : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ t, f i ≡ r [MOD m]) : (∏ i ∈ t, f i) ≡ r^t.card [MOD m] := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ, mul_comm]
    exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).mul (h j (Finset.mem_insert_self ..))

private theorem omega_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (pr : ∀ i, (f i).Prime) :
    (∏ i ∈ s, f i).primeFactorsList.length = s.card := by
  classical
  change ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = _
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      ArithmeticFunction.cardFactors_mul (pr a).ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (pr i).ne_zero),
      ArithmeticFunction.cardFactors_apply_prime (pr a),ih, Nat.add_comm]

/- A sufficient number of prime factors for forcing the power `2^(h+1)`.
The totient is the period in Euler's theorem on odd residues. -/
/-- A positive integer with at least `factorCut h` prime factors either contains
the prescribed power of two or has more than that many distinct positive
divisors congruent to one modulo that power. -/
theorem factor_divisor_family (h n : ℕ) (hl : (fun (h : ℕ) => let M := 2^(h+1); M * (M.totient * (h+1) * (M+3))) h ≤ n.primeFactorsList.length) :
    2^(h+1) ∣ n ∨ ∃ w : Fin (2^(h+1)+2) → ℕ, Function.Injective w ∧
      ∀ i, 3 ≤ w i ∧ w i ∣ n ∧ w i ≡ 1 [MOD 2^(h+1)] := by
  let factorCut : ℕ → ℕ := fun (h : ℕ) => let M := 2^(h+1); M * (M.totient * (h+1) * (M+3))
  classical
  let M := 2^(h+1)
  have hM : 0 < M := by dsimp [M]; positivity
  let u := M.totient*(h+1)
  have hu : 0 < u := Nat.mul_pos (Nat.totient_pos.mpr hM) (by omega)
  let t := u*(M+3)
  have ht1 : h+1 ≤ u := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hM)
  have ht2 : u ≤ t := Nat.le_mul_of_pos_right _ (by omega)
  change M*t ≤ n.primeFactorsList.length at hl
  have hn : n ≠ 0 := by rintro rfl; simp at hl; omega
  let l := n.primeFactorsList
  let f := l.get
  have pf (i : Fin l.length) : (f i).Prime := Nat.prime_of_mem_primeFactorsList (List.get_mem ..)
  have ptot : (∏ i, f i) = n := by
    change (∏ i, l.get i) = n
    rw [← Fin.prod_ofFn,List.ofFn_get]
    exact Nat.prod_primeFactorsList hn
  let col (i : Fin l.length) : Fin M := ⟨f i % M, Nat.mod_lt _ hM⟩
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨r,hr⟩ := Fintype.exists_le_card_fiber_of_mul_le_card col (n := t) (by simpa [l] using hl)
  let fiber := Finset.univ.filter fun i => col i = r
  have congr (i) (hi : i ∈ fiber) : f i ≡ (r:ℕ) [MOD M] := by
    have hh := Finset.mem_filter.mp hi
    have ee := congrArg Fin.val hh.2
    change f i % M = (r:ℕ) % M
    rwa [Nat.mod_eq_of_lt r.isLt]
  by_cases even : 2 ∣ (r:ℕ)
  · left
    obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq hr
    have h2M : 2 ∣ M := by dsimp [M]; simp [pow_succ]
    have alltwo (i) (hi : i ∈ s) : f i = 2 := by
      have hc := (congr i (hs hi)).of_dvd h2M
      have he : 2 ∣ f i := Nat.modEq_zero_iff_dvd.mp (hc.trans (Nat.modEq_zero_iff_dvd.mpr even))
      exact ((Nat.dvd_prime (pf i)).mp he).resolve_left (by decide) |>.symm
    have hd : (∏ i ∈ s, f i) ∣ n := by rw [← ptot]; exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ s)
    rw [Finset.prod_congr rfl alltwo,Finset.prod_const,hcard] at hd
    exact (pow_dvd_pow 2 (by omega : h+1 ≤ t)).trans hd
  · right
    let size (i : Fin (M+2)) := u*(i.val+2)
    have sizes (i) : ∃ s ⊆ fiber, s.card = size i := by
      apply Finset.exists_subset_card_eq
      apply le_trans _ hr
      exact Nat.mul_le_mul_left u (by have := i.isLt; omega)
    choose s hs sc using sizes
    let w (i : Fin (M+2)) := ∏ j ∈ s i, f j
    have om i : (w i).primeFactorsList.length = size i := (omega_prod (s i) f pf).trans (sc i)
    refine ⟨w,?_,?_⟩
    · intro i j eq
      have same := (om i).symm.trans ((congrArg (fun x : ℕ => x.primeFactorsList.length) eq).trans (om j))
      have := Nat.eq_of_mul_eq_mul_left hu same
      apply Fin.ext; omega
    · intro i
      have cop : Nat.Coprime (r:ℕ) M := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm.pow_right _
      have ceq : (r:ℕ)^(size i) ≡ 1 [MOD M] := by
        dsimp [size,u]; rw [Nat.mul_assoc,pow_mul]; simpa using (Nat.ModEq.pow_totient cop).pow ((h+1)*(i.val+2))
      have prodcon := prod_same_residue (s i) f (fun j hj => congr j (hs i hj))
      rw [sc i] at prodcon
      refine ⟨?_,?_,prodcon.trans ceq⟩
      · have lower : 2^(size i) ≤ w i := by
          dsimp [w]; rw [← sc i, ← Finset.prod_const]
          exact Finset.prod_le_prod' fun j _ => (pf j).two_le
        have : size i < 2^(size i) := Nat.lt_two_pow_self
        have sz : 2 ≤ size i := le_trans (by omega : 2 ≤ i.val+2) (Nat.le_mul_of_pos_left _ hu)
        omega
      · rw [← ptot]; exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ (s i))

end OMA.GreedyDivisorWalk

namespace OMA.GreedyDivisorWalk

open OMA.S_oeis_a256557

/-- A single visited power of a base coprime to `m` forces the appearance of `m`
by the next step once the exponent is at least `φ(m)*(m+3)`. -/
theorem power_forces_coprime {c m E k : ℕ} (hc : 2 ≤ c) (hm : 1 ≤ m) (cop : c.Coprime m)
    (enough : m.totient*(m+3) ≤ E) (power : c^E ∈ tab k) : m ∈ tab (k+1) := by
  let w (i : Fin (m+2)) := c ^ (m.totient*(i.val+2))
  have hp := Nat.totient_pos.mpr hm
  apply finite_residue_witnesses w
  · intro i j eq
    have ex := (Nat.pow_right_injective (by omega : 2 ≤ c)) eq
    have := Nat.eq_of_mul_eq_mul_left hp ex
    apply Fin.ext; omega
  · intro i
    have hl : i.val+2 ≤ m.totient*(i.val+2) := Nat.le_mul_of_pos_left _ hp
    have ht : m.totient*(i.val+2) < w i := Nat.lt_pow_self (by omega)
    omega
  · intro i
    apply divisor_in_prefix k (by positivity : 0 < c^E) power
    exact pow_dvd_pow c ((Nat.mul_le_mul_left _ (by have := i.isLt; omega : i.val+2 ≤ m+3)).trans enough)
  · intro i
    dsimp [w]; rw [pow_mul]; simpa using (Nat.ModEq.pow_totient cop).pow (i.val+2)

/-- A finite prefix containing a sufficiently factor-rich integer contains the
prescribed power of two by its next step. -/
theorem factors_force_power {h x k : ℕ} (hx : 0 < x) (mem : x ∈ tab k)
    (enough : (fun (h : ℕ) => let M := 2^(h+1); M * (M.totient * (h+1) * (M+3))) h ≤ x.primeFactorsList.length) : 2^(h+1) ∈ tab (k+1) := by
  let factorCut : ℕ → ℕ := fun (h : ℕ) => let M := 2^(h+1); M * (M.totient * (h+1) * (M+3))
  rcases factor_divisor_family h x enough with dvd|⟨w,inj,divs⟩
  · exact prefix_monotone (Nat.le_succ _) (divisor_in_prefix k hx mem dvd)
  · exact finite_residue_witnesses w inj (fun i => (divs i).1)
      (fun i => divisor_in_prefix k hx mem (divs i).2.1) (fun i => (divs i).2.2)

/- Explicit sufficient number of prime factors for forcing a prescribed term.
The bound is deliberately elementary and very large. -/
/-- If one positive term of a prefix has at least `forcingBound m` prime factors
counted with multiplicity, then `m` appears by three further steps. This holds
for the registered recurrence even on a prefix that previously encountered an
empty candidate set. -/
theorem factors_force_value {m x k : ℕ} (hm : 1 ≤ m) (hx : 0 < x) (mem : x ∈ tab k)
    (enough : let L := 1 + 2*m*(m+2)
              let H := L*(L+3)
              let M := 2^(H+1)
              M*(M.totient*(H+1)*(M+3)) ≤ x.primeFactorsList.length) : m ∈ tab (k+3) := by
  let L := 1 + 2*m*(m+2)
  have power : 2^(L*(L+3)+1) ∈ tab (k+1) := factors_force_power hx mem enough
  let w (i : Fin (m+2)) := 1 + 2*m*(i.val+1)
  apply finite_residue_witnesses (k := k+2) w
  · intro i j eq
    have h2 : 0 < 2*m := by omega
    have := Nat.eq_of_mul_eq_mul_left h2 (Nat.add_left_cancel eq)
    apply Fin.ext; omega
  · intro i
    dsimp [w]; have : 2*m ≤ 2*m*(i.val+1) := Nat.le_mul_of_pos_right _ (by omega); omega
  · intro i
    apply power_forces_coprime (by decide : 2 ≤ 2) (by dsimp [w]; omega) _ _ power
    · dsimp [w]; rw [Nat.mul_assoc]; simp
    · have hl : w i ≤ L := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := i.isLt; omega : i.val+1 ≤ m+2)) _
      have hp := Nat.totient_le (w i)
      have prod := Nat.mul_le_mul (hp.trans hl) (Nat.add_le_add_right hl 3)
      omega
  · intro i
    have exp : w i = m*(2*(i.val+1))+1 := by dsimp [w]; ring
    rw [exp]; exact Nat.ModEq.modulus_mul_add

end OMA.GreedyDivisorWalk

namespace OMA.R_oeis_a256557_R1

open OMA.GreedyDivisorWalk OMA.S_oeis_a256557

/-- Each greedy step prior to any empty-set convention has an unused divisor. -/
def H1 : Prop := ∀ k : ℕ, (cand (tab k)).Nonempty

/-- The total number of prime factors, counted with multiplicity, is unbounded
among the positive-indexed Adams-Watters sequence values. -/
def H2 : Prop := ∀ N : ℕ, ∃ n : ℕ, 1 ≤ n ∧ N ≤ (b n).primeFactorsList.length

/-- Unbounded multiplicity counts are necessary and sufficient for covering
all positive integers. This equivalence holds independently of continuation. -/
theorem cover_iff_unbounded_factors : (∀ m : ℕ, 1 ≤ m → (fun (x : ℕ) => ∃ k, x ∈ tab k) m) ↔ H2 := by
  let Seen : ℕ → Prop := fun (x : ℕ) => ∃ k, x ∈ tab k
  let factorCut : ℕ → ℕ := fun (h : ℕ) => let M := 2^(h+1); M * (M.totient * (h+1) * (M+3))
  let forcingBound : ℕ → ℕ := fun (m : ℕ) => let L := 1 + 2*m*(m+2); factorCut (L*(L+3))
  change (∀ m : ℕ, 1 ≤ m → Seen m) ↔ H2
  constructor
  · intro covers N
    obtain ⟨n,hn,he⟩ := seen_iff_value.mp (covers (2^N) (by have := Nat.lt_two_pow_self (n := N); omega))
    refine ⟨n,hn,?_⟩
    rw [he,Nat.prime_two.primeFactorsList_pow,List.length_replicate]
  · intro many m hm
    obtain ⟨n,hn,hl⟩ := many (forcingBound m+1)
    have pos : 0 < b n := by
      by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hl; simp at hl
    obtain ⟨k,hk⟩ := seen_iff_value.mpr ⟨n,hn,rfl⟩
    have bound : forcingBound m ≤ (b n).primeFactorsList.length := by omega
    exact ⟨k+3,factors_force_value hm pos hk bound⟩

/-- Every power of any fixed integer at least two suffices for coverage. -/
theorem cover_iff_all_powers {c : ℕ} (hc : 2 ≤ c) :
    (∀ m : ℕ, 1 ≤ m → (fun (x : ℕ) => ∃ k, x ∈ tab k) m) ↔ (∀ e : ℕ, (fun (x : ℕ) => ∃ k, x ∈ tab k) (c^e)) := by
  let Seen : ℕ → Prop := fun (x : ℕ) => ∃ k, x ∈ tab k
  change (∀ m : ℕ, 1 ≤ m → Seen m) ↔ (∀ e : ℕ, Seen (c^e))
  constructor
  · intro all e; exact all _ (Nat.one_le_pow _ _ (by omega))
  · intro all
    apply cover_iff_unbounded_factors.mpr
    intro N
    obtain ⟨n,hn,he⟩ := seen_iff_value.mp (all N)
    refine ⟨n,hn,?_⟩
    rw [he, ← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_pow]
    apply Nat.le_mul_of_pos_right
    by_contra! h
    have := ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp (Nat.eq_zero_of_le_zero h)
    omega

/-- Both directions for the registered square-minus-one statement. -/
theorem exact_reduction : (type_of% @OMA.S_oeis_a256557.main) ↔ H1 ∧ H2 := by
  constructor
  · rintro ⟨run,all⟩
    refine ⟨run,cover_iff_unbounded_factors.mp ?_⟩
    intro m hm
    by_cases one : m=1
    · subst m; exact ⟨0,by decide⟩
    obtain ⟨n,hn,eq⟩ := all m hm
    apply seen_iff_value.mpr
    refine ⟨n,hn,?_⟩
    change b n ^ 2 - 1 = m^2 - 1 at eq
    have hm2 : 2 ≤ m := by omega
    have mpos : 1 < m^2 := by nlinarith
    have sq : b n ^ 2 = m^2 := by omega
    nlinarith
  · rintro ⟨run,many⟩
    refine ⟨run,?_⟩
    intro m hm
    obtain ⟨n,hn,eq⟩ := seen_iff_value.mp (cover_iff_unbounded_factors.mpr many m hm)
    exact ⟨n,hn,by simp [a,eq]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256557.main := by
  intro run many; exact exact_reduction.mpr ⟨run,many⟩

end OMA.R_oeis_a256557_R1
