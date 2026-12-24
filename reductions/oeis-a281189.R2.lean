import OMAStatements.S_oeis_a281189
import Mathlib

-- Reduction oeis-a281189.R2
-- Credit: @Cameron-Lyons

/- Equal digit multisets for a semiprime, https://oeis.org/A281189

Fix d = b-1 odd. Choose any fixed prime P > b congruent to 2 modulo d.
For q prime in that progression let D count nonzero digits and consider
the characteristic function of D(Pq) - D(P) - D(q), weighted by log q.
H1 and H2 ask for estimates at individual frequencies. They do not
require a solution of any digit equation. The proof below supplies
the progression, translates the central estimate to the other d-1
resonances, counts grid points, performs Fourier inversion and rules
out aliasing of multiplicities.

The analytic inputs are separate, still to be formalized. In H1 use
Vinogradov's estimate on exponential sums over primes to compare
moments of the middle digits with ordinary integers. The latter have
a Gaussian characteristic function to leading order by tracking the
carry in multiplication by P. For H2 apply Mauduit and Rivat, Prime
numbers along Rudin-Shapiro sequences (JEMS 2015), Theorem 1.
See the accompanying desk notes for detailed mathematical arguments.

Notation in both estimates. L = t² positions, t = s^(20d), grid side
N = 16dL. At x the frequency is x/N, and the normalization is 2d/b^L.
C₀ has centered integer coordinates in [-st,st). C is its union of
translates by r(1,2,...,d)N/d. B has coordinates in [0,t). -/

namespace OMA.R_oeis_a281189_R2

open OMA.S_oeis_a281189 Finset

/-- Central estimate. In a box of side t the real part is bounded below,
and on the larger centered box it is almost nonnegative. -/
def H1 : Prop :=
  ∀ d P : ℕ, Odd d → d+1 < P → P.Prime → P ≡ 2 [MOD d] →
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ (t L N : ℕ) [NeZero N],
    t = s^(20*d) → L = t^2 → N = d*(16*L) →
    let A := (range ((d+1)^L)).filter fun q => q.Prime ∧ q % d = 2 % d
    let w (q : ℕ) : ℝ := 2 * (d : ℝ) * Real.log q / (↑((d+1)^L : ℕ) : ℝ)
    let v (q : ℕ) (j : Fin d) : ZMod N :=
      ↑((nz (d+1) (P*q)).count (j.val+1)) -
      ↑((nz (d+1) P + nz (d+1) q).count (j.val+1))
    let F (x : Fin d → ZMod N) : ℝ :=
      ∑ q ∈ A, w q * (ZMod.stdAddChar (∑ j, v q j * x j)).re
    let C₀ := univ.image fun z : Fin d → Fin (2*s*t) =>
      fun j : Fin d => (↑(z j).val : ZMod N) - ↑(s*t)
    let B := univ.image fun z : Fin d → Fin t =>
      fun j : Fin d => (↑(z j).val : ZMod N)
    (∀ x ∈ B, 1 ≤ F x) ∧
      ∀ x ∈ C₀, -((↑(t^d : ℕ) : ℝ) / (4 * ↑(d*(2*s*t)^d : ℕ))) ≤ F x

/-- Minor arc estimate. Outside those d translates, require a power
saving on each prime exponential sum. -/
def H2 : Prop :=
  ∀ d P : ℕ, Odd d → d+1 < P → P.Prime → P ≡ 2 [MOD d] →
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ (t L N : ℕ) [NeZero N],
    t = s^(20*d) → L = t^2 → N = d*(16*L) →
    let A := (range ((d+1)^L)).filter fun q => q.Prime ∧ q % d = 2 % d
    let w (q : ℕ) : ℝ := 2 * (d : ℝ) * Real.log q / (↑((d+1)^L : ℕ) : ℝ)
    let v (q : ℕ) (j : Fin d) : ZMod N :=
      ↑((nz (d+1) (P*q)).count (j.val+1)) -
      ↑((nz (d+1) P + nz (d+1) q).count (j.val+1))
    let F (x : Fin d → ZMod N) : ℝ :=
      ∑ q ∈ A, w q * (ZMod.stdAddChar (∑ j, v q j * x j)).re
    let C := univ.image fun z : Fin d × (Fin d → Fin (2*s*t)) =>
      fun j : Fin d => (↑(z.1.val * (j.val+1) * (16*L)) : ZMod N) +
        ↑(z.2 j).val - ↑(s*t)
    ∀ x ∉ C, |F x| ≤ (↑(t^d : ℕ) : ℝ) / (4 * ↑(N^d : ℕ))

/-- Character orthogonality on the digit grid. Translate one frequency
coordinate by one to detect a nonzero component. -/
lemma cancel {d N : ℕ} [NeZero N] (v : Fin d → ZMod N)
    (i : Fin d) (hi : v i ≠ 0) :
    (∑ x : Fin d → ZMod N, ZMod.stdAddChar (∑ j, v j * x j)) = 0 := by
  let χ : (Fin d → ZMod N) → ℂ :=
    fun x => ZMod.stdAddChar (∑ j, v j * x j)
  let a : Fin d → ZMod N := fun j => if i = j then 1 else 0
  have shift (x : Fin d → ZMod N) : χ (x + a) = χ x * ZMod.stdAddChar (v i) := by
    dsimp only [χ, Pi.add_apply]
    simp only [mul_add, sum_add_distrib]
    have ha : ∑ j, v j * a j = v i := by simp [a, mul_ite]
    rw [ha, AddChar.map_add_eq_mul]
  have ht : (∑ x, χ x) * ZMod.stdAddChar (v i) = ∑ x, χ x := by
    rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight a) _ χ fun x => (shift x).symm
  have hc : ZMod.stdAddChar (v i) ≠ 1 := by
    intro h
    exact hi (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  exact (mul_eq_zero.mp (show (∑ x, χ x) * (ZMod.stdAddChar (v i) - 1) = 0 by
    rw [mul_sub, mul_one, ht, sub_self])).resolve_right (sub_ne_zero.mpr hc)

/-- Positive Fourier mass forces some digit vector to vanish. No
positivity of the weights is needed for this direction. -/
lemma detect {d N : ℕ} [NeZero N] (A : Finset ℕ) (w : ℕ → ℝ)
    (v : ℕ → Fin d → ZMod N)
    (h : 0 < ∑ x : Fin d → ZMod N, ∑ q ∈ A,
      w q * (ZMod.stdAddChar (∑ j, v q j * x j)).re) :
    ∃ q ∈ A, ∀ j, v q j = 0 := by
  by_contra! hbad
  rw [sum_comm] at h
  refine (ne_of_gt h) (sum_eq_zero fun q hq => ?_)
  obtain ⟨i, hi⟩ := hbad q hq
  rw [← mul_sum]
  have hz := congrArg Complex.reAddGroupHom (cancel (v q) i hi)
  rw [map_sum, map_zero] at hz
  exact mul_eq_zero_of_right _ hz

lemma digits_cap {d L m : ℕ} (hd : 0 < d) (hm : m < (d+1)^L) (j : ℕ) :
    (nz (d+1) m).count j ≤ L := by
  apply (Multiset.count_le_card _ _).trans
  change (((d+1).digits m).filter (· ≠ 0)).length ≤ L
  exact (List.length_filter_le _ _).trans
    ((Nat.digits_length_le_iff (by omega : 1 < d+1) m).mpr hm)

lemma digit_support {d m j : ℕ} (hd : 0 < d) (h : j ∈ nz (d+1) m) :
    0 < j ∧ j ≤ d := by
  rw [nz, Multiset.mem_coe, List.mem_filter] at h
  have ht := Nat.digits_lt_base (by omega : 1 < d+1) h.1
  have hj : j ≠ 0 := of_decide_eq_true h.2
  omega

/-- Equality modulo a side length exceeding twice the digit bound
recovers exact multiplicities, including when P = q. -/
lemma recover {d L N P q : ℕ} (hd : 0 < d) (hN : 2*L < N)
    (hp : P.Prime) (hq : q.Prime)
    (hpL : P < (d+1)^L) (hqL : q < (d+1)^L)
    (hv : ∀ j : Fin d,
      (((nz (d+1) (P*q)).count (j.val+1) : ℕ) : ZMod N) -
      (((nz (d+1) P + nz (d+1) q).count (j.val+1) : ℕ) : ZMod N) = 0) :
    SameDigits (d+1) (P*q) := by
  have hmul : P*q < (d+1)^(L+L) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hpL hqL
  -- As in @shingokmg's proof of R1.H1, use a permutation to retain multiplicity.
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at hperm
  rw [SameDigits, (hperm.map (nz (d+1))).sum_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]
  refine Multiset.ext.mpr fun j => ?_
  by_cases hj : 0 < j ∧ j ≤ d
  · let i : Fin d := ⟨j-1, by omega⟩
    have he : i.val + 1 = j := Nat.sub_add_cancel hj.1
    have hc := (ZMod.natCast_eq_natCast_iff _ _ N).mp (sub_eq_zero.mp (hv i))
    rw [he] at hc
    apply hc.eq_of_lt_of_lt
    · exact lt_of_le_of_lt (digits_cap hd hmul j) (by omega)
    · rw [Multiset.count_add]
      have := digits_cap hd hpL j
      have := digits_cap hd hqL j
      omega
  · have hz (m : ℕ) : (nz (d+1) m).count j = 0 :=
      Multiset.count_eq_zero_of_notMem (fun h => hj (digit_support hd h))
    simp only [Multiset.count_add, hz, add_zero]

/-- Multiplicities recover the ordinary digit sum. -/
lemma weighted_digits {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (∑ j : Fin d, (nz (d+1) m).count (j.val+1) * (j.val+1)) = ((d+1).digits m).sum := by
  have hall : ∀ a ∈ (d+1).digits m, a ≤ d := by
    intro a h
    have hlt := Nat.digits_lt_base (by omega : 1 < d+1) h
    omega
  unfold nz
  generalize (d+1).digits m = l at *
  induction l with
  | nil => simp
  | cons a l ih =>
    have htail := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    by_cases ha : a = 0
    · simpa [ha] using htail
    have had := hall a List.mem_cons_self
    let i : Fin d := ⟨a-1, by omega⟩
    have hei : i.val+1 = a := by unfold i; simp; omega
    have hcon (j : Fin d) : j.val+1 = a ↔ j = i := by
      rw [← hei]; simp [Fin.ext_iff]
    simp only [List.filter_cons, decide_eq_true_eq, if_pos ha,
      ← Multiset.cons_coe, Multiset.count_cons, List.sum_cons]
    simp only [hcon, add_mul, sum_add_distrib, htail, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true, hei]
    exact Nat.add_comm _ _

lemma digits_residue {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (∑ j : Fin d, (nz (d+1) m).count (j.val+1) * (j.val+1)) ≡ m [MOD d] := by
  rw [weighted_digits hd]
  by_cases hone : d = 1
  · simp [hone, Nat.ModEq, Nat.mod_one]
  · exact (Nat.modEq_digits_sum d (d+1)
      (by rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]) m).symm

/-- The centered defect pairs to zero with every resonance. The factor
N/d in a resonant frequency upgrades the congruence from d to N. -/
lemma resonance {d N K P q : ℕ} (hd : 0 < d) (hN : N = d*K)
    (hp : P ≡ 2 [MOD d]) (hq : q ≡ 2 [MOD d]) (r : ℕ) :
    (∑ j : Fin d, ((↑((nz (d+1) (P*q)).count (j.val+1)) : ZMod N) -
        ↑((nz (d+1) P + nz (d+1) q).count (j.val+1))) *
      (↑(r * (j.val+1) * K) : ZMod N)) = 0 := by
  have hmul := (digits_residue hd (P*q)).trans (hp.mul hq)
  have hadd := ((digits_residue hd P).trans hp).add ((digits_residue hd q).trans hq)
  have h := ((hmul.trans hadd.symm).mul_right' K).mul_right r
  rw [← hN] at h
  have he := (ZMod.natCast_eq_natCast_iff _ _ N).mpr h
  push_cast at he
  simp only [Multiset.count_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [← sub_eq_zero] at he
  convert he using 1
  simp only [add_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- A positive box pays for both errors. The cover C need not be
disjoint and we only require an upper bound for its cardinality. -/
lemma mass {α : Type} [Fintype α] [DecidableEq α] (F : α → ℝ)
    (B C : Finset α) {k m n : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (hB : B.card = k) (hC : C.card ≤ m) (hU : Fintype.card α = n)
    (hmain : ∀ x ∈ B, 1 ≤ F x)
    (hnear : ∀ x ∈ C, -((k : ℝ) / (4*m)) ≤ F x)
    (hfar : ∀ x ∉ C, |F x| ≤ (k : ℝ) / (4*n)) :
    0 < ∑ x, F x := by
  let a := (k : ℝ) / (4*m)
  let b := (k : ℝ) / (4*n)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  let G (x : α) := F x + (if x ∈ C then a else 0) + b
  have hpos (x : α) : 0 ≤ G x := by
    unfold G
    by_cases hx : x ∈ C
    · rw [if_pos hx]
      exact add_nonneg (neg_le_iff_add_nonneg.mp (hnear x hx)) hb
    · rw [if_neg hx, add_zero]
      exact neg_le_iff_add_nonneg.mp (abs_le.mp (hfar x hx)).1
  have hbig : (k : ℝ) ≤ ∑ x, G x := by
    calc
      (k : ℝ) = ∑ _ ∈ B, (1 : ℝ) := by simp [hB]
      _ ≤ ∑ x ∈ B, G x := by
        apply sum_le_sum
        intro x hx
        have ht : 0 ≤ if x ∈ C then a else 0 := by split <;> simp [ha]
        exact (hmain x hx).trans ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right hb))
      _ ≤ ∑ x, G x := sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun x _ _ => hpos x)
  have hbound : (C.card : ℝ) * a ≤ (k : ℝ) / 4 := by
    apply (mul_le_mul_of_nonneg_right (show (C.card : ℝ) ≤ m by exact_mod_cast hC) ha).trans
    have : (m : ℝ) ≠ 0 := by positivity
    unfold a
    exact le_of_eq (by field_simp)
  have hfull : (n : ℝ) * b = (k : ℝ) / 4 := by
    have : (n : ℝ) ≠ 0 := by positivity
    unfold b
    field_simp
  have hi : ∑ x : α, (if x ∈ C then a else 0) = (C.card : ℝ) * a := by
    rw [← sum_filter]
    simp
  simp only [G, sum_add_distrib, hi, sum_const, card_univ, hU, nsmul_eq_mul, hfull] at hbig
  have hk' : 0 < (k : ℝ) := by positivity
  linarith

/-- The two estimates give a semiprime in every even base. -/
lemma semiprime (hc : H1) (hf : H2) (d P : ℕ)
    (hod : Odd d) (hdP : d+1 < P) (hp : P.Prime) (hr : P ≡ 2 [MOD d]) :
    ∃ q : ℕ, q.Prime ∧ SameDigits (d+1) (P*q) := by
  obtain ⟨u, hu⟩ := hc d P hod hdP hp hr
  obtain ⟨v₀, hv₀⟩ := hf d P hod hdP hp hr
  let s := u + v₀ + P + 1
  let t := s^(20*d)
  let L := t^2
  let N := d*(16*L)
  have hd : 0 < d := by have := Nat.odd_iff.mp hod; omega
  have hs : 0 < s := by unfold s; omega
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := by unfold L; positivity
  have htL : t ≤ L := by unfold L; nlinarith
  have hbig : 2*L < N := by
    unfold N
    have := Nat.mul_le_mul_right (16*L) hd
    omega
  have hPt : P ≤ t := by
    have he : 1 ≤ 20*d := by omega
    have le := Nat.pow_le_pow_right hs he
    rw [pow_one] at le
    exact le_trans (by unfold s; omega) le
  have hpL : P < (d+1)^L :=
    lt_of_le_of_lt (hPt.trans htL) (Nat.lt_pow_self (by omega))
  have : NeZero N := ⟨by omega⟩
  let A := (range ((d+1)^L)).filter fun q => q.Prime ∧ q % d = 2 % d
  let w (q : ℕ) : ℝ := 2 * (d : ℝ) * Real.log q / (↑((d+1)^L : ℕ) : ℝ)
  let v (q : ℕ) (j : Fin d) : ZMod N :=
    ↑((nz (d+1) (P*q)).count (j.val+1)) -
    ↑((nz (d+1) P + nz (d+1) q).count (j.val+1))
  let F (x : Fin d → ZMod N) : ℝ :=
    ∑ q ∈ A, w q * (ZMod.stdAddChar (∑ j, v q j * x j)).re
  let C := univ.image fun z : Fin d × (Fin d → Fin (2*s*t)) =>
    fun j : Fin d => (↑(z.1.val * (j.val+1) * (16*L)) : ZMod N) +
      ↑(z.2 j).val - ↑(s*t)
  let B := univ.image fun z : Fin d → Fin t =>
    fun j : Fin d => (↑(z j).val : ZMod N)
  let C₀ := univ.image fun z : Fin d → Fin (2*s*t) =>
    fun j : Fin d => (↑(z j).val : ZMod N) - ↑(s*t)
  have hlarge : (∀ x ∈ B, 1 ≤ F x) ∧
      ∀ x ∈ C₀, -((↑(t^d : ℕ) : ℝ) / (4 * ↑(d*(2*s*t)^d : ℕ))) ≤ F x :=
    hu s (by unfold s; omega) t L N rfl rfl rfl
  have hsmall : ∀ x ∉ C, |F x| ≤ (↑(t^d : ℕ) : ℝ) / (4 * ↑(N^d : ℕ)) :=
    hv₀ s (by unfold s; omega) t L N rfl rfl rfl
  have hnear : ∀ x ∈ C, -((↑(t^d : ℕ) : ℝ) / (4 * ↑(d*(2*s*t)^d : ℕ))) ≤ F x := by
    intro x hx
    obtain ⟨⟨r, z⟩, _, rfl⟩ := mem_image.mp hx
    let y : Fin d → ZMod N := fun j => (↑(z j).val : ZMod N) - ↑(s*t)
    have hy : y ∈ C₀ := mem_image.mpr ⟨z, mem_univ _, rfl⟩
    refine (hlarge.2 y hy).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro q hq
    have hqr : q ≡ 2 [MOD d] := (mem_filter.mp hq).2.2
    have hz : (∑ j : Fin d, v q j * ↑(r.val * (j.val+1) * (16*L))) = 0 :=
      resonance hd (show N = d*(16*L) from rfl) hr hqr r.val
    have expand (a b c : ZMod N) : a*(b+c) = a*b + a*c := mul_add _ _ _
    simp only [y, add_sub_assoc, expand, sum_add_distrib, hz, zero_add]
  have hB : B.card = t^d := by
    unfold B
    rw [card_image_of_injective]
    · simp
    · intro y z h
      funext j
      apply Fin.ext
      have hy : (y j).val < N := lt_of_lt_of_le (y j).isLt (by omega)
      have hz : (z j).val < N := lt_of_lt_of_le (z j).isLt (by omega)
      exact ((ZMod.natCast_eq_natCast_iff _ _ N).mp (congrFun h j)).eq_of_lt_of_lt hy hz
  have hC : C.card ≤ d*(2*s*t)^d := by
    unfold C
    exact le_trans card_image_le (by simp)
  have hU : Fintype.card (Fin d → ZMod N) = N^d := by
    simp [ZMod.card]
  have hmass := mass F B C (by positivity) (by positivity) (by positivity)
    hB hC hU hlarge.1 hnear hsmall
  obtain ⟨q, hq, he⟩ := detect A w v hmass
  obtain ⟨hql, hqprime, _⟩ := mem_filter.mp hq
  exact ⟨q, hqprime, recover hd hbig hp hqprime hpL (mem_range.mp hql) he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281189.main := by
  intro hc hf n hn
  let d := 2*n-1
  have hod : Odd d := Nat.odd_iff.mpr (by unfold d; omega)
  have hd : d ≠ 0 := by unfold d; omega
  obtain ⟨P, hP, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq (d+1) hd
    (Nat.coprime_two_left.mpr hod)
  obtain ⟨q, hq, h⟩ := semiprime hc hf d P hod hP hp hr
  rw [show 2*n = d+1 by unfold d; omega]
  exact ⟨P*q, one_lt_mul'' hp.one_lt hq.one_lt, Nat.not_prime_mul hp.ne_one hq.ne_one, h⟩

end OMA.R_oeis_a281189_R2
