import OMAReductions.R_oeis_a290281_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @William7743
/-
# A totient bound for up to 1007 prime factors

The small-prime branching is related to the cyclic-set bounds in
R. Pinch, A note on Lehmer's Totient Problem, and N. V. Sulaiman,
Lehmer's totient problem, section on cyclic sets (https://doi.org/10.5281/zenodo.24982370).
Here we use only the Korselt divisibilities, including when 3 divides n.

At a leaf use M/(M-1) as a baseline for every prime. Charge the excess
p(M-1)/((p-1)M) only below M, allowing every candidate compatible with
the small primes fixed in the branch. This gives one exact product test
per leaf, with no logarithms and no upper limit on the prime factors.

The wheel is the product of the primes through 131. Its divisibility
into 131! suffices for coverage. False positives in the candidate list
only increase the product bound.
-/

namespace KorseltThousand

open Finset

def wheel : ℕ := 525896479052627740771371797072411912900610967452630

def selected (a b M : ℕ) : List ℕ :=
  (List.range' 3 (M/2) 2).filter fun p =>
    (p < M) && (p.gcd wheel == 1 || (decide (p ≤ 131) && decide p.Prime)) &&
      (a.gcd (p-1) == 1) && !(b%p == 0)

def test (N a b M : ℕ) : Bool :=
  let l := selected a b M
  decide (M^N * (l.map (fun p => p*(M-1))).prod <
    3*(M-1)^N * (l.map (fun p => (p-1)*M)).prod)

lemma selected_spec {a b M p : ℕ} (hp : p.Prime) (ho : p%2 = 1)
    (hlt : p < M) (ha : a.Coprime (p-1)) (hb : ¬ p ∣ b) : p ∈ selected a b M := by
  have h2 := hp.two_le
  have hs : p.gcd wheel = 1 ∨ p ≤ 131 ∧ p.Prime := by
    by_cases h : p ≤ 131
    · exact Or.inr ⟨h,hp⟩
    · have hw : wheel ∣ Nat.factorial 131 := by decide +kernel
      exact Or.inl ((hp.coprime_factorial_of_lt (lt_of_not_ge h)).of_dvd_right hw)
  have hne : b%p ≠ 0 := fun h => hb (Nat.dvd_of_mod_eq_zero h)
  refine List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨(p-3)/2, by omega, by omega⟩,?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨hlt, hs⟩, ha⟩, by simp [hne]⟩

lemma selected_range {a b M p : ℕ} (h : p ∈ selected a b M) : 2 ≤ p ∧ p < M := by
  obtain ⟨h,ht⟩ := List.mem_filter.mp h
  obtain ⟨i,_,hi⟩ := List.mem_range'.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨by omega,ht.1.1.1⟩

def ratio (p : ℕ) : ℚ := (p : ℚ) / ((p-1:ℕ) : ℚ)

def charge (M p : ℕ) : ℚ :=
  ((p*(M-1) : ℕ) : ℚ) / (((p-1)*M : ℕ) : ℚ)

lemma charge_nonneg (M p : ℕ) : 0 ≤ charge M p := by unfold charge; positivity

lemma charge_le {M p : ℕ} (hM : 2 ≤ M) (hp : M ≤ p) : charge M p ≤ 1 := by
  have h : p*(M-1) ≤ (p-1)*M := by
    rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]
    omega
  have hpos : 0 < (p-1)*M := Nat.mul_pos (by omega) (by omega)
  exact (div_le_one (by exact_mod_cast hpos : (0:ℚ) < ↑((p-1)*M))).mpr (by exact_mod_cast h)

lemma le_charge {M p : ℕ} (hp : 2 ≤ p) (hM : p ≤ M) : 1 ≤ charge M p := by
  have h : (p-1)*M ≤ p*(M-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, mul_one, one_mul]
    omega
  have hpos : 0 < (p-1)*M := Nat.mul_pos (by omega) (by omega)
  exact (one_le_div₀ (by exact_mod_cast hpos : (0:ℚ) < ↑((p-1)*M))).mpr (by exact_mod_cast h)

lemma ratio_split (p M : ℕ) (hp : 2 ≤ p) (hM : 2 ≤ M) :
    ratio p = ratio M * charge M p := by
  unfold ratio charge
  simp only [Nat.cast_mul]
  have hm : (0:ℚ) < M := by exact_mod_cast (by omega : 0 < M)
  have hm' : (0:ℚ) < ↑(M-1 : ℕ) := by exact_mod_cast (by omega : 0 < M-1)
  have hp' : (0:ℚ) < ↑(p-1 : ℕ) := by exact_mod_cast (by omega : 0 < p-1)
  field_simp

lemma numerical {N a b M : ℕ} (hM : 2 ≤ M) (h : test N a b M = true) :
    ratio M ^ N * ∏ p ∈ (selected a b M).toFinset, charge M p < 3 := by
  let l := selected a b M
  have nd : l.Nodup := (List.nodup_range' 2 (by decide)).filter _
  let u (p : ℕ) := p*(M-1)
  let v (p : ℕ) := (p-1)*M
  have dv : 0 < ∏ p ∈ l.toFinset, (v p : ℚ) := by
    apply Finset.prod_pos
    intro p hp
    have hp' : p ∈ selected a b M := List.mem_toFinset.mp hp
    have hle := (selected_range hp').1
    exact_mod_cast (Nat.mul_pos (by omega : 0 < p-1) (by omega : 0 < M))
  have hm : 0 < ((M-1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < M-1)
  change ((M : ℚ) / ↑(M-1 : ℕ)) ^ N *
    (∏ p ∈ l.toFinset, (u p : ℚ) / (v p : ℚ)) < 3
  rw [div_pow, Finset.prod_div_distrib, div_mul_div_comm,
    div_lt_iff₀ (mul_pos (pow_pos hm N) dv), ← Nat.cast_prod, ← Nat.cast_prod,
    List.prod_toFinset u nd, List.prod_toFinset v nd, ← mul_assoc]
  have hnat : M^N * (l.map u).prod < 3 * (M-1)^N * (l.map v).prod :=
    of_decide_eq_true (show decide (M^N * (l.map u).prod < 3 * (M-1)^N * (l.map v).prod) = true from h)
  exact_mod_cast hnat

lemma estimate {N a b M : ℕ} (hM : 2 ≤ M) (ht : test N a b M = true)
    (S : Finset ℕ) (hc : S.card ≤ N)
    (pr : ∀ p ∈ S, p.Prime ∧ p%2 = 1)
    (free : ∀ p ∈ S, a.Coprime (p-1)) (out : ∀ p ∈ S, ¬ p ∣ b) :
    ∏ p ∈ S, ratio p < 3 := by
  have cover : (S.filter (· < M)) ⊆ (selected a b M).toFinset := by
    intro p hp
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hp
    exact List.mem_toFinset.mpr (selected_spec (pr p hs).1 (pr p hs).2 hl (free p hs) (out p hs))
  have compare : (∏ p ∈ S, charge M p) ≤ ∏ p ∈ (selected a b M).toFinset, charge M p := by
    calc
      _ ≤ ∏ p ∈ S with p < M, charge M p := by
        rw [Finset.prod_filter]
        apply Finset.prod_le_prod (fun p _ => charge_nonneg M p)
        intro p _
        split
        · exact le_rfl
        · exact charge_le hM (by omega)
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le cover (fun p _ => charge_nonneg M p)
        intro p hp _
        obtain ⟨hl,hu⟩ := selected_range (List.mem_toFinset.mp hp)
        exact le_charge hl hu.le
  have ge : 1 ≤ ratio M := by
    apply (one_le_div₀ (by exact_mod_cast (by omega : 0 < M-1) : (0:ℚ) < ↑(M-1:ℕ))).mpr
    exact_mod_cast (by omega : M-1 ≤ M)
  calc
    _ = (∏ _p ∈ S, ratio M) * ∏ p ∈ S, charge M p := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp => ratio_split p M (pr p hp).1.two_le hM
    _ ≤ ratio M ^ N * ∏ p ∈ (selected a b M).toFinset, charge M p := by
      rw [Finset.prod_const]
      exact mul_le_mul (pow_le_pow_right₀ ge hc) compare
        (Finset.prod_nonneg fun p _ => charge_nonneg M p) (pow_nonneg (by linarith) _)
    _ < 3 := numerical hM ht

/-- The set may include only odd primes. No prime in the set
divides another one's predecessor. Product a records included small
primes and product b records excluded ones. -/
def Safe (N a b : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ N →
    (∀ p ∈ S, p.Prime ∧ p%2 = 1) →
    (∀ p ∈ S, ∀ q ∈ S, p.Coprime (q-1)) →
    (∀ p ∈ S, a.Coprime (p-1)) → (∀ p ∈ S, ¬ p ∣ b) →
    ∏ p ∈ S, ratio p < 3

lemma leaf {N a b M : ℕ} (ht : test N a b M = true) (hM : 2 ≤ M) : Safe N a b := by
  intro S hc pr _ free out
  exact estimate hM ht S hc pr free out

lemma split_at {N a b : ℕ} (p : ℕ) (hp : p.Prime)
    (yes : Safe N (a*p) b) (no : Safe N a (b*p)) : Safe N a b := by
  intro S hc pr co free out
  by_cases h : p ∈ S
  · exact yes S hc pr co (fun q hq => (free q hq).mul_left (co p h q hq)) out
  · apply no S hc pr co free
    intro q hq hd
    rcases (pr q hq).1.dvd_mul.mp hd with old | new
    · exact out q hq old
    · rcases (Nat.dvd_prime hp).mp new with one | eq
      · exact (pr q hq).1.ne_one one
      · exact h (eq ▸ hq)

/-- Apply a product certificate to a squarefree integer under the Korselt divisibilities. -/
lemma from_safe {N : ℕ} (cert : Safe N 1 1) (n : ℕ)
    (sf : Squarefree n) (lo : 2 ≤ n.primeFactors.card) (hi : n.primeFactors.card ≤ N)
    (kor : ∀ q ∈ n.primeFactors, q-1 ∣ n-1) : n < 3*n.totient := by
  have cop : n.Coprime (n-1) := by
    apply Nat.coprime_of_dvd
    intro p hp hd he
    have h := Nat.dvd_sub hd he
    have pos := Nat.pos_of_ne_zero sf.ne_zero
    rw [show n-(n-1) = 1 by omega] at h
    exact hp.ne_one (Nat.dvd_one.mp h)
  have pair (p : ℕ) (hp : p ∈ n.primeFactors) (q : ℕ) (hq : q ∈ n.primeFactors) :
      p.Coprime (q-1) := (cop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)).of_dvd_right (kor q hq)
  have pr (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ p%2 = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    refine ⟨pp,pp.eq_two_or_odd.resolve_left ?_⟩
    rintro rfl
    obtain ⟨q,hq,hne⟩ := Finset.exists_mem_ne (show 1 < n.primeFactors.card from lo) 2
    have odd := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd.resolve_left hne
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (pair 2 hp q hq)) (by omega)
  have ht := cert n.primeFactors hi pr pair (fun _ _ => Nat.coprime_one_left _)
    (fun p hp hd => (pr p hp).1.ne_one (Nat.dvd_one.mp hd))
  have tot : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sf,
      Nat.div_self (Nat.pos_of_ne_zero sf.ne_zero), one_mul]
  unfold ratio at ht
  rw [Finset.prod_div_distrib, ← Nat.cast_prod (fun p => p), ← Nat.cast_prod (fun p => p-1),
    Nat.prod_primeFactors_of_squarefree sf, ← tot] at ht
  have hpos : (0 : ℚ) < n.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero sf.ne_zero))
  exact_mod_cast (div_lt_iff₀ hpos).mp ht

/- Each row is an integer inequality, evaluated by the kernel. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
lemma row1 : test 1007 5865 1 17000 = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
lemma row2 : test 1007 255 23 11000 = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
lemma row3 : test 1007 15 17 11000 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
lemma row4 : test 1007 33 5 7000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
lemma row5 : test 1007 3 55 6000 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
lemma row6 : test 1007 3380195 3 9000 = true := by decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
lemma row7 : test 1007 146965 69 8000 = true := by decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
lemma row8 : test 1007 7735 57 8000 = true := by decide +kernel

set_option maxRecDepth 13000 in
set_option maxHeartbeats 3500000 in
lemma row9 : test 1007 8645 51 10000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
lemma row10 : test 1007 455 969 6000 = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
lemma row11 : test 1007 11305 39 11000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
lemma row12 : test 1007 595 741 6000 = true := by decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
lemma row13 : test 1007 35 663 8000 = true := by decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
lemma row14 : test 1007 20995 21 8000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row15 : test 1007 1105 399 5000 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
lemma row16 : test 1007 65 357 7000 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
lemma row17 : test 1007 85 273 7000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row18 : test 1007 5 4641 5000 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
lemma row19 : test 1007 17017 15 7000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row20 : test 1007 1001 255 5000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
lemma row21 : test 1007 1309 195 6000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row22 : test 1007 77 3315 5000 = true := by decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
lemma row23 : test 1007 1547 165 8000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row24 : test 1007 91 2805 5000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
lemma row25 : test 1007 119 2145 6000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row26 : test 1007 7 36465 5000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
lemma row27 : test 1007 2431 105 6000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row28 : test 1007 143 1785 5000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row29 : test 1007 187 1365 5000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row30 : test 1007 11 23205 5000 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
lemma row31 : test 1007 221 1155 7000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row32 : test 1007 13 19635 5000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row33 : test 1007 17 15015 5000 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma row34 : test 1007 1 255255 5000 = true := by decide +kernel

set_option maxHeartbeats 1400000 in
theorem capacity : Safe 1007 1 1 :=
  split_at 3 (by decide)
    (split_at 5 (by decide)
      (split_at 17 (by decide)
        (split_at 23 (by decide)
          (leaf row1 (by decide))
          (leaf row2 (by decide)))
        (leaf row3 (by decide)))
      (split_at 11 (by decide)
        (leaf row4 (by decide))
        (leaf row5 (by decide))))
    (split_at 5 (by decide)
      (split_at 7 (by decide)
        (split_at 13 (by decide)
          (split_at 17 (by decide)
            (split_at 19 (by decide)
              (split_at 23 (by decide)
                (leaf row6 (by decide))
                (leaf row7 (by decide)))
              (leaf row8 (by decide)))
            (split_at 19 (by decide)
              (leaf row9 (by decide))
              (leaf row10 (by decide))))
          (split_at 17 (by decide)
            (split_at 19 (by decide)
              (leaf row11 (by decide))
              (leaf row12 (by decide)))
            (leaf row13 (by decide))))
        (split_at 13 (by decide)
          (split_at 17 (by decide)
            (split_at 19 (by decide)
              (leaf row14 (by decide))
              (leaf row15 (by decide)))
            (leaf row16 (by decide)))
          (split_at 17 (by decide)
            (leaf row17 (by decide))
            (leaf row18 (by decide)))))
      (split_at 7 (by decide)
        (split_at 11 (by decide)
          (split_at 13 (by decide)
            (split_at 17 (by decide)
              (leaf row19 (by decide))
              (leaf row20 (by decide)))
            (split_at 17 (by decide)
              (leaf row21 (by decide))
              (leaf row22 (by decide))))
          (split_at 13 (by decide)
            (split_at 17 (by decide)
              (leaf row23 (by decide))
              (leaf row24 (by decide)))
            (split_at 17 (by decide)
              (leaf row25 (by decide))
              (leaf row26 (by decide)))))
        (split_at 11 (by decide)
          (split_at 13 (by decide)
            (split_at 17 (by decide)
              (leaf row27 (by decide))
              (leaf row28 (by decide)))
            (split_at 17 (by decide)
              (leaf row29 (by decide))
              (leaf row30 (by decide))))
          (split_at 13 (by decide)
            (split_at 17 (by decide)
              (leaf row31 (by decide))
              (leaf row32 (by decide)))
            (split_at 17 (by decide)
              (leaf row33 (by decide))
              (leaf row34 (by decide)))))))

end KorseltThousand

theorem OMA.solution : OMA.R_oeis_a290281_R1_H1_R1_H2_R1.H1 := by
  intro n sf lo hi kor
  exact KorseltThousand.from_safe KorseltThousand.capacity n sf lo (by omega) kor
