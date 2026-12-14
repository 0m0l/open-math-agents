import OMAReductions.R_oeis_a074777_R1

/-! An unlisted solution must have two unequal odd predecessor parts with
a common odd prime. Grouping the distinct dyadic weights gives a strict
geometric bound for each nontrivial odd part. Pairwise coprime parts
then combine multiplicatively under the normalized divisor sum.

Credit: @pRizz. The existing power-of-two classification is due to @AlfredMelson.
-/

namespace OddTotient
open ArithmeticFunction Finset


theorem geometric_succ (x : ℚ) (r : ℕ) :
    (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) x (r+1) = 1 + x * (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) x r := by
  dsimp only
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, pow_succ']
  ring

theorem geometric_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (r : ℕ) :
    (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) x r ≤ (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) y r :=
  sum_le_sum fun i _ => pow_le_pow_left₀ hx hxy i

theorem geometric_strict {x y : ℚ} (hx : 0 ≤ x) (hxy : x < y) {r : ℕ} (hr : 0 < r) :
    (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) x r < (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) y r := by
  dsimp only
  apply sum_lt_sum
  · exact fun i _ => pow_le_pow_left₀ hx hxy.le i
  · exact ⟨1,mem_range.mpr (by omega),by simpa only [pow_one] using hxy⟩

private theorem geometric_le_next (x : ℚ) (hx : 0 ≤ x) (r : ℕ) :
    (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) x r ≤ (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) x (r+1) := by
  dsimp only
  rw [sum_range_succ (fun i => x^i) (r+1)]
  exact le_add_of_nonneg_right (pow_nonneg hx (r+1))

set_option maxHeartbeats 800000 in
theorem product_le_geometric {α : Type} (s : Finset α) (w : α → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∏ i ∈ s, (1+w i) ≤ (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) (∑ i ∈ s, w i) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let b := ∑ j ∈ s, w j
    have hsub : ∀ j ∈ s, 0 ≤ w j := fun j hj => hw j (mem_insert_of_mem hj)
    have ha : 0 ≤ w i := hw i (mem_insert_self _ _)
    have hb : 0 ≤ b := sum_nonneg hsub
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi]
    calc
      _ ≤ (1+w i)*(fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) b s.card := mul_le_mul_of_nonneg_left (ih hsub) (by positivity)
      _ ≤ (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) b (s.card+1) + w i * (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) b s.card :=
        by rw [add_mul,one_mul]; exact add_le_add (geometric_le_next b hb _) le_rfl
      _ = 1 + (w i+b)*(fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) b s.card := by rw [geometric_succ]; ring
      _ ≤ 1 + (w i+b)*(fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) (w i+b) s.card :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (geometric_mono hb (by linarith) _) (by positivity))
      _ = _ := (geometric_succ _ _).symm

private theorem half_range (r : ℕ) :
    ∑ i ∈ range r, (1/2 : ℚ)^(i+1) = 1 - (1/2 : ℚ)^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem dyadic_weight_lt_one {α : Type} (s : Finset α) (e : α → ℕ)
    (he : ∀ p ∈ s, 0 < e p) (hinj : Set.InjOn e s) :
    ∑ p ∈ s, (1/2 : ℚ)^(e p) < 1 := by
  classical
  obtain ⟨r,hr⟩ := exists_nat_subset_range (s.image fun p => e p-1)
  have hmono : Set.InjOn (fun p => e p-1) s := by
    intro p hp q hq heq
    change e p-1=e q-1 at heq
    have hp' := he p hp
    have hq' := he q hq
    exact hinj hp hq (by omega)
  have hs :
      ∑ p ∈ s, (1/2 : ℚ)^(e p) =
        ∑ i ∈ s.image (fun p => e p-1), (1/2 : ℚ)^(i+1) := by
    rw [sum_image hmono]
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.sub_add_cancel (he p hp)]
  rw [hs]
  calc
    _ ≤ ∑ i ∈ range r, (1/2 : ℚ)^(i+1) :=
      sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => by positivity)
    _ = _ := half_range r
    _ < 1 := sub_lt_self _ (by positivity)

theorem identical_odd_part_ratio {α : Type} (s : Finset α) (e : α → ℕ) {d : ℕ}
    (hd : 0 < d) (hs : s.Nonempty) (he : ∀ p ∈ s, 0 < e p) (hinj : Set.InjOn e s) :
    ∏ p ∈ s, (1 + (1/2 : ℚ)^(e p) * (d:ℚ)⁻¹) <
      (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) (d:ℚ)⁻¹ s.card := by
  let w (p : α) := (1/2 : ℚ)^(e p) * (d:ℚ)⁻¹
  have hw : ∀ p ∈ s, 0 ≤ w p := fun _ _ => by dsimp [w]; positivity
  change (∏ p ∈ s, (1+w p)) < _
  exact (product_le_geometric s w hw).trans_lt
    (geometric_strict (sum_nonneg hw) (by
      dsimp [w]
      rw [← sum_mul]
      exact mul_lt_of_lt_one_left (by positivity) (dyadic_weight_lt_one s e he hinj))
      (card_pos.mpr hs))

end OddTotient

namespace OddTotient
open ArithmeticFunction Finset



theorem ratio_eq_sum (n : ℕ) : (fun (n : ℕ) => (sigma 1 n : ℚ) / n) n = ∑ d ∈ n.divisors, (d : ℚ)⁻¹ := by
  dsimp only
  rw [sigma_one_apply,Nat.cast_sum,Finset.sum_div,← Nat.sum_div_divisors n (fun a => (a:ℚ)/n)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdvd,hn⟩ := Nat.mem_divisors.mp hd
  have hpos : d ≠ 0 := by
    intro he
    subst d
    exact hn (zero_dvd_iff.mp hdvd)
  have hcast : ((n/d : ℕ) : ℚ) * d = n := by exact_mod_cast Nat.div_mul_cancel hdvd
  field_simp
  exact hcast

theorem ratio_mono {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : (fun (n : ℕ) => (sigma 1 n : ℚ) / n) a ≤ (fun (n : ℕ) => (sigma 1 n : ℚ) / n) b := by
  rw [ratio_eq_sum,ratio_eq_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans h,hb⟩
  · intro _ _ _
    positivity

theorem ratio_strict {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) (hne : a ≠ b) : (fun (n : ℕ) => (sigma 1 n : ℚ) / n) a < (fun (n : ℕ) => (sigma 1 n : ℚ) / n) b := by
  rw [ratio_eq_sum,ratio_eq_sum]
  have hsub : a.divisors ⊆ b.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans h,hb⟩
  have hbmem : b ∈ b.divisors := Nat.mem_divisors_self _ hb
  have hnew : b ∉ a.divisors := fun hd => hne (Nat.dvd_antisymm h (Nat.dvd_of_mem_divisors hd))
  have hx : insert b a.divisors ⊆ b.divisors := insert_subset hbmem hsub
  calc
    _ < ∑ d ∈ insert b a.divisors, (d:ℚ)⁻¹ := by
      rw [sum_insert hnew]
      exact lt_add_of_pos_left _ (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hx fun _ _ _ => by positivity

theorem ratio_mul {a b : ℕ} (h : a.Coprime b) : (fun (n : ℕ) => (sigma 1 n : ℚ) / n) (a*b) = (fun (n : ℕ) => (sigma 1 n : ℚ) / n) a * (fun (n : ℕ) => (sigma 1 n : ℚ) / n) b := by
  dsimp only
  rw [isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  exact div_mul_div_comm _ _ _ _ |>.symm

theorem geometric_le_ratio_pow {d : ℕ} (hd : 1 < d) (r : ℕ) :
    (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) (d:ℚ)⁻¹ r ≤ (fun (n : ℕ) => (sigma 1 n : ℚ) / n) (d^r) := by
  rw [ratio_eq_sum]
  have hinj : Function.Injective (fun i : ℕ => d^i) := pow_right_injective₀ (by omega) (by omega)
  have heq : (fun (x : ℚ) (r : ℕ) => ∑ i ∈ range (r+1), x^i) (d:ℚ)⁻¹ r =
      ∑ m ∈ (range (r+1)).image (fun i => d^i), (m:ℚ)⁻¹ := by
    dsimp only
    rw [sum_image hinj.injOn]
    exact sum_congr rfl fun i _ => by simp
  rw [heq]
  apply sum_le_sum_of_subset_of_nonneg
  · rintro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow d (by have := mem_range.mp hi; omega),by positivity⟩
  · intro _ _ _
    positivity

theorem sigma_two_pow (k : ℕ) : sigma 1 (2^k) = 2^(k+1)-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,pow_succ (2:ℕ) (k+1)]
    have h : 0 < (2:ℕ)^(k+1) := by positivity
    omega

theorem predRatio_two_mul {p d e : ℕ} (hd : 0 < d) (h : p-1 = 2^e*d) :
    (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p = 1 + (1/2 : ℚ)^e * (d:ℚ)⁻¹ := by
  have hp' : 0 < 2^e*d := by positivity
  have hp : p=2^e*d+1 := by omega
  dsimp only
  rw [h]
  conv => lhs; arg 1; rw [hp]
  push_cast
  rw [div_pow,one_pow]
  field_simp

theorem prod_predRatio (s : Finset ℕ) :
    ∏ p ∈ s, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p =
      ((∏ p ∈ s, p : ℕ):ℚ) / ((∏ p ∈ s, (p-1) : ℕ):ℚ) := by
  push_cast
  exact (Finset.prod_div_distrib (s := s) (f := fun p : ℕ => (p:ℚ))
    (g := fun p : ℕ => ((p-1 : ℕ):ℚ)))

theorem equation_to_ratio {n : ℕ} (hn : 0 < n) (he : 2 * sigma 1 n.totient = n) :
    (fun (n : ℕ) => (sigma 1 n : ℚ) / n) n.totient = ∏ p ∈ n.primeFactors.erase 2, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p := by
  let P := n.primeFactors.erase 2
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,⟨_,he.symm⟩,hn.ne'⟩
  have hfactors : insert 2 P=n.primeFactors := insert_erase htwo
  have h2P : 2 ∉ P := notMem_erase 2 _
  have heuler := Nat.totient_mul_prod_primeFactors n
  rw [← hfactors,prod_insert h2P,prod_insert h2P] at heuler
  have heq' : sigma 1 n.totient * (∏ p ∈ P,(p-1)) = n.totient * (∏ p ∈ P,p) := by
    apply Nat.eq_of_mul_eq_mul_left (n := 2) (by decide)
    calc
      _ = 2 * sigma 1 n.totient * ((2-1) * ∏ p ∈ P,(p-1)) := by ring
      _ = n * ((2-1) * ∏ p ∈ P,(p-1)) := by rw [he]
      _ = n.totient * (2 * ∏ p ∈ P,p) := heuler.symm
      _ = _ := by ring
  dsimp only
  rw [prod_predRatio]
  have hpos : 0 < ∏ p ∈ P, (p-1) := Finset.prod_pos fun p h => by
    have hp := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase h)).two_le
    omega
  have htot := Nat.totient_pos.mpr hn
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (heq'.trans (mul_comm _ _))

theorem pred_product_divides {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, (p-1)) ∣ n.totient := by
  have hh := Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p-1) hs
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact hh.trans (dvd_mul_left _ _)

end OddTotient

namespace OddTotient
open ArithmeticFunction Finset

private theorem fermat_indices {p : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hpow : ∃ e : ℕ, p-1=2^e) :
    ∃ i, p = Nat.fermatNumber i := by
  obtain ⟨e,he⟩ := hpow
  have he' : e ≠ 0 := by
    intro h
    rw [h,pow_zero] at he
    omega
  have hp' : p=2^e+1 := by omega
  obtain ⟨i,hi⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < (2:ℕ)) he' (hp' ▸ hp)
  exact ⟨i,by rw [hp',hi,Nat.fermatNumber]⟩

private theorem full_fermat_ratio (r : ℕ) :
    ∏ i ∈ range r, (1 + (1/2 : ℚ)^(2^i)) = 2 * (1-(1/2 : ℚ)^(2^r)) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [prod_range_succ,ih,pow_succ (2:ℕ),pow_mul]
    ring

private theorem fermat_ratio_lt_two (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ ∃ e : ℕ, p-1=2^e) :
    ∏ p ∈ s, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p < 2 := by
  classical
  have hchoice (p : ℕ) : ∃ i, p ∈ s → p = Nat.fermatNumber i := by
    by_cases h : p ∈ s
    · obtain ⟨hp,h2,hpow⟩ := hs p h
      obtain ⟨i,hi⟩ := fermat_indices hp h2 hpow
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  choose idx hidx using hchoice
  have hinj : Set.InjOn idx s := by
    intro p hp q hq heq
    rw [hidx p hp,hidx q hq,heq]
  obtain ⟨r,hr⟩ := exists_nat_subset_range (s.image idx)
  have hrw : ∏ p ∈ s, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p = ∏ i ∈ s.image idx, (1+(1/2 : ℚ)^(2^i)) := by
    rw [prod_image hinj]
    refine prod_congr rfl fun p hp => ?_
    have he : p-1 = 2^(2^(idx p)) := by
      conv => lhs; rw [hidx p hp,Nat.fermatNumber,Nat.add_sub_cancel]
    simpa using (predRatio_two_mul (d := 1) (by decide) (by simpa using he))
  rw [hrw]
  calc
    _ ≤ ∏ i ∈ range r, (1+(1/2 : ℚ)^(2^i)) :=
      prod_le_prod_of_subset_of_one_le hr (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    _ = _ := full_fermat_ratio r
    _ < 2 := by
      have hp : 0 < (1/2 : ℚ)^(2^r) := by positivity
      linarith

theorem fermat_part_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ ∃ e : ℕ, p-1=2^e) :
    ∃ k, (∏ p ∈ s, (p-1)) = 2^k ∧ (∏ p ∈ s, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p) ≤ (fun (n : ℕ) => (sigma 1 n : ℚ) / n) (2^k) := by
  have hpow : (∏ p ∈ s, (p-1)) ∈ Submonoid.powers (2 : ℕ) := by
    apply Submonoid.prod_mem
    intro p hp
    obtain ⟨j,hj⟩ := (hs p hp).2.2
    exact ⟨j,hj.symm⟩
  obtain ⟨k,hk⟩ := hpow
  refine ⟨k,hk.symm,?_⟩
  have hlt := fermat_ratio_lt_two s hs
  rw [prod_predRatio,← hk] at hlt ⊢
  have hpos : 0 < ((2^k:ℕ):ℚ) := by positivity
  have hltNat : (∏ p ∈ s, p) < 2 * (2:ℕ)^k := by
    exact_mod_cast (div_lt_iff₀ hpos).mp hlt
  have hnum : (∏ p ∈ s, p) ≤ sigma 1 (2^k) := by
    rw [sigma_two_pow,pow_succ]
    omega
  dsimp only
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

end OddTotient

namespace OddTotient

open ArithmeticFunction

-- The power-of-two case is due to @AlfredMelson in the merged first reduction.
theorem mersenne_exp_dvd (m : ℕ) (hm : 0 < m) : m ∣ Nat.totient (2^m-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hj : 0 < 2^j := by positivity
  have hodd : Odd (2^(j+1)-1 : ℕ) := by
    use 2^j-1
    rw [pow_succ]
    omega
  let t := Nat.totient (2^(j+1)-1)
  have hd : 2^(j+1)-1 ∣ 2^t-1 :=
    (Nat.modEq_iff_dvd' (show 1 ≤ (2:ℕ)^t from Nat.succ_le_of_lt (by positivity))).mp (Nat.ModEq.pow_totient hodd.coprime_two_left).symm
  have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 (j+1) t
  rw [Nat.gcd_eq_left hd] at hg
  have he : (2:ℕ)^(j+1) = 2^((j+1).gcd t) := by
    have ha : 0 < (2:ℕ)^(j+1) := by positivity
    have hb : 0 < (2:ℕ)^((j+1).gcd t) := by positivity
    omega
  have eq := pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1) he
  exact Nat.gcd_eq_left_iff_dvd.mp eq.symm

theorem pure_classification (n k : ℕ) (h : Nat.totient n = 2^k)
    (eq : 2 * sigma 1 (Nat.totient n) = n) :
    n = 2 ∨ n = 6 ∨ n = 30 ∨ n = 510 ∨ n = 131070 ∨ n = 8589934590 := by
  have hs : sigma 1 (2^k) = 2^(k+1)-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    clear h eq
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ (2:ℕ) (k+1)]
      have : 0 < (2:ℕ)^(k+1) := by positivity
      omega
  rw [h,hs] at eq
  have divisor : 2^(k+1)-1 ∣ n := eq ▸ dvd_mul_left _ _
  have transfer := Nat.totient_dvd_of_dvd divisor
  rw [h] at transfer
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((mersenne_exp_dvd (k+1) (by omega)).trans transfer)
  have small : a < 6 := by
    by_contra! large
    have h64 : 64 ∣ k+1 := by
      rw [ha]; exact pow_dvd_pow 2 large
    have hp : 641 ∣ n := (show 641 ∣ (2:ℕ)^64-1 by decide).trans
      ((Nat.pow_sub_one_dvd_pow_sub_one 2 h64).trans divisor)
    have ht := Nat.totient_dvd_of_dvd hp
    rw [Nat.totient_prime (by norm_num : Nat.Prime 641),h] at ht
    have bad : 5 ∣ 2^k := (show 5 ∣ 641-1 by decide).trans ht
    exact (show ¬ 5 ∣ (2:ℕ) by decide) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow bad)
  rw [ha] at eq
  interval_cases a <;> norm_num at eq <;> omega

end OddTotient

namespace OddTotient
open ArithmeticFunction Finset Nat


private theorem predecessor (p : ℕ) : p-1 = 2^(fun (p : ℕ) => (p-1).factorization 2) p * (fun (p : ℕ) => ordCompl[2] (p-1)) p :=
  (Nat.ordProj_mul_ordCompl_eq_self (p-1) 2).symm

private theorem oddPart_pos {p : ℕ} (hp : 2 < p) : 0 < (fun (p : ℕ) => ordCompl[2] (p-1)) p :=
  Nat.ordCompl_pos 2 (by omega)

private theorem oddPart_coprime {p : ℕ} (hp : 2 < p) : (2:ℕ).Coprime ((fun (p : ℕ) => ordCompl[2] (p-1)) p) :=
  Nat.coprime_ordCompl Nat.prime_two (by omega)

private theorem ratio_pos {n : ℕ} (hn : 0 < n) : 0 < (fun (n : ℕ) => (sigma 1 n : ℚ) / n) n := by
  have hr : (fun (n : ℕ) => (sigma 1 n : ℚ) / n) 1 = 1 := by simp
  have h := ratio_mono hn.ne' (one_dvd n)
  rw [hr] at h
  linarith

private theorem predRatio_pos {p : ℕ} (hp : 2 < p) : 0 < (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p := by
  dsimp only
  have h : 0 < p-1 := by omega
  positivity

private theorem nontrivial_fiber {s : Finset ℕ} {d : ℕ} (hd : 1 < d)
    (hs : s.Nonempty) (hp : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ (fun (p : ℕ) => ordCompl[2] (p-1)) p = d) :
    ∏ p ∈ s, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p < (fun (n : ℕ) => (sigma 1 n : ℚ) / n) (d^s.card) := by
  have hshape (p : ℕ) (h : p ∈ s) : p-1=2^(fun (p : ℕ) => (p-1).factorization 2) p*d :=
    (predecessor p).trans (by rw [(hp p h).2.2])
  have hdegree (p : ℕ) (h : p ∈ s) : 0 < (fun (p : ℕ) => (p-1).factorization 2) p := by
    obtain ⟨hp' : Nat.Prime p,h2,_⟩ := hp p h
    have ho : Odd p := hp'.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := ho
    have hdvd : 2 ∣ p-1 := ⟨j,by omega⟩
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) hdvd
  have hinj : Set.InjOn (fun (p : ℕ) => (p-1).factorization 2) s := by
    intro p hp' q hq heq
    have h₁ := hshape p hp'
    have h₂ := hshape q hq
    rw [heq,← h₂] at h₁
    have h_p := (hp p hp').2.1
    have h_q := (hp q hq).2.1
    omega
  have hr : ∏ p ∈ s, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p =
      ∏ p ∈ s, (1+(1/2:ℚ)^((fun (p : ℕ) => (p-1).factorization 2) p)*(d:ℚ)⁻¹) :=
    prod_congr rfl fun p h => predRatio_two_mul (by omega) (hshape p h)
  rw [hr]
  exact (identical_odd_part_ratio s (fun (p : ℕ) => (p-1).factorization 2) (by omega) hs hdegree hinj).trans_le
    (geometric_le_ratio_pow hd s.card)

private theorem ratio_product {s : Finset ℕ} (f : ℕ → ℕ)
    (hc : Set.Pairwise (↑s : Set ℕ) fun a b => (f a).Coprime (f b)) :
    (fun (n : ℕ) => (sigma 1 n : ℚ) / n) (∏ d ∈ s, f d) = ∏ d ∈ s, (fun (n : ℕ) => (sigma 1 n : ℚ) / n) (f d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : Set.Pairwise (↑s : Set ℕ) fun a b => (f a).Coprime (f b) := by
      intro i hi j hj hne
      exact hc (mem_insert_of_mem hi) (mem_insert_of_mem hj) hne
    have hcop : (f a).Coprime (∏ d ∈ s, f d) := Nat.coprime_prod_right_iff.mpr fun d hd =>
      hc (mem_insert_self _ _) (mem_insert_of_mem hd) (fun he => ha (he ▸ hd))
    rw [prod_insert ha,prod_insert ha,ratio_mul hcop,ih hs]

/-- A solution whose distinct odd predecessor parts are pairwise coprime
already belongs to the known six-element list. -/
theorem classify_coprime_parts {n : ℕ} (hn : 0 < n) (he : 2*sigma 1 n.totient=n)
    (hc : Set.Pairwise (↑((n.primeFactors.erase 2).image (fun (p : ℕ) => ordCompl[2] (p-1))) : Set ℕ) Nat.Coprime) :
    n=2 ∨ n=6 ∨ n=30 ∨ n=510 ∨ n=131070 ∨ n=8589934590 := by
  classical
  let P := n.primeFactors.erase 2
  let A := P.filter fun p => (fun (p : ℕ) => ordCompl[2] (p-1)) p = 1
  let B := P.filter fun p => (fun (p : ℕ) => ordCompl[2] (p-1)) p ≠ 1
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p := by
    have h := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
    have hne := (mem_erase.mp hp).1
    exact ⟨h,by have := h.two_le; omega⟩
  have hsplit {R : Type} [CommMonoid R] (f : ℕ → R) :
      (∏ p ∈ A,f p)*(∏ p ∈ B,f p) = ∏ p ∈ P,f p :=
    Finset.prod_filter_mul_prod_filter_not P (fun p => (fun (p : ℕ) => ordCompl[2] (p-1)) p=1) f
  obtain ⟨a,ha,hA⟩ := fermat_part_bound A (by
    intro p hp
    obtain ⟨hp',hodd⟩ := mem_filter.mp hp
    refine ⟨(hprime p hp').1,(hprime p hp').2,(fun (p : ℕ) => (p-1).factorization 2) p,?_⟩
    rw [predecessor,hodd,mul_one])
  have hr := equation_to_ratio hn he
  change (fun (n : ℕ) => (sigma 1 n : ℚ) / n) n.totient = ∏ p ∈ P, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p at hr
  rw [← hsplit (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ))] at hr
  have hpred : (∏ p ∈ P, (p-1)) ∣ n.totient :=
    pred_product_divides (erase_subset _ _)
  have hm : 0 < n.totient := Nat.totient_pos.mpr hn
  by_cases hb : B.Nonempty
  · let D := B.image (fun (p : ℕ) => ordCompl[2] (p-1))
    let fiber := fun d : ℕ => B.filter fun p => (fun (p : ℕ) => ordCompl[2] (p-1)) p = d
    let powPart := fun d : ℕ => d^(fiber d).card
    let W := ∏ d ∈ D, powPart d
    have hD : D.Nonempty := hb.image _
    have hmap (p : ℕ) (hp : p ∈ B) : (fun (p : ℕ) => ordCompl[2] (p-1)) p ∈ D := mem_image_of_mem _ hp
    have hfiber (d : ℕ) (hd : d ∈ D) : (fiber d).Nonempty := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    have hpart (d : ℕ) (hd : d ∈ D) : 1 < d ∧ (2:ℕ).Coprime d := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      have hp' := (mem_filter.mp hp).1
      have hpos := oddPart_pos (hprime p hp').2
      have hne := (mem_filter.mp hp).2
      dsimp only at hne hpos ⊢
      exact ⟨by omega,oddPart_coprime (hprime p hp').2⟩
    have hW : W = ∏ p ∈ B, (fun (p : ℕ) => ordCompl[2] (p-1)) p := by
      have hg := Finset.prod_fiberwise_of_maps_to' hmap (fun d => d)
      simpa only [W,powPart,fiber,Finset.prod_const] using hg
    have hB : (∏ p ∈ B,(fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p) < (fun (n : ℕ) => (sigma 1 n : ℚ) / n) W := by
      rw [← Finset.prod_fiberwise_of_maps_to hmap (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ))]
      unfold W
      rw [ratio_product powPart]
      · refine Finset.prod_lt_prod_of_nonempty (fun d _ => ?_) (fun d hd => ?_) hD
        · exact Finset.prod_pos fun p hp => predRatio_pos (hprime p (mem_filter.mp (mem_filter.mp hp).1).1).2
        · exact nontrivial_fiber (hpart d hd).1 (hfiber d hd) (by
            intro p hp
            obtain ⟨hp',heq⟩ := mem_filter.mp hp
            obtain ⟨hP,_⟩ := mem_filter.mp hp'
            exact ⟨(hprime p hP).1,(hprime p hP).2,heq⟩)
      · intro x hx y hy hne
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
        have hxy := hc (mem_image_of_mem _ (mem_filter.mp hp).1)
          (mem_image_of_mem _ (mem_filter.mp hq).1) hne
        exact (hxy.pow_left _).pow_right _
    have hcop : (2^a : ℕ).Coprime W := Nat.coprime_prod_right_iff.mpr fun d hd =>
      (((hpart d hd).2).pow_left a).pow_right _
    have hwr : W ∣ ∏ p ∈ B,(p-1) := by
      rw [hW]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (p-1) 2)
    have hdvd : (2^a * W) ∣ n.totient := by
      rw [← ha]
      exact (by rw [← hsplit (fun p => p-1)]; exact mul_dvd_mul dvd_rfl hwr :
        (∏ p ∈ A,(p-1))*W ∣ ∏ p ∈ P,(p-1)).trans hpred
    have hpos : 0 < ∏ p ∈ A, (fun (p : ℕ) => (p : ℚ) / ((p-1 : ℕ) : ℚ)) p :=
      Finset.prod_pos fun p hp => predRatio_pos (hprime p (mem_filter.mp hp).1).2
    have hM : 0 ≤ (fun (n : ℕ) => (sigma 1 n : ℚ) / n) W := (hB.le.trans' (Finset.prod_nonneg fun p hp =>
      (predRatio_pos (hprime p (mem_filter.mp hp).1).2).le))
    have hcontra : (fun (n : ℕ) => (sigma 1 n : ℚ) / n) n.totient < (fun (n : ℕ) => (sigma 1 n : ℚ) / n) (2^a * W) := by
      rw [hr,ratio_mul hcop]
      exact (mul_lt_mul_of_pos_left hB hpos).trans_le (mul_le_mul_of_nonneg_right hA hM)
    exact False.elim (not_lt_of_ge (ratio_mono hm.ne' hdvd) hcontra)
  · have hB : B=∅ := not_nonempty_iff_eq_empty.mp hb
    rw [hB,prod_empty,mul_one] at hr
    have hdvd : 2^a ∣ n.totient := by
      rw [← ha]
      have h := hsplit (fun p => p-1)
      rw [hB,prod_empty,mul_one] at h
      exact h ▸ hpred
    have hpow : n.totient = 2^a := by
      by_contra hne
      have hlt := ratio_strict hm.ne' hdvd (Ne.symm hne)
      rw [hr] at hlt
      exact not_lt_of_ge hA hlt
    exact pure_classification n a hpow he

/-- Any unlisted solution has two different odd predecessor parts with
a common odd prime factor. -/
theorem unlisted_has_overlapping_parts {n : ℕ} (hn : 0 < n) (he : 2*sigma 1 n.totient=n)
    (hnot : ¬(n=2 ∨ n=6 ∨ n=30 ∨ n=510 ∨ n=131070 ∨ n=8589934590)) :
    ∃ p ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors.erase 2,
      (fun (p : ℕ) => ordCompl[2] (p-1)) p ≠ (fun (p : ℕ) => ordCompl[2] (p-1)) q ∧ ¬ Nat.Coprime ((fun (p : ℕ) => ordCompl[2] (p-1)) p) ((fun (p : ℕ) => ordCompl[2] (p-1)) q) := by
  by_contra hno
  apply hnot (classify_coprime_parts hn he ?_)
  intro a ha b hb hne
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  by_contra hbad
  exact hno ⟨p,hp,q,hq,hne,hbad⟩

end OddTotient

namespace OMA.R_oeis_a074777_R1_H1_R2

open ArithmeticFunction Finset Nat OddTotient

/-- The common-prime obstruction cannot be 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 * sigma 1 (Nat.totient n) = n →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2,
      ordCompl[2] (p-1) ≠ ordCompl[2] (q-1) →
      ¬ (3 ∣ ordCompl[2] (p-1) ∧ 3 ∣ ordCompl[2] (q-1))

/-- The common-prime obstruction cannot be an odd prime of size at least 5. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 2 * sigma 1 (Nat.totient n) = n →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2,
      ordCompl[2] (p-1) ≠ ordCompl[2] (q-1) →
      ∀ r : ℕ, r.Prime → 5 ≤ r →
        ¬ (r ∣ ordCompl[2] (p-1) ∧ r ∣ ordCompl[2] (q-1))

theorem main : H1 → H2 → OMA.R_oeis_a074777_R1.H1 := by
  intro h₁ h₂ n hn he
  by_contra hne
  obtain ⟨p,hp,q,hq,hdiff,hcop⟩ := unlisted_has_overlapping_parts hn he hne
  change (ordCompl[2] (p-1)).gcd (ordCompl[2] (q-1)) ≠ 1 at hcop
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hcop
  have hpd := hd.trans (Nat.gcd_dvd_left _ _)
  have hqd := hd.trans (Nat.gcd_dvd_right _ _)
  have hp0 : p-1 ≠ 0 := by
    have := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).two_le
    omega
  have hr2 : r ≠ 2 := fun hp2 =>
    Nat.not_dvd_ordCompl Nat.prime_two hp0 (hp2 ▸ hpd)
  by_cases hr3 : r=3
  · subst r
    exact h₁ n hn he p hp q hq hdiff ⟨hpd,hqd⟩
  · have hr5 : 5 ≤ r := by
      by_contra! hh
      have hr0 := hr.two_le
      interval_cases r <;> norm_num at *
    exact h₂ n hn he p hp q hq hdiff r hr hr5 ⟨hpd,hqd⟩

end OMA.R_oeis_a074777_R1_H1_R2
