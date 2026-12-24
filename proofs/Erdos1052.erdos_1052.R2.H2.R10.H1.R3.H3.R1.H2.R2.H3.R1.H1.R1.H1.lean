import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1_H1_R1

-- Credit: @JinhyeokYun
/-! The product of odd parts of all non-Mersenne roots divides the
remaining budget. This bounds their count logarithmically. The inherited
Graham path estimate and Mersenne tail bound then work without a cap
on the number of paths. Iterating the resulting next-prime bound costs
one squaring per prime up to an absorbable factor. -/

namespace Window1052
open Finset

private theorem root_cost {R : Finset ℕ} {d n X : ℕ} (hd : 0 < d) (hn : d ≤ 2^n)
    (hx : 0 < X) (hp : ∀ q ∈ R, Nat.Prime q) (hlarge : ∀ q ∈ R, X < q)
    (cap : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ d * ∏ q ∈ R, q) :
    ∑ q ∈ R.filter (fun q => ∀ r ∈ R, ¬ r ∣ q+1), 2 / ((q:ℚ)-1) ≤
      (4 + 2 * (n:ℚ)) / X := by
  let L := R.filter (fun q => ∀ r ∈ R, ¬ r ∣ q+1)
  let M := L.filter (fun q => ordCompl[2] (q+1) = 1)
  let T := L.filter (fun q => ¬ ordCompl[2] (q+1) = 1)
  have sub : T ⊆ R := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have dvd : (∏ q ∈ T, ordCompl[2] (q+1)) ∣ d :=
    Core19181Capacity.root_family_dvd cap hp sub fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  have count : T.card ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine le_trans ?_ ((Nat.le_of_dvd hd dvd).trans hn)
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q h => by
      have := (mem_filter.mp h).2
      have := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
      omega)
  have hm : ∑ q ∈ M, 2 / ((q:ℚ)-1) ≤ 4 / (X:ℚ) := by
    have low (q : ℕ) (hq : q ∈ M) : X + 2 ≤ q + 1 := by
      have := hlarge q (mem_filter.mp (mem_filter.mp hq).1).1
      omega
    have pure (q : ℕ) (hq : q ∈ M) : ∃ b : ℕ, q+1 = 2^b := by
      refine ⟨(q+1).factorization 2, ?_⟩
      have e : 2^(q+1).factorization 2 * ordCompl[2] (q+1) = q+1 :=
        Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
      rw [(mem_filter.mp hq).2, mul_one] at e
      exact e.symm
    simpa using Core19181MersenneTail.mersenne_tail M (by omega : 2 < X + 2) low pure
  have x : (0:ℚ) < X := by exact_mod_cast hx
  have ht : ∑ q ∈ T, 2 / ((q:ℚ)-1) ≤ 2 * (n:ℚ) / X := by
    calc
      _ ≤ ∑ _q ∈ T, 2 / (X:ℚ) := sum_le_sum fun q hq => by
        have : (X:ℚ) + 1 ≤ q := by exact_mod_cast hlarge q (sub hq)
        exact div_le_div_of_nonneg_left (by norm_num) x (by linarith)
      _ = (T.card:ℚ) * (2 / X) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n:ℚ) * (2 / X) := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
      _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not L (fun q => ordCompl[2] (q+1) = 1)
    (fun q => 2 / ((q:ℚ)-1)), add_div]
  exact add_le_add hm ht

private theorem reach {R : Finset ℕ} {c d t X n : ℕ}
    (hc : 0 < c) (hx : 0 < X) (ht : X ≤ t) (hn : d ≤ 2^n)
    (hp : ∀ q ∈ R, Nat.Prime q ∧ q ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    (cap : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ d * ∏ q ∈ R, q)
    (eq : (t+1)*c*(∏ q ∈ R, (q+1)) = t*d*(∏ q ∈ R, q))
    (hlarge : ∀ q ∈ R, X < q) : X ≤ (5+2*n)*d := by
  by_contra! big
  have cd : c < d := by
    by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left t bad)
      (show (∏ q ∈ R, q) ≤ ∏ q ∈ R, (q+1) from prod_le_prod' (fun q _ => Nat.le_succ q))
    have p : 0 < ∏ q ∈ R, (q+1) := prod_pos (fun q _ => Nat.succ_pos _)
    have := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) hc) p
    exact not_lt_of_ge (eq.le.trans h) this
  have hd := hc.trans cd
  have mass := root_cost hd hn hx (fun q h => (hp q h).1) hlarge cap
  have h₁ : (c:ℚ) + 1 ≤ d := by exact_mod_cast cd
  have h₂ : (5+2*(n:ℚ))*d < X := by exact_mod_cast big
  have h₃ : (X:ℚ) ≤ t := by exact_mod_cast ht
  have hc' : (0:ℚ) < c := by exact_mod_cast hc
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hx' : (0:ℚ) < X := by exact_mod_cast hx
  have ht' := hx'.trans_le h₃
  let W := 2 * ((t:ℚ)+1) * c / (t*d)
  let B := (4+2*(n:ℚ)) / X
  have small : W < 2*(1-B) := by
    have u : (c:ℚ)*X ≤ (d:ℚ)*t :=
      mul_le_mul (by linarith) h₃ hx'.le hd'.le
    unfold W B
    field_simp
    nlinarith only [u, mul_lt_mul_of_pos_right h₂ ht', mul_le_mul_of_nonneg_right h₁
      (show (0:ℚ) ≤ (X:ℚ)*t by positivity)]
  have w : 0 ≤ W := by unfold W; positivity
  have b : B < 1 := by linarith
  refine Core19181Reflection.reject_node hp uniq w ?_ mass b small
  have pos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := prod_pos fun q h => by exact_mod_cast (hp q h).1.pos
  have eq' : ((t:ℚ)+1)*c*(∏ q ∈ R, ((q:ℚ)+1)) = (t:ℚ)*d*(∏ q ∈ R, (q:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℚ) eq
  apply le_of_eq
  rw [Core3139Seed.mass_add_inv (fun q h => (hp q h).1.pos), prod_div_distrib]
  unfold W
  field_simp
  linear_combination -eq'

private theorem cost_bound {k d : ℕ} (hd : 0 < d)
    (budget : d * 2^(16*k+32) ≤ 2^(64*2^k)) :
    (5+2*(64*2^k))*d < 2^(64*2^k-16) := by
  have h : 0 < 2^k := by positivity
  have h₁ : 5+2*(64*2^k) < 2^(16*k+16) := by
    have h₂ : 2^(16+k) ≤ 2^(16*k+16) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at h₂
    norm_num at h₂
    omega
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℕ)^16 from Nat.zero_le _)
  calc
    _ < 2^16 * (2^(16*k+16)*d) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h₁ hd) (by decide)
    _ = d * 2^(16*k+32) := by
      rw [show 16*k+32 = 16+(16*k+16) by omega, pow_add 2 16]
      ac_rfl
    _ ≤ _ := budget
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : 16 ≤ 64*2^k)]

private theorem capacity {a C D : ℕ} {S : Finset ℕ}
    (bal : (2^a+1)*C*(∏ q ∈ S, (q+1)) = 2^a*D*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (q+1)) ∣ D * ∏ q ∈ S, q := by
  have shift (T : Finset ℕ) : ordCompl[2] (∏ q ∈ T, (q+1)) =
      ∏ q ∈ T, ordCompl[2] (q+1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih => simp only [prod_insert hx, Nat.ordCompl_mul, ih]
  rw [mul_assoc (2^a)] at bal
  have e := congrArg (fun n : ℕ => ordCompl[2] n) bal
  change ordCompl[2] (_ * _) = ordCompl[2] (2^a * _) at e
  rw [Nat.ordCompl_mul, shift, Nat.ordCompl_mul (2^a), Nat.ordCompl_self_pow Nat.prime_two,
    one_mul] at e
  apply dvd_trans _ (Nat.ordCompl_dvd (D * ∏ q ∈ S, q) 2)
  rw [← e]
  exact dvd_mul_left _ _

/-- Each selected prime consumes one unit of the counter, but the
product of those already selected bounds the next one. -/
theorem force (a C D : ℕ) (hC : 0 < C) (hD : 0 < D) (size : D ≤ 2^32)
    (S : Finset ℕ) (good : ∀ q ∈ S, Nat.Prime q ∧ q ≠ 2 ∧ ¬q ∣ D)
    (bal : (2^a+1)*C*(∏ q ∈ S, (q+1)) = 2^a*D*(∏ q ∈ S, q))
    (k : ℕ) (ha : 64*2^k ≤ a) :
    k < (S.filter (fun q => q ≤ 2^(64*2^k))).card := by
  have cap := capacity bal
  have uniq := Sparse139.unique_consumers good cap
  let F := S.filter (fun q => q ≤ 2^(64*2^k))
  have build (i : ℕ) (hi : i ≤ k+1) : ∃ T : Finset ℕ, T ⊆ F ∧ T.card = i ∧
      (D * ∏ q ∈ T, q) * 2^(16*i+32) ≤ 2^(64*2^i) := by
    induction i with
    | zero =>
      refine ⟨∅, empty_subset _, card_empty, ?_⟩
      simp only [prod_empty, mul_one, mul_zero, zero_add, pow_zero]
      exact (Nat.mul_le_mul_right _ size).trans (by decide)
    | succ i ih =>
      obtain ⟨T, sub, card, budget⟩ := ih (by omega)
      have ht : T ⊆ S := fun _ h => (mem_filter.mp (sub h)).1
      let R := S \ T
      have hr : R ⊆ S := sdiff_subset
      let d := D * ∏ q ∈ T, q
      let X : ℕ := 2^(64*2^i-16)
      have hd : 0 < d := Nat.mul_pos hD (prod_pos fun q h => (good q (ht h)).1.pos)
      have hn : d ≤ 2^(64*2^i) :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(16*i+32))).trans budget
      have hx : X ≤ 2^(64*2^k) := Nat.pow_le_pow_right (by decide)
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
          (by decide) (show i ≤ k by omega))))
      have lt : ∃ q ∈ R, q ≤ X := by
        by_contra! bad
        have hcap : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ d * ∏ q ∈ R, q := by
          apply dvd_trans (prod_dvd_prod_of_subset _ _ _ hr)
          change _ ∣ D * (∏ q ∈ T, q) * (∏ q ∈ S \ T, q)
          rw [mul_assoc, mul_comm (∏ q ∈ T, q), prod_sdiff ht]
          exact cap
        have eq : (2^a+1)*(C * ∏ q ∈ T, (q+1))*(∏ q ∈ R, (q+1)) =
            2^a*d*(∏ q ∈ R, q) := by
          rw [← prod_sdiff ht (f := fun q => q+1), ← prod_sdiff ht (f := fun q => q)] at bal
          unfold d R
          linear_combination (norm := ring) bal
        have h := reach (Nat.mul_pos hC (prod_pos fun q _ => Nat.succ_pos q))
          (show 0 < X by unfold X; positivity)
          (hx.trans (Nat.pow_le_pow_right (by decide) ha)) hn
          (fun q h => ⟨(good q (hr h)).1, (good q (hr h)).2.1⟩)
          (fun u hu p hp q hq => uniq u (hr hu) p (hr hp) q (hr hq)) hcap eq bad
        exact not_lt_of_ge h (cost_bound hd budget)
      obtain ⟨q, hq, low⟩ := lt
      have fresh : q ∉ T := (mem_sdiff.mp hq).2
      have qf : q ∈ F := mem_filter.mpr ⟨hr hq, low.trans hx⟩
      refine ⟨insert q T, insert_subset qf sub, by rw [card_insert_of_notMem fresh, card], ?_⟩
      have bound : q * 2^16 ≤ 2^(64*2^i) := by
        have h : 0 < 2^i := by positivity
        apply (Nat.mul_le_mul_right _ low).trans
        unfold X
        rw [← pow_add, Nat.sub_add_cancel (by omega : 16 ≤ 64*2^i)]
      rw [prod_insert fresh, show 16*(i+1)+32 = 16*i+32+16 by omega,
        pow_add 2 (16*i+32), show 64*2^(i+1) = 64*2^i + 64*2^i by rw [pow_succ]; ring,
        pow_add 2 (64*2^i)]
      exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul budget bound)
  obtain ⟨T, sub, card, _⟩ := build (k+1) le_rfl
  exact Nat.lt_of_succ_le (card.symm.le.trans (card_le_card sub))

end Window1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1_H1_R1.H1 := Window1052.force
