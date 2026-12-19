import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2_H1_R1

/-! A one-terminal forest gives an abundance bound for the simple primes. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2_H1_R1.BinaryPathWidthOne (exhaust ledger)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_mul_le two_dvd_of_isUnitaryPerfect)

namespace OMA.OneTerminalAbundancy

private theorem simpleData {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    {p : ℕ} (hp : p ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) :
    p ∈ n.primeFactors ∧ p.Prime ∧ p ≠ 2 ∧ p ∉ S ∧ n.factorization p = 1 := by
  obtain ⟨he,hS⟩ := mem_filter.mp hp
  obtain ⟨hp2,hmem⟩ := mem_erase.mp he
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hlo := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hmem)
  have hhi : ¬2 ≤ n.factorization p := fun h => hS ((spec _).mpr
    ⟨hprime,hp2,(hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  exact ⟨hmem,hprime,hp2,hS,by omega⟩

private theorem uniqueParent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ∀ p ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ∀ q ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)),
      c ∣ p+1 → c ∣ q+1 → p=q := by
  intro c hc p hp q hq dp dq
  by_contra hne
  obtain ⟨_,hcprime,hc2,hcS,_⟩ := simpleData hn spec hc
  obtain ⟨hpn,_,_,_,hpe⟩ := simpleData hn spec hp
  obtain ⟨hqn,_,_,_,hqe⟩ := simpleData hn spec hq
  let F := fun t : ℕ => 1 + t^n.factorization t
  have dp' : c ∣ F p := by simpa [F,hpe,Nat.add_comm] using dp
  have dq' : c ∣ F q := by simpa [F,hqe,Nat.add_comm] using dq
  have hqer : q ∈ n.primeFactors.erase p := mem_erase.mpr ⟨Ne.symm hne,hqn⟩
  have hd := Nat.mul_dvd_mul dp' (dq'.trans (dvd_prod_of_mem F hqer))
  rw [mul_prod_erase _ _ hpn] at hd
  change c*c ∣ ∏ t ∈ n.primeFactors, (1+t^n.factorization t) at hd
  rw [prod_eq_two_mul hn, ← pow_two] at hd
  have cop : Nat.Coprime c 2 := (Nat.coprime_primes hcprime Nat.prime_two).mpr hc2
  exact hcS ((spec _).mpr ⟨hcprime,hc2,(cop.pow_left 2).dvd_of_dvd_mul_left hd⟩)

private theorem odd_square_tail (T : Finset ℕ) (k : ℕ) (hk : 3 ≤ k)
    (h : ∀ p ∈ T, k ≤ p ∧ Odd p) :
    (∏ p ∈ T, (1 + ((p : ℚ)^2)⁻¹)) ≤ 1 + (2 * (k : ℚ) - 3)⁻¹ := by
  induction T using Finset.strongInduction generalizing k with
  | H T ih =>
    have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℚ) < 2 * k - 3 := by linarith
    by_cases hne : T.Nonempty
    · let p := T.min' hne
      have hp := Finset.min'_mem T hne
      have hkp := (h p hp).1
      have hp' : (3 : ℚ) ≤ p := by exact_mod_cast (hk.trans hkp)
      have hp0 : (0 : ℚ) < p := by linarith
      have hppos : (0 : ℚ) < 2 * p - 3 := by linarith
      have hnext : ∀ q ∈ T.erase p, p + 2 ≤ q ∧ Odd q := by
        intro q hq
        obtain ⟨hqp, hqT⟩ := Finset.mem_erase.mp hq
        have hpq : p ≤ q := Finset.min'_le T q hqT
        have ho := (h q hqT).2
        refine ⟨?_, ho⟩
        obtain ⟨i, hi⟩ := (h p hp).2
        obtain ⟨j, hj⟩ := ho
        omega
      have hrest := ih _ (Finset.erase_ssubset hp) (p + 2) (by omega) hnext
      have hstep : (1 + ((p : ℚ)^2)⁻¹) * (1 + (2 * ((p + 2 : ℕ) : ℚ) - 3)⁻¹) ≤
          1 + (2 * (p : ℚ) - 3)⁻¹ := by
        push_cast
        have hnextpos : (0 : ℚ) < 2 * ((p : ℚ) + 2) - 3 := by linarith
        rw [show 1 + (2 * (p : ℚ) - 3)⁻¹ =
            ((2 * (p : ℚ) - 3) + 1) / (2 * (p : ℚ) - 3) by
              rw [add_div, div_self hppos.ne', one_div], le_div_iff₀ hppos]
        field_simp [hnextpos, hp0]
        nlinarith
      have hanti : (2 * (p : ℚ) - 3)⁻¹ ≤ (2 * (k : ℚ) - 3)⁻¹ := by
        apply inv_anti₀ hkpos
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hkp) (by norm_num)) _
      rw [← Finset.mul_prod_erase T (fun p => 1 + ((p : ℚ)^2)⁻¹) hp]
      exact (mul_le_mul_of_nonneg_left hrest (by positivity)).trans (hstep.trans (by linarith))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne, le_of_lt hkpos]

private theorem five_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  have hne4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have := hp.two_le
  omega

private def abundance (p e : ℕ) : ℚ := 1 + ((p : ℚ) ^ e)⁻¹

private theorem abundance_nonneg (p e : ℕ) : 0 ≤ abundance p e := by
  unfold abundance
  positivity

private theorem abundance_anti {p a b : ℕ} (hp : 0 < p) (hab : a ≤ b) :
    abundance p b ≤ abundance p a := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact add_le_add_right (inv_anti₀ (pow_pos hp0 _) (pow_le_pow_right₀ hp1 hab)) 1

private theorem abundance_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, abundance p (n.factorization p) = 2 := by
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      abundance p (n.factorization p) =
        (1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold abundance
    field_simp
    ring
  have hnum := congrArg (fun u : ℕ => (u : ℚ)) (prod_eq_two_mul hn)
  have hden := congrArg (fun u : ℕ => (u : ℚ)) (prod_primeFactors_pow_self hn.2.ne')
  push_cast at hnum hden
  rw [prod_congr rfl hpoint, prod_div_distrib, hnum, hden]
  have hn0 : (0 : ℚ) < n := by exact_mod_cast hn.2
  field_simp

private theorem path_product (g : ℕ → ℕ) (m : ℕ)
    (large : ∀ i ≤ m, 5 ≤ g i) (grow : ∀ i < m, 2 * g i ≤ g (i+1) + 1) :
    (∏ i ∈ range (m+1), abundance (g i) 1) ≤ (3 / 2 : ℚ) := by
  let potential (p : ℕ) : ℚ := 1 + 2 / ((p : ℚ) - 1)
  have step {p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) (h : 2*p ≤ q+1) :
      abundance p 1 * potential q ≤ potential p := by
    have hp' : (5 : ℚ) ≤ p := by exact_mod_cast hp
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq
    have h' : 2*(p : ℚ) ≤ q+1 := by exact_mod_cast h
    have dp : 0 < (p : ℚ) - 1 := by linarith
    have dq : 0 < (q : ℚ) - 1 := by linarith
    have hd : 2 / ((q : ℚ)-1) ≤ 1 / ((p : ℚ)-1) := by
      apply (div_le_div_iff₀ dq dp).mpr
      linarith
    calc
      _ ≤ abundance p 1 * (1 + 1 / ((p : ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hd 1) (abundance_nonneg _ _)
      _ = _ := by
        simp only [abundance, pow_one, potential]
        have hp0 : (0 : ℚ) < p := by linarith
        field_simp
        ring
  have hprod : (∏ i ∈ range m, abundance (g i) 1) * potential (g m) ≤ potential (g 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (step (large m (by omega)) (large (m+1) le_rfl)
        (grow m (by omega))) (prod_nonneg fun i _ => abundance_nonneg _ _)).trans
        (ih (fun i hi => large i (by omega)) (fun i hi => grow i (by omega)))
  have last : abundance (g m) 1 ≤ potential (g m) := by
    have hp : (5 : ℚ) ≤ g m := by exact_mod_cast large m le_rfl
    simp only [abundance, pow_one, potential, ← one_div]
    apply add_le_add_right
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have first : potential (g 0) ≤ 3 / 2 := by
    have hp : (5 : ℚ) ≤ g 0 := by exact_mod_cast large 0 (Nat.zero_le _)
    have hd : 2 / ((g 0 : ℚ)-1) ≤ 1/2 := by
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith
    dsimp [potential]
    linarith
  rw [prod_range_succ]
  exact (mul_le_mul_of_nonneg_left last (prod_nonneg fun i _ => abundance_nonneg _ _)).trans
    (hprod.trans first)

private theorem repeated_product {n : ℕ} {S : Finset ℕ}
    (rep : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p)
    (h3 : 3 ∈ S) (e3 : 6 ≤ n.factorization 3) :
    (∏ p ∈ S, abundance p (n.factorization p)) ≤ (730 / 729 : ℚ) * (8 / 7) := by
  have tail := odd_square_tail (S.erase 3) 5 (by decide) (fun p hp => by
    obtain ⟨hne3, hS⟩ := mem_erase.mp hp
    have h := rep p hS
    exact ⟨five_le h.1 h.2.1 hne3, h.1.odd_of_ne_two h.2.1⟩)
  have htail : (∏ p ∈ S.erase 3, abundance p (n.factorization p)) ≤ (8 / 7 : ℚ) := by
    calc
      _ ≤ ∏ p ∈ S.erase 3, abundance p 2 := by
        apply prod_le_prod (fun p _ => abundance_nonneg p _)
        intro p hp
        have h := rep p (mem_of_mem_erase hp)
        exact abundance_anti h.1.pos h.2.2
      _ ≤ _ := by norm_num [abundance] at tail ⊢; exact tail
  have hthree : abundance 3 (n.factorization 3) ≤ (730 / 729 : ℚ) :=
    (abundance_anti (by decide) e3).trans (by norm_num [abundance])
  rw [← mul_prod_erase S _ h3]
  exact mul_le_mul hthree htail (prod_nonneg fun p _ => abundance_nonneg p _) (by norm_num)

end OMA.OneTerminalAbundancy


-- Step H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H2.R2.H1.R1 (reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H2.R2.H1.R1.lean)
-- Credit: @julianibarz

open OMA.OneTerminalAbundancy in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  intro q B W _ hW
  refine ⟨0, ?_⟩
  intro n hn S spec h3 _ _ residue _ size
  dsimp only
  intro width f k mem links top _ _ _ _ _
  exfalso
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have rep (p : ℕ) (hp : p ∈ S) := (spec p).mp hp
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨prime, ne2, dvd⟩ := rep p hp
    have hd := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans dvd
    exact mem_erase.mpr ⟨ne2, Nat.mem_primeFactors.mpr ⟨prime, hd, hn.2.ne'⟩⟩
  have hdis : Disjoint P S := disjoint_left.mpr fun p hp => (mem_filter.mp hp).2
  have parts : P ∪ S = n.primeFactors.erase 2 := by
    ext p
    simp only [P, mem_union, mem_filter]
    by_cases hp : p ∈ S
    · simp [hp, hsub hp]
    · simp [hp]
  have odd_card : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    rw [← ledger hn]
    calc
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨ne2, hp⟩ := mem_erase.mp hp
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two ne2).pow
        have hd : 2 ∣ 1 + p ^ n.factorization p := by obtain ⟨j, hj⟩ := hodd; omega
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hd
  have a3 : 3 ≤ n.factorization 2 := by
    rw [← parts, card_union_of_disjoint hdis] at odd_card
    have ppos : 0 < P.card := card_pos.mpr ⟨f 0, mem 0 (Nat.zero_le _)⟩
    omega
  have e3 : 6 ≤ n.factorization 3 := by
    obtain ⟨d, hd, hmod⟩ := residue
    have hd6 : 6 ≤ d := by simp only [mem_insert, mem_singleton] at hd; omega
    exact hd6.trans (hmod ▸ Nat.mod_le _ _)
  have hrep := repeated_product (n := n) (S := S) (fun p hp =>
    ⟨(rep p hp).1, (rep p hp).2.1,
      ((rep p hp).1.pow_dvd_iff_le_factorization hn.2.ne').mp (rep p hp).2.2⟩) h3 e3
  have data (p : ℕ) (hp : p ∈ P) := simpleData hn spec hp
  have grow {c p : ℕ} (hc : c ∈ P) (hp : p ∈ P) (hd : c ∣ p+1) :
      2*c ≤ p+1 :=
    two_mul_le (data c hc).2.1 (data c hc).2.2.1 (data p hp).2.1 (data p hp).2.2.1 hd
  have rise (c : ℕ) (hc : c ∈ P) (p : ℕ) (hp : p ∈ P) (hd : c ∣ p+1) : c < p := by
    have := grow hc hp hd
    have := (data c hc).2.1.two_le
    omega
  obtain ⟨g,j,gpath,_,cover⟩ := exhaust rise (uniqueParent hn spec) (width.trans hW)
    ⟨mem,links⟩ top
  let m := j+k
  have gmono : StrictMonoOn g (Set.Iic m) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    exact rise _ (gpath.1 i (by omega)) _ (gpath.1 (i+1) (by omega)) (gpath.2 i hi)
  have hsimple : (∏ p ∈ P, abundance p (n.factorization p)) ≤ (3 / 2 : ℚ) := by
    rw [prod_congr rfl (fun p hp => congrArg (abundance p) (data p hp).2.2.2.2), cover,
      prod_image (fun i hi j hj heq => gmono.injOn
        (show i ≤ m by have := mem_range.mp hi; omega)
        (show j ≤ m by have := mem_range.mp hj; omega) heq)]
    apply path_product
    · intro i hi
      have h := data (g i) (gpath.1 i hi)
      exact five_le h.2.1 h.2.2.1 (fun heq => h.2.2.2.1 (heq ▸ h3))
    · intro i hi
      exact grow (gpath.1 i (by omega)) (gpath.1 (i+1) (by omega)) (gpath.2 i hi)
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have no_two : 2 ∉ P ∪ S := by rw [parts]; simp
  have eq := abundance_product hn
  rw [← insert_erase htwo, ← parts, prod_insert no_two, prod_union hdis] at eq
  have hbin : abundance 2 (n.factorization 2) ≤ (9 / 8 : ℚ) :=
    (abundance_anti (by decide) a3).trans (by norm_num [abundance])
  have hm := mul_le_mul hsimple hrep
    (prod_nonneg fun p _ => abundance_nonneg p _) (by norm_num)
  have hall := mul_le_mul hbin hm
    (mul_nonneg (prod_nonneg fun p _ => abundance_nonneg p _)
      (prod_nonneg fun p _ => abundance_nonneg p _)) (by norm_num : (0 : ℚ) ≤ 9 / 8)
  rw [eq] at hall
  norm_num at hall
