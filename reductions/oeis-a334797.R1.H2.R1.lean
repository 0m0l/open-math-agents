import OMAReductions.R_oeis_a334797_R1

-- Reduction oeis-a334797.R1.H2.R1 of step oeis-a334797.R1.H2
-- Credit: @dywsy21

/- Write r for the least prime factor of h. The two remaining questions
concern only prime-exponent numbers, with all other variables bounded in
terms of r. The proof first counts primes of the form 2u+1 for u dividing h.
The two signs at every squarefree order force distinct such primes. At
prime orders one sign needs at least three. This gives Ω(h) ≥ 8 and makes
it possible to check the small exponents independently of h. -/

namespace OMA.R_oeis_a334797_R1_H2_R1

open OMA.S_oeis_a334797 Finset

lemma no_three {h : ℕ} (hs : Squarefree (2^(4*h)-1)) : ¬ 3 ∣ h := by
  intro h3
  have hd := Nat.pow_sub_one_dvd_pow_sub_one 2 (show 6 ∣ 4*h by omega)
  exact Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three
    ((by decide : 3 * 3 ∣ 2^6-1).trans hd)

lemma no_five {h : ℕ} (hs : Squarefree (2^(4*h)-1)) : ¬ 5 ∣ h := by
  intro h5
  have hd := Nat.pow_sub_one_dvd_pow_sub_one 2 (show 20 ∣ 4*h by omega)
  exact Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide)
    ((by decide : 5 * 5 ∣ 2^20-1).trans hd)

lemma odd_parts {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    2^d-1 ≡ 3 [MOD 4] ∧ 2^d-1 ≡ 1 [MOD 3] ∧
    3 * ((2^d+1)/3) = 2^d+1 ∧ (2^d+1)/3 ≡ 3 [MOD 4] := by
  have h4 : 4 ∣ 2^d := by
    exact pow_dvd_pow (2 : ℕ) (show 2 ≤ d by omega)
  have h3 : 2^d ≡ 2 [MOD 3] := by
    obtain ⟨k, rfl⟩ := ho
    rw [pow_succ, pow_mul]
    have h := ((show 2^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
    simpa using h
  have hp : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  unfold Nat.ModEq at *
  omega

lemma parts_dvd {h d : ℕ} (hd : d ∣ h) :
    (2^d-1)*(2^d+1) ∣ 2^(4*h)-1 := by
  have he : 2*d ∣ 4*h := (Nat.mul_dvd_mul_left 2 hd).trans
    ⟨2, by ring⟩
  have heq : (2^d-1)*(2^d+1) = 2^(2*d)-1 := by
    have hp : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    rw [mul_comm 2 d, pow_mul, sq, Nat.sub_mul, one_mul, mul_add, mul_one]
    omega
  rw [heq]
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 he

lemma mod_eight {p d : ℕ} (hp : p.Prime) (ho : Odd d)
    (hd : p ∣ 2^d-1 ∨ p ∣ 2^d+1) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 7 := by
  have hp2 : p ≠ 2 := by
    have he : 2 ∣ 2^d := dvd_pow_self _ (by obtain ⟨j, hj⟩ := ho; omega)
    have hpos : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    rintro rfl
    rcases hd with hw | hw <;> omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d+1 = k+k := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j+1, by omega⟩
  rcases hd with hm | hm
  · have he : (2 : ZMod p)^d = 1 := by
      have hv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hm
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv.symm
    have hsq : IsSquare (2 : ZMod p) := by
      refine ⟨2^k, ?_⟩
      rw [← pow_add, ← hk, pow_succ, he, one_mul]
    exact ((ZMod.exists_sq_eq_two_iff hp2).mp hsq).imp_right Or.inr
  · have he : (2 : ZMod p)^d = -1 := by
      have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hm
      push_cast at hv
      exact eq_neg_of_add_eq_zero_left hv
    have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨2^k, ?_⟩
      rw [← pow_add, ← hk, pow_succ, he, neg_one_mul]
    exact ((ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq).imp_right Or.inl

lemma compare {h d p : ℕ} (ho : Odd h) (hq : InA334797 (4*h+1)) (hd : d ∣ h)
    (hp : p.Prime) (hw : p ∣ 2^d-1 ∨ p ∣ 2^d+1) :
    (p % 4 = 3 ∧ p-1 ∣ 4*h) ∨ (p % 4 = 1 ∧ 4*h ∣ p-1) := by
  have hv := mod_eight hp (ho.of_dvd_nat hd) hw
  have hfull : p ∣ 2^(4*h)-1 := (hp.dvd_mul.mpr hw).trans (parts_dvd hd)
  have hcomp := hq.2 p hp (by simpa using hfull)
  rw [Nat.add_sub_cancel] at hcomp
  rcases hcomp with hh | hh
  · left
    refine ⟨?_, hh⟩
    have hn : ¬ 8 ∣ p-1 := fun ht => by
      have ha := ht.trans hh
      obtain ⟨j, hj⟩ := ho
      omega
    omega
  · right
    exact ⟨by have h4 := (dvd_mul_right 4 h).trans hh; omega, hh⟩

lemma component_mod {h d n : ℕ} (ho : Odd h) (hq : InA334797 (4*h+1))
    (hd : d ∣ h) (hn : n ∣ 2^d-1 ∨ n ∣ 2^d+1) (hs : Squarefree n) :
    (∏ p ∈ n.primeFactors with p % 4 = 3, p) ≡ n [MOD 4*h] := by
  let S := n.primeFactors.filter fun p => ¬ p%4 = 3
  have hprod : (∏ p ∈ S, p) ≡ 1 [MOD 4*h] := by
    have hh : ∀ p ∈ S, p ≡ 1 [MOD 4*h] := by
      intro p hp
      obtain ⟨hp, hn3⟩ := mem_filter.mp hp
      obtain ⟨hpr, hpn, -⟩ := Nat.mem_primeFactors.mp hp
      have hw := hn.imp (fun h => hpn.trans h) (fun h => hpn.trans h)
      have hbig := (compare ho hq hd hpr hw).resolve_left (fun h => hn3 h.1)
      exact ((Nat.modEq_iff_dvd' hpr.one_le).mpr hbig.2).symm
    simpa using (Nat.ModEq.prod (f := id) (g := fun _ => 1) hh)
  have htotal : (∏ p ∈ n.primeFactors with p % 4 = 3, p) * (∏ p ∈ S, p) = n :=
    (prod_filter_mul_prod_filter_not n.primeFactors (fun p => p % 4 = 3) id).trans
      (Nat.prod_primeFactors_of_squarefree hs)
  have he := (hprod.mul_left (∏ p ∈ n.primeFactors with p % 4 = 3, p)).symm
  rw [mul_one, htotal] at he
  exact he

lemma component_dvd (n : ℕ) : (∏ p ∈ n.primeFactors with p % 4 = 3, p) ∣ n :=
  (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
    (filter_subset (fun p : ℕ => p % 4 = 3) n.primeFactors)).trans n.prod_primeFactors_dvd

lemma component_prime {p n : ℕ} (hp : p.Prime) (hd : p ∣ (∏ p ∈ n.primeFactors with p % 4 = 3, p)) :
    p ∣ n ∧ p % 4 = 3 := by
  have hm := (hp.prime.dvd_finsetProd_iff id).mp hd
  obtain ⟨t, ht, hpt⟩ := hm
  obtain ⟨ht, ht4⟩ := mem_filter.mp ht
  obtain ⟨htp, htn, -⟩ := Nat.mem_primeFactors.mp ht
  have heq := (Nat.prime_dvd_prime_iff_eq hp htp).mp hpt
  exact heq.symm ▸ And.intro htn ht4

lemma small_info {p h : ℕ} (hh : 1 < h) (hq : InA334797 (4*h+1))
    (hs : Squarefree (2^(4*h)-1)) (hp : p.Prime) (hn3 : p ≠ 3)
    (h4 : p % 4 = 3) (hd : p-1 ∣ 4*h) :
    p % 12 = 11 ∧ 3*p < 4*h := by
  have h3 := no_three hs
  have hq3 : ¬ 3 ∣ 4*h+1 := fun h =>
    (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.1).mp h; omega)
  have hp3 : ¬ 3 ∣ p := fun h =>
    hn3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hp1 : ¬ 3 ∣ p-1 := fun h => by have := h.trans hd; omega
  have hp12 : p % 12 = 11 := by
    have hm : p ≡ 11 [MOD 3*4] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 4)).mp
        ⟨show p % 3 = 2 by omega, h4⟩
    exact hm
  have hneq : p-1 ≠ 2*h := by omega
  have h2 : p-1 ∣ 2*h := by
    have hm : 2 * (p/2) ∣ 2 * (2*h) := by convert hd using 1 <;> omega
    have hc := Nat.coprime_two_right.mpr (show Odd (p/2) by rw [Nat.odd_iff]; omega)
    have hv := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide) hm)
    convert Nat.mul_dvd_mul_left 2 hv using 1
    omega
  have hpbound := Nat.le_of_dvd (show 0 < 2*h by omega) h2
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by
    by_contra! hklt
    interval_cases k <;> simp_all
  have hlt := Nat.mul_le_mul_left (p-1) hk2
  exact ⟨hp12, by omega⟩

lemma component_residue {h d n : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1))
    (hd : d ∣ h) (hn : n ∣ 2^d-1 ∨ n ∣ 2^d+1)
    (h3 : ¬ 3 ∣ n) (h4 : n ≡ 3 [MOD 4]) (hsn : Squarefree n) :
    (∏ p ∈ n.primeFactors with p % 4 = 3, p) % 12 = 11 ∧
      ((∏ p ∈ n.primeFactors with p % 4 = 3, p).Prime →
        3 * (∏ p ∈ n.primeFactors with p % 4 = 3, p) < 4*h) := by
  have hinfo (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hp4 : p%4 = 3) :
      p%12 = 11 ∧ 3*p < 4*h := by
    have hw := hn.imp (fun h => hpn.trans h) (fun h => hpn.trans h)
    have hc := (compare ho hq hd hp hw).resolve_right (by omega)
    exact small_info hh hq hs hp (fun he => h3 (he ▸ hpn)) hp4 hc.2
  have hmod := (component_mod ho hq hd hn hsn).of_dvd (dvd_mul_right 4 h)
  have hf : (∏ p ∈ n.primeFactors with p % 4 = 3, p) % 4 = 3 := hmod.trans h4
  have hprod (S : Finset ℕ) (hm : ∀ p ∈ S, p%12 = 11) :
      (∏ p ∈ S, p) % 12 = 1 ∨ (∏ p ∈ S, p) % 12 = 11 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp, Nat.mul_mod, hm p (mem_insert_self _ _)]
      rcases ih (fun t ht => hm t (mem_insert_of_mem ht)) with he | he <;> rw [he] <;> decide
  have h12 : (∏ p ∈ n.primeFactors with p % 4 = 3, p) % 12 = 1 ∨ (∏ p ∈ n.primeFactors with p % 4 = 3, p) % 12 = 11 := by
    apply hprod
    intro p hp
    obtain ⟨hp, hp4⟩ := mem_filter.mp hp
    obtain ⟨hpr, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    exact (hinfo p hpr hpn hp4).1
  refine ⟨by omega, ?_⟩
  intro hp
  have hv := component_prime hp (dvd_refl _)
  exact (hinfo _ hp hv.1 hv.2).2

/-- The two products A and B of prime factors congruent to 3 modulo 4
satisfy A + 2 ≡ 3B modulo 4h. Their residues modulo 3 rule out equality.
If each were prime, both sides would lie below 4h. -/
lemma obstruction {h d : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1))
    (hd : d ∣ h) (hd1 : 1 < d) :
    let A := (∏ p ∈ (2^d-1).primeFactors with p % 4 = 3, p)
    let B := (∏ p ∈ ((2^d+1)/3).primeFactors with p % 4 = 3, p)
    4*h < A*B ∧ (¬ A.Prime ∨ ¬ B.Prime) := by
  let M := 2^d-1
  let P := (2^d+1)/3
  let A := (∏ p ∈ M.primeFactors with p % 4 = 3, p)
  let B := (∏ p ∈ P.primeFactors with p % 4 = 3, p)
  obtain ⟨hm4, hm3, heq, hp4⟩ := odd_parts hd1 (ho.of_dvd_nat hd)
  have hmul := parts_dvd hd
  have hsf : Squarefree (M * (2^d+1)) := hs.squarefree_of_dvd hmul
  have hpn : P ∣ 2^d+1 := ⟨3, by rw [mul_comm]; exact heq.symm⟩
  have hsp : Squarefree P := hsf.of_mul_right.squarefree_of_dvd hpn
  have hmnd : ¬ 3 ∣ M := by
    change ¬ 3 ∣ 2^d-1
    unfold Nat.ModEq at hm3
    omega
  have hpnd : ¬ 3 ∣ P := by
    intro hbad
    have h9 := Nat.mul_dvd_mul (dvd_refl 3) hbad
    rw [show 3 * P = 2^d+1 from heq] at h9
    exact Nat.squarefree_iff_prime_squarefree.mp hsf.of_mul_right 3 Nat.prime_three h9
  have hA : A%12 = 11 ∧ (A.Prime → 3*A < 4*h) :=
    component_residue hh ho hq hs hd (Or.inl (dvd_refl M)) hmnd hm4 hsf.of_mul_left
  have hB : B%12 = 11 ∧ (B.Prime → 3*B < 4*h) :=
    component_residue hh ho hq hs hd (Or.inr hpn) hpnd hp4 hsp
  have hAm : A ≡ M [MOD 4*h] := component_mod ho hq hd (Or.inl (dvd_refl M)) hsf.of_mul_left
  have hBm : B ≡ P [MOD 4*h] := component_mod ho hq hd (Or.inr hpn) hsp
  have hab : A+2 ≡ 3*B [MOD 4*h] := by
    apply (hAm.add_right 2).trans
    rw [show M+2 = 3*P by
      have ht : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
      dsimp [M, P]
      omega]
    exact (hBm.mul_left 3).symm
  have hne : A+2 ≠ 3*B := by
    have hres : A % 3 = 2 := (show A ≡ 11 [MOD 12] from hA.1).of_dvd (by decide : 3 ∣ 12)
    omega
  have hlarge : 4*h ≤ A+2 ∨ 4*h ≤ 3*B := by
    by_contra! hj
    exact hne (hab.eq_of_lt_of_lt hj.1 hj.2)
  change 4*h < A*B ∧ (¬ A.Prime ∨ ¬ B.Prime)
  have ha : 11 ≤ A := by omega
  have hb : 11 ≤ B := by omega
  constructor
  · rcases hlarge with h | h <;> nlinarith
  · by_contra! hp
    have := hA.2 hp.1
    have := hB.2 hp.2
    omega

/-- The asserted divisibilities would force A * B to divide 4h − 1.
Thus a qualifying h would itself refute the step. -/
lemma impossible_conclusion {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1))
    (hall : ∀ p : ℕ, p.Prime → 5 ≤ p → p < 4*h+1 → p-1 ∣ 4*h → p ∣ 4*h-1) :
    False := by
  let P := (2^h+1)/3
  let W := (∏ p ∈ (2^h-1).primeFactors with p % 4 = 3, p)*(∏ p ∈ P.primeFactors with p % 4 = 3, p)
  have hgt : 4*h < W := (obstruction hh ho hq hs (dvd_refl h) hh).1
  have hp : 3*P = 2^h+1 := (odd_parts hh ho).2.2.1
  have hd : W ∣ (2^h-1)*P := mul_dvd_mul (component_dvd _) (component_dvd _)
  have h3 : 3*W ∣ 2^(4*h)-1 := by
    have hd' := Nat.mul_dvd_mul_left 3 hd
    rw [mul_left_comm 3 (2^h-1) P, hp] at hd'
    exact hd'.trans (parts_dvd (dvd_refl h))
  have hs3 : Squarefree (3*W) := hs.squarefree_of_dvd h3
  have hw : W ∣ 4*h-1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hs3.of_mul_right,
        Nat.prod_primeFactors_dvd_iff (by omega)]
    intro p hm
    obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.mp hm
    have hp4 : p % 4 = 3 := by
      rcases hp.dvd_mul.mp hpd with h | h
      · exact (component_prime hp h).2
      · exact (component_prime hp h).2
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact Nat.squarefree_iff_prime_squarefree.mp hs3 3 Nat.prime_three
        (Nat.mul_dvd_mul_left 3 hpd)
    have hpn := hpd.trans ((dvd_mul_left W 3).trans h3)
    have hm' := hq.2 p hp (by simpa using hpn)
    rw [Nat.add_sub_cancel] at hm'
    have hd' := hm'.resolve_right (fun he => by have := (dvd_mul_right 4 h).trans he; omega)
    have hlt : p < 4*h+1 := by
      have := Nat.le_of_dvd (show 0 < 4*h by omega) hd'
      obtain ⟨j, hj⟩ := ho
      omega
    exact Nat.mem_primeFactors.mpr ⟨hp, hall p hp (by omega) hlt hd', by omega⟩
  have := Nat.le_of_dvd (show 0 < 4*h-1 by omega) hw
  omega

-- The next four lemmas are from @Aranduil's parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/reductions/oeis-a334797.R1.lean#L296-L369
lemma prime_three_four {n : ℕ} (hn : n%4 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%4 = 3 := by
  by_contra! h
  have prod_one (l : List ℕ) (hl : ∀ p ∈ l, p%4 = 1) : l.prod%4 = 1 := by
    induction l with
    | nil => decide
    | cons x l ih =>
      rw [List.prod_cons, Nat.mul_mod, hl x (by simp), ih (fun p hp => hl p (by simp [hp]))]
  have hnn : n ≠ 0 := by omega
  have hp := prod_one n.primeFactorsList (by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have hnd := h p pr hd
    have ho : p ≠ 2 := by rintro rfl; omega
    have op := Nat.odd_iff.mp (pr.odd_of_ne_two ho)
    omega)
  rw [Nat.prod_primeFactorsList hnn] at hp
  omega

open Polynomial

lemma cyclo_four (n : ℕ) (hn : 1 < n) (hs : Squarefree n) :
    (cyclotomic n (ZMod 4)).eval 2 = -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    let m := n / p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have heq : m*p = n := Nat.div_mul_cancel hpd
    have hpm := hp.two_le
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hmlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
    have hms : Squarefree m := hs.squarefree_of_dvd (heq ▸ dvd_mul_right m p)
    have hnd : ¬p ∣ m := by
      intro hd
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (heq ▸ mul_dvd_mul hd (dvd_refl p))
    have hz : (2 : ZMod 4)^p = 0 := by
      obtain ⟨j,hj⟩ : ∃ j, p = 2+j := ⟨p-2,by omega⟩
      rw [hj,pow_add]
      rw [show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
    have hh := congrArg (eval (2 : ZMod 4))
      (cyclotomic_expand_eq_cyclotomic_mul hp hnd (ZMod 4))
    rw [expand_eval, hz, eval_mul, heq] at hh
    by_cases hm1 : m = 1
    · simpa [hm1, cyclotomic_one, show (2 : ZMod 4)-1 = 1 by decide] using hh.symm
    · rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega),
        ih m hmlt (by omega) hms] at hh
      linear_combination hh

lemma phi_prod (n : ℕ) (hn : 0 < n) :
    (∏ d ∈ n.divisors, ((cyclotomic d ℤ).eval 2).toNat) = 2^n-1 := by
  have hp := congrArg (eval (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  have he (d : ℕ) : (((cyclotomic d ℤ).eval 2).toNat : ℤ) = (cyclotomic d ℤ).eval 2 :=
    Int.toNat_of_nonneg (cyclotomic_pos' d (by decide : (1:ℤ)<2)).le
  have hpow : (1:ℕ) ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hpow]
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, he] using hp

lemma phi_mod (n : ℕ) (hn : 1 < n) (hs : Squarefree n) :
    ((cyclotomic n ℤ).eval 2).toNat % 4 = 3 := by
  have he : (((cyclotomic n ℤ).eval 2).toNat : ℤ) = (cyclotomic n ℤ).eval 2 :=
    Int.toNat_of_nonneg (cyclotomic_pos' n (by decide : (1:ℤ)<2)).le
  have hh := congrArg (fun z : ℤ => (z:ZMod 4)) he
  have hh' := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod 4))
  have ee : ((((cyclotomic n ℤ).eval 2).toNat : ℕ) : ZMod 4) = 3 := by
    calc
      _ = (((cyclotomic n ℤ).eval 2 : ℤ) : ZMod 4) := by exact_mod_cast hh
      _ = (cyclotomic n (ZMod 4)).eval 2 := by simpa using hh'.symm
      _ = 3 := by rw [cyclo_four n hn hs]; decide
  exact congrArg ZMod.val ee

/-- A factor of a cyclotomic value cannot recur at an index not divisible by its index. -/
lemma primitive_three {N n : ℕ} (hn : 1 < n) (hf : Squarefree n)
    (hN : 0 < N) (hd : n ∣ N) (hs : Squarefree (2^N-1)) :
    ∃ t : ℕ, t.Prime ∧ t % 4 = 3 ∧ t ∣ 2^n-1 ∧
      ∀ j : ℕ, 0 < j → j ∣ N → t ∣ 2^j-1 → n ∣ j := by
  let F := fun i => ((cyclotomic i ℤ).eval 2).toNat
  obtain ⟨t, ht, htf, ht4⟩ := prime_three_four (phi_mod n hn hf)
  change t ∣ F n at htf
  have hmem := Nat.mem_divisors_self n (by omega)
  have hmult := htf.trans (Finset.dvd_prod_of_mem F hmem)
  have hprod (k : ℕ) (hk : 0 < k) : (∏ i ∈ k.divisors, F i) = 2^k-1 := phi_prod k hk
  rw [hprod n (by omega)] at hmult
  refine ⟨t, ht, ht4, hmult, ?_⟩
  intro j hj hjN htj
  by_contra hnj
  have hsub : j.divisors ⊆ N.divisors.erase n := by
    intro k hk
    have hkj := Nat.dvd_of_mem_divisors hk
    exact mem_erase.mpr ⟨fun he => hnj (he ▸ hkj),
      Nat.mem_divisors.mpr ⟨hkj.trans hjN, hN.ne'⟩⟩
  rw [← hprod j hj] at htj
  have hm := Nat.mul_dvd_mul (htj.trans (prod_dvd_prod_of_subset _ _ F hsub)) htf
  rw [prod_erase_mul _ _ (Nat.mem_divisors.mpr ⟨hd, hN.ne'⟩), hprod N hN] at hm
  exact Nat.squarefree_iff_prime_squarefree.mp hs t ht hm

lemma half_divides {t h : ℕ} (ht4 : t % 4 = 3) (ht : t-1 ∣ 4*h) : t/2 ∣ h := by
  have hm : 2 * (t/2) ∣ 2 * (2*h) := by convert ht using 1 <;> omega
  have hc := Nat.coprime_two_right.mpr (show Odd (t/2) by rw [Nat.odd_iff]; omega)
  exact hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide) hm)

lemma primitive_index {h d n : ℕ} (hh : 1 < h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1))
    (hd : d ∣ h) (hd1 : 1 < d) (ho : Odd d)
    (hn : n = d ∨ n = 2*d) (hf : Squarefree n) :
    ∃ a : ℕ, d ∣ a ∧ a ∣ h ∧ a % 3 = 2 ∧ (2*a+1).Prime ∧
      ((n = d ∧ a % 4 = 3) ∨ (n = 2*d ∧ a % 4 = 1)) := by
  have hdN := hd.trans (dvd_mul_left h 4)
  have hnN : n ∣ 4*h := by
    rcases hn with he | he
    · exact he ▸ hdN
    · rw [he]
      exact (Nat.mul_dvd_mul_left 2 hd).trans ⟨2, by ring⟩
  obtain ⟨t, ht, ht4, htn, hprim⟩ := primitive_three (by omega) hf (by omega) hnN hs
  have hfull := htn.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hnN)
  have hcomp := hq.2 t ht (by simpa using hfull)
  rw [Nat.add_sub_cancel] at hcomp
  have he := hcomp.resolve_right (fun hge => by
    have := (dvd_mul_right 4 h).trans hge
    omega)
  have ht2 : t ≠ 2 := by omega
  have hc := Nat.coprime_two_left.mpr (ht.odd_of_ne_two ht2)
  have heuler := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime ht] at heuler
  have htf := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp heuler.symm
  have hdn : d ∣ n := by rcases hn with he | he <;> simp [he]
  have hdt := hdn.trans (hprim (t-1) (by omega) he htf)
  have htodd := (ht.mod_two_eq_one_iff_ne_two).mpr ht2
  have heq2 : 2*(t/2) = t-1 := by omega
  have hdiv : d ∣ t/2 := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
    (show d ∣ 2*(t/2) by rw [heq2]; exact hdt)
  have ht3 : t ≠ 3 := by
    rintro rfl
    exact hd1.not_ge (Nat.le_of_dvd (show 0 < 3/2 by decide) hdiv)
  have h12 := (small_info hh hq hs ht ht3 ht4 he).1
  have heq : 2*(t/2)+1 = t := by omega
  refine ⟨t/2, hdiv, half_divides ht4 he, by omega, heq.symm ▸ ht, ?_⟩
  let _ : Fact t.Prime := ⟨ht⟩
  obtain ⟨k, hk⟩ : ∃ k, d+1 = k+k := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j+1, by omega⟩
  rcases hn with he' | he'
  · left
    rw [he'] at htn
    have hv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr htn
    have htone : (2 : ZMod t)^d = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv.symm
    have hsq : IsSquare (2 : ZMod t) := by
      refine ⟨2^k, ?_⟩
      rw [← pow_add, ← hk, pow_succ, htone, one_mul]
    have := (ZMod.exists_sq_eq_two_iff ht2).mp hsq
    omega
  · right
    have hnmd : ¬ t ∣ 2^d-1 := by
      intro hu
      have hv := Nat.le_of_dvd (show 0 < d by omega) (hprim d (by omega) hdN hu)
      omega
    rw [he', mul_comm 2 d, pow_mul, sq] at htn
    have hfac : 2^d * 2^d - 1 = (2^d-1)*(2^d+1) := by
      have hpow := Nat.one_le_pow d 2 (by decide)
      rw [Nat.sub_mul, one_mul, mul_add, mul_one]
      omega
    rw [hfac] at htn
    have htplus := (ht.dvd_mul.mp htn).resolve_left hnmd
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr htplus
    push_cast at hv
    have htneg : (2 : ZMod t)^d = -1 := eq_neg_of_add_eq_zero_left hv
    have hsq : IsSquare (-2 : ZMod t) := by
      refine ⟨2^k, ?_⟩
      rw [← pow_add, ← hk, pow_succ, htneg, neg_one_mul]
    have := (ZMod.exists_sq_eq_neg_two_iff ht2).mp hsq
    omega

open UniqueFactorizationMonoid

/-- At the radical and twice the radical, the two primitive witnesses
have complementary indices of different types modulo 12. -/
lemma complement_pair {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) :
    ∃ k l : ℕ, radical h*k ∣ h ∧ radical h*l ∣ h ∧ k%12 = 5 ∧ l%12 = 11 := by
  let d := radical h
  have hd : d ∣ h := radical_dvd_self
  have hbig : 1 < d := Nat.one_lt_radical_iff.mpr hh
  have hsf : Squarefree d := squarefree_radical
  have hod := ho.of_dvd_nat hd
  have h2 : Squarefree (2*d) := (Nat.squarefree_mul (Nat.coprime_two_left.mpr hod)).mpr
    ⟨Nat.prime_two.prime.irreducible.squarefree, hsf⟩
  obtain ⟨a, hda, hah, ha3, -, ha4⟩ :=
    primitive_index hh hq hs hd hbig hod (Or.inl rfl) hsf
  obtain ⟨b, hdb, hbh, hb3, -, hb4⟩ :=
    primitive_index hh hq hs hd hbig hod (Or.inr rfl) h2
  have ha4' : a%4 = 3 := by omega
  have hb4' : b%4 = 1 := by omega
  obtain ⟨k, hk⟩ := hah
  obtain ⟨l, hl⟩ := hbh
  have hkd : d*k ∣ h := hk.symm ▸ mul_dvd_mul hda (dvd_refl k)
  have hld : d*l ∣ h := hl.symm ▸ mul_dvd_mul hdb (dvd_refl l)
  have hq3 : ¬ 3 ∣ 4*h+1 := fun h =>
    (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.1).mp h; omega)
  have h3 : h % 3 = 1 := by have := no_three hs; omega
  have hk3 : k%3 = 2 := by
    rw [hk, Nat.mul_mod, ha3] at h3
    omega
  have hl3 : l%3 = 2 := by
    rw [hl, Nat.mul_mod, hb3] at h3
    omega
  have hm4 : (3*(k%4))%4 = l%4 := by
    calc
      _ = (a*k)%4 := by rw [Nat.mul_mod a k, ha4']
      _ = (b*l)%4 := by rw [← hk, ← hl]
      _ = _ := by rw [Nat.mul_mod b l, hb4', one_mul, Nat.mod_mod]
  have hlo := Nat.odd_iff.mp (ho.of_dvd_nat (show l ∣ h from hl.symm ▸ dvd_mul_left l b))
  have hh4 : k%4 = 1 ∧ l%4 = 3 ∨ l%4 = 1 ∧ k%4 = 3 := by
    have := Nat.mod_lt k (show 0 < 4 by decide)
    interval_cases hx : k%4 <;> omega
  have h5 (n : ℕ) (hn : n%3 = 2) (hm : n%4 = 1) : n%12 = 5 := by
    have he : n ≡ 5 [MOD 3*4] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 4)).mp ⟨hn, hm⟩
    exact he
  have h11 (n : ℕ) (hn : n%3 = 2) (hm : n%4 = 3) : n%12 = 11 := by
    have he : n ≡ 11 [MOD 3*4] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 4)).mp ⟨hn, hm⟩
    exact he
  rcases hh4 with h | h
  · exact ⟨k, l, hkd, hld, h5 _ hk3 h.1, h11 _ hl3 h.2⟩
  · exact ⟨l, k, hld, hkd, h5 _ hl3 h.1, h11 _ hk3 h.2⟩

lemma prime_outside {n c : ℕ} (hn : n ≠ 0) (hc : c*c%12 = 1)
    (hn1 : n%12 ≠ 1) (hnc : n%12 ≠ c) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%12 ≠ 1 ∧ p%12 ≠ c := by
  by_contra! he
  have hprod (L : List ℕ) (hL : ∀ p ∈ L, p%12 = 1 ∨ p%12 = c) :
      L.prod%12 = 1 ∨ L.prod%12 = c := by
    induction L with
    | nil => left; rfl
    | cons p L ih =>
      have hp := hL p (by simp)
      have ht := ih (fun t ht => hL t (by simp [ht]))
      rw [List.prod_cons, Nat.mul_mod]
      rcases hp with hp | hp <;> rcases ht with ht | ht <;> rw [hp, ht]
      · left; rfl
      · right; have := Nat.mod_lt L.prod (by decide : 0 < 12); rw [one_mul, Nat.mod_eq_of_lt (by omega)]
      · right; have := Nat.mod_lt p (by decide : 0 < 12); rw [mul_one, Nat.mod_eq_of_lt (by omega)]
      · exact Or.inl hc
  have ht := hprod n.primeFactorsList (by
    intro p hp
    exact or_iff_not_imp_left.mpr
      (he p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)))
  rw [Nat.prod_primeFactorsList hn] at ht
  exact hnc (ht.resolve_left hn1)

lemma prime_type {p h : ℕ} (ho : Odd h) (hs : Squarefree (2^(4*h)-1)) (hp : p.Prime)
    (hd : p ∣ h) (hne : p%12 ≠ 1) :
    7 ≤ p ∧ (p%12 = 5 ∨ p%12 = 7 ∨ p%12 = 11) := by
  have ho' := Nat.odd_iff.mp (ho.of_dvd_nat hd)
  have h3 : ¬ 3 ∣ p := fun h => no_three hs (h.trans hd)
  have h5 : p ≠ 5 := fun h => no_five hs (h ▸ hd)
  have hp2 := hp.two_le
  refine ⟨by omega, ?_⟩
  have hmod3 : p%12%3 = p%3 := Nat.mod_mod_of_dvd p (by decide)
  have hmod2 : p%12%2 = p%2 := Nat.mod_mod_of_dvd p (by decide)
  have := Nat.mod_lt p (show 0 < 12 by decide)
  interval_cases hx : p%12 <;> omega

lemma repeated_pair {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 7 ≤ r ∧ 7 ≤ s ∧ r^2*s^2 ∣ h ∧
      (r%12 = 5 ∨ r%12 = 7 ∨ r%12 = 11) ∧
      (s%12 = 5 ∨ s%12 = 7 ∨ s%12 = 11) ∧ r%12 ≠ s%12 := by
  obtain ⟨k, l, hkd, hld, hk, hl⟩ := complement_pair hh ho hq hs
  have hrepeat {n p : ℕ} (hd : radical h * n ∣ h) (hp : p.Prime) (hpn : p ∣ n) :
      p^2 ∣ h := by
    have hph := hpn.trans ((dvd_mul_left _ _).trans hd)
    have hpr := (dvd_radical_iff_of_irreducible hp.prime.irreducible (by omega : h ≠ 0)).mpr hph
    rw [sq]
    exact (mul_dvd_mul hpr hpn).trans hd
  obtain ⟨r, hr, hrk, hrn, -⟩ := prime_outside (by omega : k ≠ 0) (by decide : 1*1%12 = 1)
    (by omega) (by omega)
  have hr2 := hrepeat hkd hr hrk
  have hrt := prime_type ho hs hr ((dvd_pow_self r (by decide : 2 ≠ 0)).trans hr2) hrn
  have hrr : r%12*(r%12)%12 = 1 := by rcases hrt.2 with he | he | he <;> rw [he]
  obtain ⟨s, hs', hs2, hsn, hsr⟩ :
      ∃ s : ℕ, s.Prime ∧ s^2 ∣ h ∧ s%12 ≠ 1 ∧ s%12 ≠ r%12 := by
    by_cases he : r%12 = 5
    · obtain ⟨s, hsp, hsl, hsn, hsr⟩ :=
        prime_outside (by omega : l ≠ 0) hrr (by omega) (by omega)
      exact ⟨s, hsp, hrepeat hld hsp hsl, hsn, hsr⟩
    · obtain ⟨s, hsp, hsk, hsn, hsr⟩ :=
        prime_outside (by omega : k ≠ 0) hrr (by omega) (by omega)
      exact ⟨s, hsp, hrepeat hkd hsp hsk, hsn, hsr⟩
  have hst := prime_type ho hs hs' ((dvd_pow_self s (by decide : 2 ≠ 0)).trans hs2) hsn
  have hcop := (Nat.coprime_primes hr hs').mpr (show r ≠ s by rintro rfl; contradiction)
  exact ⟨r, s, hr, hs', hrt.1, hst.1,
    ((hcop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hr2 hs2,
    hrt.2, hst.2, hsr.symm⟩

lemma eight_dvd {h d v : ℕ} (ho : Odd h) (hq : InA334797 (4*h+1)) (hd : d ∣ h)
    (hv : v.Prime) (hw : v ∣ 2^d-1 ∨ v ∣ 2^d+1) (hv4 : v%4 ≠ 3) :
    8*h ∣ v-1 := by
  have h8 := mod_eight hv (ho.of_dvd_nat hd) hw
  have h1 := (compare ho hq hd hv hw).resolve_left (fun H => hv4 H.1)
  have hu : 8 ∣ v-1 := by omega
  obtain ⟨k, hk⟩ := h1.2
  have ht : 2 ∣ h*k := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
    rw [← mul_assoc, ← hk]
    exact hu
  have hk2 := (Nat.prime_two.dvd_mul.mp ht).resolve_left
    (fun hn => by obtain ⟨i,hi⟩ := ho; omega)
  obtain ⟨j, hj⟩ := hk2
  exact ⟨j, by rw [hk, hj]; ring⟩

lemma large_factor {h d : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1))
    (hd : d ∣ h) (hd1 : 1 < d) :
    ∃ v : ℕ, v.Prime ∧ v ∣ 2^d-1 ∧ v%3 = 2 ∧ 8*h ∣ v-1 ∧ 16*h < v := by
  let M := 2^d-1
  have hsm : Squarefree M := (hs.squarefree_of_dvd (parts_dvd hd)).of_mul_left
  obtain ⟨hm4, hm3, -⟩ := odd_parts hd1 (ho.of_dvd_nat hd)
  have hn : ¬3 ∣ M := by
    change ¬3 ∣ 2^d-1
    unfold Nat.ModEq at hm3
    omega
  have hA := (component_residue hh ho hq hs hd (Or.inl (dvd_refl M)) hn hm4 hsm).1
  have hres : (∏ p ∈ M.primeFactors with p % 4 = 3, p) % 3 = 2 :=
    (show (∏ p ∈ M.primeFactors with p % 4 = 3, p) ≡ 11 [MOD 12] from hA).of_dvd (by decide : 3 ∣ 12)
  let S := M.primeFactors.filter fun p => ¬ p%4 = 3
  have htotal : (∏ p ∈ M.primeFactors with p % 4 = 3, p) * (∏ p ∈ S, p) = M :=
    (prod_filter_mul_prod_filter_not M.primeFactors (fun p => p%4 = 3) id).trans
      (Nat.prod_primeFactors_of_squarefree hsm)
  obtain ⟨v, hv, hv3⟩ : ∃ p ∈ S, p%3 = 2 := by
    by_contra! hbad
    have hcong : ∀ p ∈ S, p ≡ 1 [MOD 3] := by
      intro p hp
      have hpn := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1
      have hpnd : ¬ 3 ∣ p := fun ht => hn (ht.trans hpn)
      have hp3 := hbad p hp
      unfold Nat.ModEq
      omega
    have hprod : (∏ p ∈ S, p) ≡ 1 [MOD 3] := by
      simpa using Nat.ModEq.prod (f := id) (g := fun _ => 1) hcong
    have he := hprod.mul_left ((∏ p ∈ M.primeFactors with p % 4 = 3, p))
    rw [htotal, mul_one] at he
    have hc : (∏ p ∈ M.primeFactors with p % 4 = 3, p) ≡ 1 [MOD 3] := he.symm.trans hm3
    exact (by decide : ¬(2:ℕ) = 1) (hres.symm.trans hc)
  obtain ⟨hv, hv4⟩ := mem_filter.mp hv
  obtain ⟨hvp, hvm, -⟩ := Nat.mem_primeFactors.mp hv
  have hv8 := eight_dvd ho hq hd hvp (Or.inl hvm) hv4
  refine ⟨v, hvp, hvm, hv3, hv8, ?_⟩
  have h3 := no_three hs
  have hq3 : ¬ 3 ∣ 4*h+1 := fun h =>
    (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.1).mp h; omega)
  obtain ⟨k, hk⟩ := hv8
  have hv2 := hvp.two_le
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> simp at hk <;> omega
  have := Nat.mul_le_mul_left (8*h) hk2
  omega

lemma many_factors {n : ℕ} (h4 : n ≡ 3 [MOD 4]) (hs : Squarefree n)
    (hnp : ¬ (∏ p ∈ n.primeFactors with p % 4 = 3, p).Prime) :
    3 ≤ (n.primeFactors.filter (fun p => p%4 = 3)).card := by
  let S := n.primeFactors.filter (fun p => p%4 = 3)
  let T := n.primeFactors.filter (fun p => ¬p%4 = 3)
  have hprod : (∏ p ∈ T, p) ≡ 1 [MOD 4] := by
    have hcong : ∀ p ∈ T, p ≡ 1 [MOD 4] := by
      intro p hp
      obtain ⟨hp, hp4⟩ := mem_filter.mp hp
      obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        unfold Nat.ModEq at h4
        omega
      have ho := hpp.mod_two_eq_one_iff_ne_two.mpr hp2
      unfold Nat.ModEq
      omega
    simpa using Nat.ModEq.prod (f := id) (g := fun _ => 1) hcong
  have htotal : (∏ p ∈ n.primeFactors with p % 4 = 3, p) * (∏ p ∈ T, p) = n :=
    (prod_filter_mul_prod_filter_not n.primeFactors (fun p => p%4 = 3) id).trans
      (Nat.prod_primeFactors_of_squarefree hs)
  have hm := hprod.mul_left ((∏ p ∈ n.primeFactors with p % 4 = 3, p))
  rw [htotal, mul_one] at hm
  have hA : (∏ p ∈ S, p) % 4 = 3 := hm.symm.trans h4
  change ¬ (∏ p ∈ S, p).Prime at hnp
  change 3 ≤ S.card
  by_contra! hlt
  interval_cases h : S.card
  · rw [card_eq_zero.mp h] at hA
    simp at hA
  · obtain ⟨p, hp⟩ := card_eq_one.mp h
    have hpm : p ∈ S := hp.symm ▸ mem_singleton_self p
    rw [hp, prod_singleton] at hnp
    exact hnp (Nat.mem_primeFactors.mp (mem_filter.mp hpm).1).1
  · obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp h
    have hpm : p ∈ S := by rw [he]; simp
    have hqm : q ∈ S := by rw [he]; simp
    have hp := (mem_filter.mp hpm).2
    have hq := (mem_filter.mp hqm).2
    rw [he, prod_insert (by simp [hpq]), prod_singleton, Nat.mul_mod, hp, hq] at hA
    exact (by decide : ¬(3*3%4:ℕ) = 3) hA

lemma two_witnesses {h d : ℕ} (hh : 1 < h) (ho : Odd h)
    (hs : Squarefree (2^(4*h)-1)) (hd : d ∣ h) (hd1 : 1 < d) (hf : Squarefree d)
    (T : Finset ℕ)
    (hT : ∀ t : ℕ, t.Prime → t % 4 = 3 → t ≠ 3 → t ∣ 2^(2*d)-1 →
      (∀ j ∈ h.divisors, t ∣ 2^(2*j)-1 → d ∣ j) → t ∈ T) :
    2 ≤ T.card := by
  have hod := ho.of_dvd_nat hd
  have h2 : Squarefree (2*d) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr hod)).mpr
      ⟨Nat.prime_two.prime.irreducible.squarefree, hf⟩
  have he (j : ℕ) (hj : j ∣ h) : 2*j ∣ 4*h :=
    (Nat.mul_dvd_mul_left 2 hj).trans ⟨2, by ring⟩
  obtain ⟨t, ht, ht4, htd, htmin⟩ := primitive_three hd1 hf (by omega)
    (hd.trans (dvd_mul_left h 4)) hs
  obtain ⟨s, hs', hs4, hsd, hsmin⟩ := primitive_three (by omega) h2 (by omega) (he d hd) hs
  have htm (j : ℕ) (hj : j ∣ h) (hj1 : 0 < j) (h : t ∣ 2^(2*j)-1) : d ∣ j :=
    (Nat.coprime_two_right.mpr hod).dvd_of_dvd_mul_left (htmin (2*j) (by omega) (he _ hj) h)
  have hsm (j : ℕ) (hj : j ∣ h) (hj1 : 0 < j) (h : s ∣ 2^(2*j)-1) : d ∣ j :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hsmin (2*j) (by omega) (he _ hj) h)
  have ht3 : t ≠ 3 := by
    rintro rfl
    exact hd1.not_ge (Nat.le_of_dvd (by decide) (htm 1 (one_dvd _) (by decide) (by decide)))
  have hs3 : s ≠ 3 := by
    rintro rfl
    exact hd1.not_ge (Nat.le_of_dvd (by decide) (hsm 1 (one_dvd _) (by decide) (by decide)))
  have hne : t ≠ s := by
    rintro rfl
    have := Nat.le_of_dvd (show 0 < d by omega)
      (hsmin d (by omega) (hd.trans (dvd_mul_left h 4)) htd)
    omega
  have hmemt := hT t ht ht4 ht3
    (htd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left d 2)))
    (fun j hj => htm j (Nat.dvd_of_mem_divisors hj) (Nat.pos_of_mem_divisors hj))
  have hmems := hT s hs' hs4 hs3 hsd
    (fun j hj => hsm j (Nat.dvd_of_mem_divisors hj) (Nat.pos_of_mem_divisors hj))
  simpa [hne] using card_le_card (show ({t, s} : Finset ℕ) ⊆ T by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hmemt hmems)

lemma four_witnesses {h d : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) (hd : d ∣ h) (hp : d.Prime)
    (T : Finset ℕ)
    (hT : ∀ t : ℕ, t.Prime → t % 4 = 3 → t ≠ 3 → t ∣ 2^(2*d)-1 →
      (∀ j ∈ h.divisors, t ∣ 2^(2*j)-1 → d ∣ j) → t ∈ T) :
    4 ≤ T.card := by
  let M := 2^d-1
  let P := (2^d+1)/3
  let A := M.primeFactors.filter (fun t => t % 4 = 3)
  let B := P.primeFactors.filter (fun t => t % 4 = 3)
  have hd1 := hp.one_lt
  obtain ⟨hm4, hm3, hpe, hp4⟩ := odd_parts hd1 (ho.of_dvd_nat hd)
  have hpn : P ∣ 2^d+1 := ⟨3, by rw [mul_comm]; exact hpe.symm⟩
  have hsmp := hs.squarefree_of_dvd (parts_dvd hd)
  have hsp := hsmp.of_mul_right.squarefree_of_dvd hpn
  have hmn3 : ¬ 3 ∣ M := by dsimp [M]; unfold Nat.ModEq at hm3; omega
  have hpn3 : ¬ 3 ∣ P := by
    intro hbad
    have h9 := Nat.mul_dvd_mul (dvd_refl 3) hbad
    rw [show 3 * P = 2^d+1 from hpe] at h9
    exact Nat.squarefree_iff_prime_squarefree.mp hsmp.of_mul_right 3 Nat.prime_three h9
  have hdiff : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro t hta htb
    obtain ⟨ht, htm, -⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hta).1
    have htp := (Nat.mem_primeFactors.mp (mem_filter.mp htb).1).2.1.trans hpn
    exact Nat.squarefree_iff_prime_squarefree.mp hsmp t ht (Nat.mul_dvd_mul htm htp)
  have hAB : A ∪ B ⊆ T := by
    intro t ht
    obtain ⟨htp, ht4, ht3, htd⟩ : t.Prime ∧ t%4 = 3 ∧ t ≠ 3 ∧ t ∣ 2^(2*d)-1 := by
      have hmul : (2^d-1)*(2^d+1) = 2^(2*d)-1 := by
        have hv := Nat.one_le_pow d 2 (by decide)
        rw [mul_comm 2 d, pow_mul, sq, Nat.sub_mul, one_mul, mul_add, mul_one]
        omega
      rw [← hmul]
      rcases mem_union.mp ht with ha | hb
      · obtain ⟨hm, ht4⟩ := mem_filter.mp ha
        obtain ⟨hp, htm, -⟩ := Nat.mem_primeFactors.mp hm
        exact ⟨hp, ht4, fun he => hmn3 (he ▸ htm), dvd_mul_of_dvd_left htm _⟩
      · obtain ⟨hm, ht4⟩ := mem_filter.mp hb
        obtain ⟨hp, htp, -⟩ := Nat.mem_primeFactors.mp hm
        exact ⟨hp, ht4, fun he => hpn3 (he ▸ htp), dvd_mul_of_dvd_right (htp.trans hpn) _⟩
    apply hT t htp ht4 ht3 htd
    intro j _ htj
    by_contra hnd
    have hg := Nat.dvd_gcd htd htj
    rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left,
      (hp.coprime_iff_not_dvd.mpr hnd).gcd_eq_one] at hg
    exact ht3 ((Nat.prime_dvd_prime_iff_eq htp Nat.prime_three).mp hg)
  obtain ⟨x, hx, hxm, hx4⟩ := prime_three_four hm4
  obtain ⟨y, hy, hyp, hy4⟩ := prime_three_four hp4
  have hA : 0 < A.card := card_pos.mpr
    ⟨x, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hx, hxm, hsmp.of_mul_left.ne_zero⟩, hx4⟩⟩
  have hB : 0 < B.card := card_pos.mpr
    ⟨y, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hy, hyp, hsp.ne_zero⟩, hy4⟩⟩
  have hle := card_le_card hAB
  rw [card_union_of_disjoint hdiff] at hle
  rcases (obstruction hh ho hq hs hd hd1).2 with h | h
  · have hA3 : 3 ≤ A.card := many_factors hm4 hsmp.of_mul_left h
    omega
  · have hB3 : 3 ≤ B.card := many_factors hp4 hsp h
    omega

/-- Partition the witnesses by the least d with t dividing 2^(2d) − 1.
Every nontrivial squarefree d dividing h contributes two witnesses.
For prime d there are at least two more. -/
lemma witness_count {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) :
    2*(2^h.primeFactors.card-1 + h.primeFactors.card) ≤
      (h.divisors.filter (fun u => u % 3 = 2)).card := by
  classical
  let D := (radical h).divisors.erase 1
  let T := fun d : ℕ => ((2:ℕ)^(2*d)-1).primeFactors.filter fun t =>
    t % 4 = 3 ∧ t ≠ 3 ∧ ∀ j ∈ h.divisors, t ∣ 2^(2*j)-1 → d ∣ j
  have hr : radical h ∣ h := radical_dvd_self
  have hsf : Squarefree (radical h) := squarefree_radical
  have hrad : radical h ≠ 0 := hsf.ne_zero
  have hmem (d : ℕ) (hd : d ∈ D) : 1 < d ∧ d ∣ h ∧ Squarefree d := by
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have hv := Nat.dvd_of_mem_divisors hd
    exact ⟨by have := Nat.pos_of_mem_divisors hd; omega, hv.trans hr, hsf.squarefree_of_dvd hv⟩
  have ht (d : ℕ) (hd : d ∈ D) :
      2 + (if d ∈ h.primeFactors then 2 else 0) ≤ (T d).card := by
    obtain ⟨hd1,hdh,hfd⟩ := hmem d hd
    have hT : ∀ t : ℕ, t.Prime → t % 4 = 3 → t ≠ 3 → t ∣ 2^(2*d)-1 →
        (∀ j ∈ h.divisors, t ∣ 2^(2*j)-1 → d ∣ j) → t ∈ T d := by
      intro t hp ht4 ht3 htd hm
      have hpos : 1 < (2:ℕ)^(2*d) := one_lt_pow₀ (by decide) (by omega)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, htd, by omega⟩, ht4, ht3, hm⟩
    split
    · rename_i hprime
      exact four_witnesses hh ho hq hs hdh (Nat.prime_of_mem_primeFactors hprime) _ hT
    · exact two_witnesses hh ho hs hdh hd1 hfd _ hT
  have hdisj : (D : Set ℕ).PairwiseDisjoint T := by
    intro d hd e he hne
    refine disjoint_left.mpr ?_
    intro t htd hte
    obtain ⟨hpd, -, -, hmind⟩ := mem_filter.mp htd
    obtain ⟨hpe, -, -, hmine⟩ := mem_filter.mp hte
    have hmd := Nat.mem_divisors.mpr ⟨(hmem d hd).2.1, by omega⟩
    have hme := Nat.mem_divisors.mpr ⟨(hmem e he).2.1, by omega⟩
    exact hne (dvd_antisymm
      (hmind e hme (Nat.mem_primeFactors.mp hpe).2.1)
      (hmine d hmd (Nat.mem_primeFactors.mp hpd).2.1))
  have htotal := sum_le_sum ht
  rw [← card_biUnion hdisj, sum_add_distrib, ← sum_filter] at htotal
  have hpD : (D.filter (fun d => d ∈ h.primeFactors)) = h.primeFactors := by
    ext d
    simp only [mem_filter, and_iff_right_iff_imp]
    intro hd
    rw [← Nat.primeFactors_radical] at hd
    obtain ⟨hp, hpd, hn⟩ := Nat.mem_primeFactors.mp hd
    exact mem_erase.mpr ⟨hp.ne_one, Nat.mem_divisors.mpr ⟨hpd, hn⟩⟩
  have hcard : D.card = 2^h.primeFactors.card - 1 := by
    dsimp [D]
    rw [card_erase_of_mem (Nat.one_mem_divisors.mpr hrad), Nat.card_divisors hrad]
    have heq (p : ℕ) (hp : p ∈ (radical h).primeFactors) :
        (radical h).factorization p + 1 = 2 := by
      obtain ⟨hpr,hpd,-⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hsf hpr hpd]
    rw [prod_congr rfl heq, prod_const, Nat.primeFactors_radical]
  rw [hpD, sum_const, sum_const, hcard, smul_eq_mul, smul_eq_mul] at htotal
  have hinfo (t : ℕ) (ht : t ∈ D.biUnion T) : t % 4 = 3 ∧ t/2 ∣ h ∧ t/2 % 3 = 2 := by
    obtain ⟨d,hd,ht⟩ := mem_biUnion.mp ht
    obtain ⟨ht,ht4,ht3,-⟩ := mem_filter.mp ht
    obtain ⟨hp,hpt,-⟩ := Nat.mem_primeFactors.mp ht
    have hd' : 2*d ∣ 4*h := (Nat.mul_dvd_mul_left 2 (hmem d hd).2.1).trans ⟨2, by ring⟩
    have hfull := hpt.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd')
    have he := hq.2 t hp (by simpa using hfull)
    rw [Nat.add_sub_cancel] at he
    have hsmall := he.resolve_right (fun H => by have := (dvd_mul_right 4 h).trans H; omega)
    have h12 := (small_info hh hq hs hp ht3 ht4 hsmall).1
    exact ⟨ht4, half_divides ht4 hsmall, by omega⟩
  refine le_trans (b := (D.biUnion T).card) (by omega) ?_
  apply card_le_card_of_injOn (fun t : ℕ => t/2)
  · intro t ht
    obtain ⟨-,hd,h3⟩ := hinfo t ht
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, h3⟩
  · intro t ht s hs he
    have ht4 := (hinfo t ht).1
    have hs4 := (hinfo s hs).1
    change t/2 = s/2 at he
    omega

lemma sign_mul {m n : ℕ} (hm : ¬ 3 ∣ m) (hn : ¬ 3 ∣ n) :
    (if m*n%3 = 2 then (-1:ℤ) else 1) =
    (if m%3 = 2 then (-1:ℤ) else 1) * (if n%3 = 2 then (-1:ℤ) else 1) := by
  rw [Nat.mul_mod]
  rcases (show m%3 = 1 ∨ m%3 = 2 by omega) with h | h <;>
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with k | k <;> rw [h, k] <;> decide

open scoped Pointwise in
lemma sum_sign_mul {m n : ℕ} (hc : m.Coprime n) (hm : ¬ 3 ∣ m) (hn : ¬ 3 ∣ n) :
    (∑ d ∈ (m*n).divisors, if d%3 = 2 then (-1:ℤ) else 1) =
    (∑ d ∈ m.divisors, if d%3 = 2 then (-1:ℤ) else 1) *
    (∑ d ∈ n.divisors, if d%3 = 2 then (-1:ℤ) else 1) := by
  rw [Nat.divisors_mul, mul_def, sum_image hc.mul_injOn_divisors, sum_product, sum_mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact sign_mul (fun h => hm (h.trans (Nat.dvd_of_mem_divisors hi)))
    (fun h => hn (h.trans (Nat.dvd_of_mem_divisors hj)))

lemma sum_sign_power {p : ℕ} (hp : p.Prime) (hp3 : ¬ 3 ∣ p) (a : ℕ) :
    (∑ d ∈ (p^a).divisors, if d%3 = 2 then (-1:ℤ) else 1) =
    ∑ j ∈ range (a+1), (if p%3 = 2 then (-1:ℤ) else 1)^j := by
  rw [Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  clear hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, sign_mul (fun h => hp3 (Nat.prime_three.dvd_of_dvd_pow h)) hp3, ih]

lemma sum_sign_nonneg {h : ℕ} (hn : ¬ 3 ∣ h) :
    0 ≤ ∑ d ∈ h.divisors, if d%3 = 2 then (-1:ℤ) else 1 := by
  induction h using Nat.recOnPrimeCoprime with
  | zero => exact (hn (dvd_zero _)).elim
  | prime_pow p a hp =>
    by_cases h : a = 0
    · simp [h]
    have hp3 : ¬3 ∣ p := fun hd => hn (hd.trans (dvd_pow_self _ h))
    rw [sum_sign_power hp hp3]
    split
    · suffices hx : ∀ n : ℕ, 0 ≤ ∑ j ∈ range n, (-1:ℤ)^j by exact hx (a+1)
      intro n
      induction n using Nat.twoStepInduction with
      | zero => simp
      | one => simp
      | more n ih _ =>
        rw [sum_range_succ, sum_range_succ, pow_succ]
        linarith
    · simp
      omega
  | coprime a b _ _ hab ha hb =>
    have hna : ¬3 ∣ a := fun hd => hn (dvd_mul_of_dvd_left hd _)
    have hnb : ¬3 ∣ b := fun hd => hn (dvd_mul_of_dvd_right hd _)
    rw [sum_sign_mul hab hna hnb]
    exact mul_nonneg (ha hna) (hb hnb)

lemma sum_sign_card (h : ℕ) :
    (∑ d ∈ h.divisors, if d%3 = 2 then (-1:ℤ) else 1) =
      (h.divisors.card : ℤ) - 2*(h.divisors.filter (fun d => d%3 = 2)).card := by
  have he : ∀ d : ℕ, (if d%3 = 2 then (-1:ℤ) else 1) =
      1 - 2 * (if d%3 = 2 then 1 else 0) := by
    intro d
    split <;> norm_num
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const]
  simp

lemma divisor_bound {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) :
    4*(2^h.primeFactors.card-1 + h.primeFactors.card) ≤ h.divisors.card := by
  have hc := witness_count hh ho hq hs
  have hp := sum_sign_nonneg (no_three hs)
  rw [sum_sign_card] at hp
  omega

lemma count_excess {S : Finset ℕ} (e : ℕ → ℕ) :
    (∏ p ∈ S, (e p + 2))*2^(∑ p ∈ S, e p) ≤
    2^S.card * 3^(∑ p ∈ S, e p) := by
  have hterm (n : ℕ) : (n+2)*2^n ≤ 2*3^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, pow_succ]
      nlinarith [Nat.zero_le (n * 2^n)]
  have ht := prod_le_prod' (s := S) (f := fun p => (e p + 2)*2^(e p))
    (g := fun p => 2*3^(e p)) (fun p _ => hterm (e p))
  simpa only [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum] using ht

lemma sign_three_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h3 : (p^3*q^4)%3 = 1) :
    0 < ∑ d ∈ (p^3*q^4).divisors, if d%3 = 2 then (-1:ℤ) else 1 := by
  have hc := (((Nat.coprime_primes hp hq).mpr hne).pow_left 3).pow_right 4
  have hpm : p%3 = 1 ∧ (q%3 = 1 ∨ q%3 = 2) := by
    rw [Nat.mul_mod, Nat.pow_mod p, Nat.pow_mod q] at h3
    have hm : p%3 < 3 := Nat.mod_lt _ (by decide)
    have hn : q%3 < 3 := Nat.mod_lt _ (by decide)
    have tab : ∀ x y : Fin 3, (x.val^3 % 3 * (y.val^4 % 3)) % 3 = 1 →
        x.val = 1 ∧ (y.val = 1 ∨ y.val = 2) := by decide
    exact tab ⟨p%3, hm⟩ ⟨q%3, hn⟩ h3
  have hnp : ¬ 3 ∣ p := by omega
  have hnq : ¬ 3 ∣ q := by omega
  rw [sum_sign_mul hc (fun h => hnp (Nat.prime_three.dvd_of_dvd_pow h))
        (fun h => hnq (Nat.prime_three.dvd_of_dvd_pow h)),
    sum_sign_power hp hnp, sum_sign_power hq hnq, hpm.1]
  rcases hpm.2 with h | h <;> rw [h] <;> decide

/-- The divisor bound forces at least eight primes counted with multiplicity.
With seven factors only the exponents 3 and 4 could attain the bound,
and the sum of signs modulo 3 rules out equality in that case. -/
lemma factor_count {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) :
    8 ≤ ∑ p ∈ h.primeFactors, h.factorization p := by
  let S := h.primeFactors
  let e (p : ℕ) := h.factorization p - 1
  have hS : 2 ≤ S.card := by
    obtain ⟨p, q, hp, hq, -, -, hd, -, -, hne⟩ := repeated_pair hh ho hq hs
    have hpd := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
      ((dvd_mul_right (p^2) (q^2)).trans hd)
    have hqd := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
      ((dvd_mul_left (q^2) (p^2)).trans hd)
    have hneq : p ≠ q := by rintro rfl; contradiction
    have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
    have hqS : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
    simpa [hneq] using card_le_card (show ({p, q} : Finset ℕ) ⊆ S by
      simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hpS hqS)
  have he (p : ℕ) (hp : p ∈ S) : h.factorization p = e p + 1 := by
    obtain ⟨hpr, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    have := hpr.factorization_pos_of_dvd hn hd
    dsimp [e]
    omega
  have hc := divisor_bound hh ho hq hs
  change 4*(2^S.card-1 + S.card) ≤ h.divisors.card at hc
  have hprod : h.divisors.card = ∏ p ∈ S, (e p + 2) := by
    rw [Nat.card_divisors (by omega)]
    apply prod_congr rfl
    intro p hp
    rw [he p hp]
  have hsum : (∑ p ∈ S, h.factorization p) = (∑ p ∈ S, e p) + S.card := by
    rw [sum_congr rfl he, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  change 8 ≤ ∑ p ∈ S, h.factorization p
  rw [hsum]
  by_contra! hlt
  by_cases h4 : 4 ≤ S.card
  · have ht := count_excess (S := S) e
    rw [← hprod] at ht
    have hn := (show ∀ n : Fin 4, (3:ℕ)^n.val < 4*2^n.val by decide)
      ⟨∑ p ∈ S, e p, by omega⟩
    change 3^(∑ p ∈ S, e p) < 4*2^(∑ p ∈ S, e p) at hn
    have hg := Nat.mul_lt_mul_of_pos_left hn (show 0 < 2^S.card by positivity)
    have hu : h.divisors.card < 4*2^S.card := by
      have hlt' := lt_of_le_of_lt ht hg
      rw [← mul_assoc, mul_comm (2^S.card) 4] at hlt'
      exact Nat.lt_of_mul_lt_mul_right hlt'
    omega
  by_cases h3 : S.card = 3
  · obtain ⟨p,q,r,hpq,hpr,hqr,hsp⟩ := card_eq_three.mp h3
    rw [h3, hprod, hsp] at hc
    rw [h3, hsp] at hlt
    simp only [prod_insert, sum_insert, mem_insert, mem_singleton, not_false_eq_true,
      hpq, hpr, hqr, or_self, prod_singleton, sum_singleton] at hlt hc
    have tab : ∀ i j k : Fin 5, i.val+j.val+k.val ≤ 4 →
        (i.val+2)*(j.val+2)*(k.val+2) < 40 := by decide +kernel
    have hu := tab ⟨e p, by omega⟩ ⟨e q, by omega⟩ ⟨e r, by omega⟩ (by dsimp; omega)
    dsimp at hu
    rw [mul_assoc] at hu
    omega
  have h2 : S.card = 2 := by omega
  obtain ⟨p,q,hpq,hsp⟩ := card_eq_two.mp h2
  have hpm : p ∈ S := by rw [hsp]; simp
  have hqm : q ∈ S := by rw [hsp]; simp
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq' := Nat.prime_of_mem_primeFactors hqm
  rw [h2, hprod, hsp] at hc
  rw [h2, hsp] at hlt
  simp only [prod_insert, sum_insert, mem_singleton, hpq, not_false_eq_true,
    prod_singleton, sum_singleton] at hlt hc
  have tab : ∀ i j : Fin 6, i.val+j.val ≤ 5 → 20 ≤ (i.val+2)*(j.val+2) →
      (i.val+2)*(j.val+2) = 20 ∧
      ((i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2)) := by decide
  obtain ⟨heq, hor⟩ := tab ⟨e p, by omega⟩ ⟨e q, by omega⟩ (by dsimp; omega) hc
  dsimp at heq hor
  have h20 : h.divisors.card = 20 := by
    rw [hprod, hsp, prod_insert (by simp [hpq]), prod_singleton, heq]
  have h3n := no_three hs
  have hq3 : ¬3 ∣ 4*h+1 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.1).mp hd
    omega
  have hh3 : h%3 = 1 := by omega
  have hf : h = p^(e p+1) * q^(e q+1) := by
    have hx := Nat.prod_primeFactors_pow_factorization (by omega : h ≠ 0)
    change h = ∏ p ∈ S, p^h.factorization p at hx
    rw [hsp, prod_insert (by simp [hpq]), prod_singleton, he p hpm, he q hqm] at hx
    exact hx
  have hpos : 0 < ∑ d ∈ h.divisors, if d%3 = 2 then (-1:ℤ) else 1 := by
    rcases hor with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi, hj] at hf
      rw [hf] at hh3 ⊢
      exact sign_three_four hp hq' hpq hh3
    · rw [hi, hj, mul_comm] at hf
      rw [hf] at hh3 ⊢
      exact sign_three_four hq' hp hpq.symm hh3
  have hw := witness_count hh ho hq hs
  change 2*(2^S.card-1 + S.card) ≤ _ at hw
  rw [h2] at hw
  rw [sum_sign_card, h20] at hpos
  omega

lemma min_power_bound {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) :
    h.minFac^8 ≤ h := by
  calc
    _ ≤ h.minFac^(∑ p ∈ h.primeFactors, h.factorization p) :=
      Nat.pow_le_pow_right (Nat.minFac_pos _) (factor_count hh ho hq hs)
    _ = ∏ p ∈ h.primeFactors, h.minFac^h.factorization p :=
      (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ h.primeFactors, p^h.factorization p := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨hpp, hd, -⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hpp.two_le hd) _
    _ = h := (Nat.prod_primeFactors_pow_factorization (by omega)).symm

/-- Every prime divisor of N has the form 2rj + 1, so the finite
primality check only needs to test this progression up to the square root. -/
lemma test_prime {r N k : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hn : 1 < N)
    (hc : N.Coprime 30) (hd : N ∣ 2^(4*r)-1) (hbig : N < (2*r*k+1)^2)
    (hno : ∀ i : Fin k, ¬ (2*r*(i.val+1)+1) ∣ N) : N.Prime := by
  by_contra hnp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ≠ 2 := by
    intro he
    have hdiv := Nat.dvd_gcd (show 2 ∣ N from he ▸ hpN) (by decide : 2 ∣ 30)
    rw [hc.gcd_eq_one] at hdiv
    contradiction
  have hpar : Odd p := hp.odd_of_ne_two hp2
  have hflt := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hpar)
  rw [Nat.totient_prime hp] at hflt
  have hpp := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hflt.symm
  have hdvd : r ∣ p-1 := by
    by_contra h
    have hcop := (hr.coprime_iff_not_dvd.mpr h).symm
    have hg := hcop.coprime_dvd_left (Nat.gcd_dvd_right (4*r) (p-1))
    have hg4 := hg.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (4*r) (p-1))
    have hpf := Nat.dvd_gcd (hpN.trans hd) hpp
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hpf
    have hp30 := (hpf.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hg4)).trans
      (by decide : 2^4-1 ∣ 30)
    have h1 := Nat.dvd_gcd hpN hp30
    rw [hc.gcd_eq_one] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  have he : 2*r ∣ p-1 :=
    (Nat.coprime_two_left.mpr (hr.odd_of_ne_two hr2)).mul_dvd_of_dvd_of_dvd
      (by obtain ⟨j,hj⟩ := hpar; omega) hdvd
  obtain ⟨j, hj⟩ := he
  have hpos : 0 < j := by
    have := hp.two_le
    by_contra! he
    rw [show j = 0 by omega, mul_zero] at hj
    omega
  have hle : j < k := by
    by_contra! hk
    have hsmall : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
    have he' := Nat.mul_le_mul_left (2*r) hk
    exact (Nat.pow_le_pow_left (show 2*r*k+1 ≤ p by have := hp.two_le; omega) 2).not_gt
      (lt_of_le_of_lt hsmall hbig)
  apply hno ⟨j-1, by omega⟩
  change 2*r*(j-1+1)+1 ∣ N
  rw [Nat.sub_add_cancel hpos, ← hj, Nat.sub_add_cancel hp.one_le]
  exact hpN

/- For each small prime exponent r the row (r, p, b, k) exhibits a prime p
dividing 2^(4r)-1. Its predecessor is below 4r⁸ and has a divisor b that
cannot divide 4h if r is the least prime of h. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma certificates_7 {r : ℕ} (hr : r.Prime) (hl : 7 ≤ r) (hu : r < 1009) :
    ∃ p b : ℕ, p.Prime ∧ p ∣ 2^(4*r)-1 ∧ p-1 < 4*r^8 ∧ b ∣ p-1 ∧
      (b = 8 ∨ (1 < b ∧ b < r ∧ b % 2 = 1)) := by
  let table : List (ℕ × ℕ × ℕ × ℕ) := [
    (7, 43, 3, 1), (11, 89, 8, 1), (13, 157, 3, 1), (17, 137, 8, 1),
    (19, 229, 3, 1), (23, 277, 3, 1), (29, 233, 8, 1), (31, 5581, 3, 2),
    (37, 223, 3, 1), (41, 10169, 8, 2), (43, 431, 5, 1), (47, 283, 3, 1),
    (53, 6361, 8, 1), (59, 1181, 5, 1), (61, 733, 3, 1), (67, 7327657, 8, 21),
    (71, 569, 8, 1), (73, 439, 3, 1), (79, 2687, 17, 1), (83, 499, 3, 1),
    (89, 1069, 3, 1), (97, 971, 5, 1), (101, 809, 8, 1), (103, 41201, 8, 1),
    (107, 643, 3, 1), (109, 5669, 13, 1), (113, 3391, 3, 1), (127, 18797, 37, 1),
    (131, 1049, 8, 1), (137, 1097, 8, 1), (139, 1408349, 17, 5), (149, 1193, 8, 1),
    (151, 18121, 8, 1), (157, 15073, 8, 1), (163, 9781, 3, 1), (167, 2349023, 13, 5),
    (173, 4153, 8, 1), (179, 1433, 8, 1), (181, 1811, 5, 1), (191, 3821, 5, 1),
    (193, 3089, 8, 1), (197, 4729, 8, 1), (199, 164504919713, 8, 1020), (211, 4643, 11, 1),
    (223, 11597, 13, 1), (227, 5449, 8, 1), (229, 2749, 3, 1), (233, 1399, 3, 1),
    (239, 1913, 8, 1), (241, 2411, 5, 1), (251, 5021, 5, 1), (257, 22988734297, 8, 295),
    (263, 1579, 3, 1), (269, 2153, 8, 1), (271, 1627, 3, 1), (277, 232681, 8, 1),
    (281, 3373, 3, 1), (283, 1699, 3, 1), (293, 5861, 5, 1), (307, 7369, 8, 1),
    (311, 6221, 5, 1), (313, 42569, 8, 1), (317, 9511, 3, 1), (331, 5297, 8, 1),
    (337, 5393, 8, 1), (347, 2777, 8, 1), (349, 8377, 8, 1), (353, 931921, 8, 2),
    (359, 585889, 8, 2), (367, 2203, 3, 1), (373, 60427, 3, 1), (379, 4549, 3, 1),
    (383, 4597, 3, 1), (389, 17117, 11, 1), (397, 2383, 3, 1), (401, 3209, 8, 1),
    (409, 4909, 3, 1), (419, 5867, 7, 1), (421, 4211, 5, 1), (431, 3449, 8, 1),
    (433, 5197, 3, 1), (439, 695377, 8, 1), (443, 48731, 5, 1), (449, 3593, 8, 1),
    (457, 71293, 3, 1), (461, 2767, 3, 1), (463, 11113, 8, 1), (467, 252181, 3, 1),
    (479, 3833, 8, 1), (487, 4871, 5, 1), (491, 3929, 8, 1), (499, 20959, 3, 1),
    (503, 6037, 3, 1), (509, 4073, 8, 1), (521, 16673, 8, 1), (523, 8369, 8, 1),
    (541, 86561, 8, 1), (547, 5471, 5, 1), (557, 3343, 3, 1), (563, 51797, 23, 1),
    (569, 10243, 3, 1), (571, 5711, 5, 1), (577, 3463, 3, 1), (587, 35221, 3, 1),
    (593, 104369, 8, 1), (599, 4793, 8, 1), (601, 3607, 3, 1), (607, 115331, 5, 1),
    (613, 17458241, 8, 4), (617, 4937, 8, 1), (619, 103993, 8, 1), (631, 328121, 8, 1),
    (641, 32051, 5, 1), (643, 3189281, 8, 2), (647, 854041, 8, 1), (653, 78557207, 7, 7),
    (659, 5273, 8, 1), (661, 206233, 8, 1), (673, 26921, 8, 1), (677, 5417, 8, 1),
    (683, 1676083, 3, 1), (691, 11057, 8, 1), (701, 796337, 8, 1), (709, 340321, 8, 1),
    (719, 8629, 3, 1), (727, 11633, 8, 1), (733, 627449, 8, 1), (739, 523213, 3, 1),
    (743, 22291, 3, 1), (751, 9013, 3, 1), (757, 9815263, 3, 3), (761, 4567, 3, 1),
    (769, 36913, 8, 1), (773, 9277, 3, 1), (787, 47221, 3, 1), (797, 875107, 3, 1),
    (809, 6473, 8, 1), (811, 326023, 3, 1), (821, 6569, 8, 1), (823, 19753, 8, 1),
    (827, 36389, 11, 1), (829, 72953, 8, 1), (839, 26849, 8, 1), (853, 2465171, 5, 1),
    (857, 6857, 8, 1), (859, 41233, 8, 1), (863, 62137, 8, 1), (877, 29819, 17, 1),
    (881, 22907, 13, 1), (883, 8831, 5, 1), (887, 5323, 3, 1), (907, 1170031, 3, 1),
    (911, 29153, 8, 1), (919, 169097, 8, 1), (929, 7433, 8, 1), (937, 28111, 3, 1),
    (941, 7529, 8, 1), (947, 7577, 8, 1), (953, 343081, 8, 1), (967, 23209, 8, 1),
    (971, 19421, 5, 1), (977, 7817, 8, 1), (983, 880060241, 8, 16), (991, 27749, 7, 1),
    (997, 23929, 8, 1)]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
  have hkeys : ((List.range 1009).filter fun j =>
      decide (7 ≤ j ∧ ∀ p ∈ small, 2 ≤ p → p < j → ¬ p ∣ j)) =
      table.map Prod.fst := by decide +kernel
  have hm : r ∈ table.map Prod.fst := by
    rw [← hkeys]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true
      ⟨hl, fun p _ => (Nat.prime_def_lt'.mp hr).2 p⟩⟩
  have ht : ∀ z ∈ table,
      let r := z.1
      let p := z.2.1
      let b := z.2.2.1
      let k := z.2.2.2
      1 < p ∧ p.Coprime 30 ∧ p ∣ 2^(4*r)-1 ∧ p < (2*r*k+1)^2 ∧
      (∀ i : Fin k, ¬ (2*r*(i.val+1)+1) ∣ p) ∧ p-1 < 4*r^8 ∧ b ∣ p-1 ∧
      (b = 8 ∨ (1 < b ∧ b < r ∧ b % 2 = 1)) := by decide +kernel
  obtain ⟨⟨j,p,b,k⟩,hz,he⟩ := List.mem_map.mp hm
  change j = r at he
  subst j
  obtain ⟨hp,hc,hd,hk,hno,hs⟩ := ht (r,p,b,k) hz
  exact ⟨p, b, test_prime hr (by omega) hp hc hd hk hno, hd, hs⟩

lemma min_prime_bound {h : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1)) :
    1009 ≤ h.minFac := by
  let r := h.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrh : r ∣ h := Nat.minFac_dvd h
  have hr7 : 7 ≤ r := by
    have h2 := hr.two_le
    have h3 : r ≠ 3 := fun he => no_three hs (he ▸ hrh)
    have h5 : r ≠ 5 := fun he => no_five hs (he ▸ hrh)
    have hor := Nat.odd_iff.mp (ho.of_dvd_nat hrh)
    omega
  have hr8 : r^8 ≤ h := min_power_bound hh ho hq hs
  change 1009 ≤ r
  by_contra! hlt
  obtain ⟨p, b, hp, hpd, hpb, hb, hbor⟩ := certificates_7 hr hr7 hlt
  have hfull := hpd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left 4 hrh))
  have hc := hq.2 p hp (by simpa using hfull)
  rw [Nat.add_sub_cancel] at hc
  have hu := hc.resolve_right (by
    intro hge
    have := hp.two_le
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hge
    omega)
  have hb4 := hb.trans hu
  rcases hbor with hb8 | ⟨hb1, hbr, hbo⟩
  · obtain ⟨j, hj⟩ := ho
    subst b
    omega
  · have hcop := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hbo)).pow_right 2
    have hbh := hcop.dvd_of_dvd_mul_left hb4
    exact hbr.not_ge (Nat.minFac_le_of_dvd hb1 hbh)

lemma bounded_prime_data {h d n v a b : ℕ} (hh : 1 < h) (ho : Odd h)
    (hq : InA334797 (4*h+1)) (hs : Squarefree (2^(4*h)-1))
    (hd : d ∣ h) (hn : n ∣ 2^d-1 ∨ n ∣ 2^d+1)
    (hn3 : ¬3 ∣ n) (hv : 8*h ∣ v-1) (hab : a^2*b^2 ∣ h) :
    (∀ t : ℕ, t.Prime → t ∣ n → t%4 = 3 →
       h.minFac ≤ (t/2).minFac ∧ 4*(t-1) ∣ v-1) ∧
    (∀ u : ℕ, u.Prime → u ∣ n → u%4 = 1 → 8*(a^2*b^2) ∣ u-1) := by
  constructor
  · intro t ht htn ht4
    have hw := hn.imp (fun h => htn.trans h) (fun h => htn.trans h)
    have he := (compare ho hq hd ht hw).resolve_right (by omega)
    have ht3 : t ≠ 3 := fun e => hn3 (e ▸ htn)
    have h12 := (small_info hh hq hs ht ht3 ht4 he.2).1
    have htd := half_divides ht4 he.2
    constructor
    · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : t/2 ≠ 1)).two_le
        ((Nat.minFac_dvd _).trans htd)
    · apply dvd_trans _ hv
      rw [show 4*(t-1) = 8*(t/2) by omega]
      exact Nat.mul_dvd_mul_left 8 htd
  · intro u hu hun hu4
    have hw := hn.imp (fun h => hun.trans h) (fun h => hun.trans h)
    exact (Nat.mul_dvd_mul_left 8 hab).trans (eight_dvd ho hq hd hu hw (by omega))

/-- Bound the number of prime divisors congruent to 3 modulo 4 of a
Mersenne number whose prime divisors meet the stated divisibility tests. -/
def H1 : Prop := ∀ r : ℕ, r.Prime → 1009 ≤ r →
  let n := 2^r-1
  Squarefree n →
  ∀ a b : ℕ, a.Prime → b.Prime → r ≤ a → r ≤ b → a%12 ≠ b%12 →
  ∀ v : ℕ, v.Prime → v ∣ 2^r-1 → v%3 = 2 → 16*r^8 < v → 8*(a^2*b^2) ∣ v-1 →
  (∀ t : ℕ, t.Prime → t ∣ n → t%4 = 3 →
    r ≤ (t/2).minFac ∧ 4*(t-1) ∣ v-1) →
  (∀ u : ℕ, u.Prime → u ∣ n → u%4 = 1 → 8*(a^2*b^2) ∣ u-1) →
  (n.primeFactors.filter fun t => t%4 = 3).card < 3

/-- The corresponding bound for the odd quotient (2^r+1)/3. The prime v
still comes from the Mersenne number. -/
def H2 : Prop := ∀ r : ℕ, r.Prime → 1009 ≤ r →
  let n := (2^r+1)/3
  Squarefree n →
  ∀ a b : ℕ, a.Prime → b.Prime → r ≤ a → r ≤ b → a%12 ≠ b%12 →
  ∀ v : ℕ, v.Prime → v ∣ 2^r-1 → v%3 = 2 → 16*r^8 < v → 8*(a^2*b^2) ∣ v-1 →
  (∀ t : ℕ, t.Prime → t ∣ n → t%4 = 3 →
    r ≤ (t/2).minFac ∧ 4*(t-1) ∣ v-1) →
  (∀ u : ℕ, u.Prime → u ∣ n → u%4 = 1 → 8*(a^2*b^2) ∣ u-1) →
  (n.primeFactors.filter fun t => t%4 = 3).card < 3

theorem main : H1 → H2 → OMA.R_oeis_a334797_R1.H2 := by
  intro hm hp h hh ho _ hq hs
  exfalso
  let r := h.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrh : r ∣ h := Nat.minFac_dvd h
  have hbound : 1009 ≤ r := min_prime_bound hh ho hq hs
  obtain ⟨a, b, ha, hb, -, -, hab, -, -, hne⟩ := repeated_pair hh ho hq hs
  have hra : r ≤ a := Nat.minFac_le_of_dvd ha.two_le
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((dvd_mul_right (a^2) (b^2)).trans hab))
  have hrb : r ≤ b := Nat.minFac_le_of_dvd hb.two_le
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((dvd_mul_left (b^2) (a^2)).trans hab))
  obtain ⟨v, hv, hvm, hv3, hvd, hvl⟩ := large_factor hh ho hq hs hrh hr.one_lt
  have hvlarge : 16*r^8 < v := lt_of_le_of_lt
    (Nat.mul_le_mul_left 16 (min_power_bound hh ho hq hs)) hvl
  have hv8 := (Nat.mul_dvd_mul_left 8 hab).trans hvd
  obtain ⟨hm4, hm3, hpe, hp4⟩ := odd_parts hr.one_lt (ho.of_dvd_nat hrh)
  have hsmp := hs.squarefree_of_dvd (parts_dvd hrh)
  rcases (obstruction hh ho hq hs hrh hr.one_lt).2 with hA | hB
  · have hmnd : ¬3 ∣ 2^r-1 := by unfold Nat.ModEq at hm3; omega
    obtain ⟨hc, hbig⟩ := bounded_prime_data hh ho hq hs hrh
      (Or.inl (dvd_refl (2^r-1))) hmnd hvd hab
    have hm' := hm r hr hbound hsmp.of_mul_left a b ha hb hra hrb hne v hv hvm hv3 hvlarge hv8 hc hbig
    exact hm'.not_ge (many_factors hm4 hsmp.of_mul_left hA)
  · have hpn : (2^r+1)/3 ∣ 2^r+1 := ⟨3, by rw [mul_comm]; exact hpe.symm⟩
    have hsp := hsmp.of_mul_right.squarefree_of_dvd hpn
    have hpnd : ¬3 ∣ (2^r+1)/3 := by
      intro hbad
      have h9 := Nat.mul_dvd_mul (dvd_refl 3) hbad
      rw [hpe] at h9
      exact Nat.squarefree_iff_prime_squarefree.mp hsmp.of_mul_right 3 Nat.prime_three h9
    obtain ⟨hc, hbig⟩ := bounded_prime_data hh ho hq hs hrh
      (Or.inr hpn) hpnd hvd hab
    have hp' := hp r hr hbound hsp a b ha hb hra hrb hne v hv hvm hv3 hvlarge hv8 hc hbig
    exact hp'.not_ge (many_factors hp4 hsp hB)

end OMA.R_oeis_a334797_R1_H2_R1
