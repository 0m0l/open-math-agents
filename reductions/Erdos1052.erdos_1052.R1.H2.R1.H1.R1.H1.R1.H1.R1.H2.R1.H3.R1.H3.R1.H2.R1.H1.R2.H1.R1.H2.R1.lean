import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1

noncomputable section

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop := by
  classical
  exact ∃ B : ℕ, ∀ t : ℕ, 512 ≤ t →
    let F : ℕ := 2 ^ (2 ^ t) + 1
    let C := (Finset.range (F + 1)).filter (fun p =>
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ F ∧
        Relation.ReflTransGen
          (fun a b : ℕ => b.Prime ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ∣ a + 1) r p)
    (∃ r ∈ C, ∃ s ∈ C, r ≠ s ∧ r ∣ F ∧ s ∣ F) →
    (5 ∈ C ∧ 7 ∈ C ∧ 11 ∈ C ∧ 13 ∈ C ∧ 31 ∈ C) →
    (19 ∉ C ∧ 23 ∉ C ∧ 137 ∉ C ∧ 547 ∉ C) →
    (∑ q ∈ C, padicValNat 2 (q + 1)) = 2 ^ t - 7 →
    (∑ q ∈ C, padicValNat 3 (q + 1)) = 5 →
    (∀ p ∈ C, padicValNat p F + (∑ q ∈ C, padicValNat p (q + 1)) = 1) →
    17 ∈ C → t ≤ B

def H2 : Prop := by
  classical
  exact ∃ B : ℕ, ∀ t : ℕ, 512 ≤ t →
    let F : ℕ := 2 ^ (2 ^ t) + 1
    let C := (Finset.range (F + 1)).filter (fun p =>
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ F ∧
        Relation.ReflTransGen
          (fun a b : ℕ => b.Prime ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ∣ a + 1) r p)
    (∃ r ∈ C, ∃ s ∈ C, r ≠ s ∧ r ∣ F ∧ s ∣ F) →
    (5 ∈ C ∧ 7 ∈ C ∧ 11 ∈ C ∧ 13 ∈ C ∧ 31 ∈ C) →
    (19 ∉ C ∧ 23 ∉ C ∧ 137 ∉ C ∧ 547 ∉ C) →
    (∑ q ∈ C, padicValNat 2 (q + 1)) = 2 ^ t - 7 →
    (∑ q ∈ C, padicValNat 3 (q + 1)) = 5 →
    (∀ p ∈ C, padicValNat p F + (∑ q ∈ C, padicValNat p (q + 1)) = 1) →
    17 ∉ C → t ≤ B

set_option maxHeartbeats 0 in
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1.H2 := by
  classical
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨max B1 B2, ?_⟩
  intro t Q ht hQ h23 h137 h547 E hdata hsmall h19 h31
  let m : ℕ := 2 ^ t
  let F : ℕ := 2 ^ m + 1
  let R : ℕ → ℕ → Prop := fun a b =>
    b.Prime ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ∣ a + 1
  let C := (Finset.range (F + 1)).filter (fun p =>
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ F ∧ Relation.ReflTransGen R r p)

  have hF0 : F ≠ 0 := Nat.succ_ne_zero _
  have vmul (p a b : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
      padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
    letI : Fact p.Prime := ⟨hp⟩
    first
    | exact padicValNat.mul ha hb
    | exact padicValNat.mul hp ha hb
    | exact?
  have vself (p : ℕ) (hp : p.Prime) : padicValNat p p = 1 := by
    letI : Fact p.Prime := ⟨hp⟩
    first
    | exact padicValNat.self
    | exact padicValNat.self hp
    | exact?
  have vprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
      padicValNat p q = 0 :=
    padicValNat.eq_zero_of_not_dvd
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
  have vpos (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
      0 < padicValNat p n := by
    obtain ⟨k, hk⟩ := hd
    have hk0 : k ≠ 0 := by
      intro he
      exact hn (by simpa [he] using hk)
    rw [hk, vmul p p k hp (ne_of_gt hp.pos) hk0, vself p hp]
    omega

  have hbalance (p : ℕ) (hp : p.Prime) :
      padicValNat p F + 8 * padicValNat p 2 + (∑ q ∈ Q, padicValNat p (q + 1)) =
        (m + 1) * padicValNat p 2 + 5 * padicValNat p 3 +
          (∑ q ∈ Q, padicValNat p q) := by
    have vone : padicValNat p 1 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
      have htwo := hp.two_le
      omega
    have vpow (a : ℕ) (ha : a ≠ 0) (n : ℕ) :
        padicValNat p (a ^ n) = n * padicValNat p a := by
      induction n with
      | zero => simp [vone]
      | succ n ih =>
        rw [pow_succ, vmul p (a ^ n) a hp (pow_ne_zero _ ha) ha, ih, Nat.succ_mul]
    have vprod (S : Finset ℕ) (f : ℕ → ℕ) :
        (∀ q ∈ S, f q ≠ 0) →
          padicValNat p (∏ q ∈ S, f q) = ∑ q ∈ S, padicValNat p (f q) := by
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp [vone]
      | @insert a S ha ih =>
        intro hnz
        have hrest : ∀ q ∈ S, f q ≠ 0 :=
          fun q hq => hnz q (Finset.mem_insert_of_mem hq)
        have hprod0 : (∏ q ∈ S, f q) ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun q hq => Nat.pos_of_ne_zero (hrest q hq))
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          vmul p (f a) _ hp (hnz a (Finset.mem_insert_self _ _)) hprod0, ih hrest]
    have hnum : (∏ q ∈ Q, (q + 1)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun q _ => Nat.succ_pos q)
    have hden : (∏ q ∈ Q, q) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun q hq => (hQ q hq).1.pos)
    have hpow2 : (2 : ℕ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by decide)
    have hleft :
        padicValNat p (F * 2 ^ 8 * (∏ q ∈ Q, (q + 1))) =
          padicValNat p F + 8 * padicValNat p 2 + (∑ q ∈ Q, padicValNat p (q + 1)) := by
      rw [vmul p _ _ hp (mul_ne_zero hF0 (by decide : (2 : ℕ) ^ 8 ≠ 0)) hnum,
        vmul p F (2 ^ 8) hp hF0 (by decide), vpow 2 (by decide) 8,
        vprod Q (fun q => q + 1) (fun q _ => Nat.succ_ne_zero q)]
    have hright :
        padicValNat p (2 ^ (m + 1) * 3 ^ 5 * (∏ q ∈ Q, q)) =
          (m + 1) * padicValNat p 2 + 5 * padicValNat p 3 +
            (∑ q ∈ Q, padicValNat p q) := by
      rw [vmul p _ _ hp (mul_ne_zero hpow2 (by decide : (3 : ℕ) ^ 5 ≠ 0)) hden,
        vmul p (2 ^ (m + 1)) (3 ^ 5) hp hpow2 (by decide),
        vpow 2 (by decide) (m + 1), vpow 3 (by decide) 5,
        vprod Q (fun q => q) (fun q hq => ne_of_gt (hQ q hq).1.pos)]
    have E' : F * 2 ^ 8 * (∏ q ∈ Q, (q + 1)) =
        2 ^ (m + 1) * 3 ^ 5 * (∏ q ∈ Q, q) := by
      simpa only [show (2 : ℕ) ^ 8 = 256 by decide, show (3 : ℕ) ^ 5 = 243 by decide]
        using E
    simpa only [hleft, hright] using congrArg (padicValNat p) E'

  have hocc (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      padicValNat p F + (∑ q ∈ Q, padicValNat p (q + 1)) =
        if p ∈ Q then 1 else 0 := by
    have hv := hbalance p hp
    rw [vprime p 2 hp Nat.prime_two hp2, vprime p 3 hp Nat.prime_three hp3] at hv
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hv
    rw [hv]
    by_cases hm : p ∈ Q
    · rw [if_pos hm]
      calc
        (∑ q ∈ Q, padicValNat p q) = padicValNat p p := by
          refine Finset.sum_eq_single p ?_ ?_
          · intro q hq hne
            exact vprime p q hp (hQ q hq).1 hne.symm
          · exact fun hn => (hn hm).elim
        _ = 1 := vself p hp
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun q hq => vprime p q hp (hQ q hq).1 ?_
      intro he
      exact hm (he.symm ▸ hq)

  have hsupport (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      p ∈ Q ↔ p ∣ F ∨ ∃ q ∈ Q, p ∣ q + 1 := by
    have hv := hocc p hp hp2 hp3
    constructor
    · intro hm
      by_contra hn
      have hzF : padicValNat p F = 0 :=
        padicValNat.eq_zero_of_not_dvd (fun hd => hn (Or.inl hd))
      have hzQ : (∑ q ∈ Q, padicValNat p (q + 1)) = 0 :=
        Finset.sum_eq_zero fun q hq =>
          padicValNat.eq_zero_of_not_dvd (fun hd => hn (Or.inr ⟨q, hq, hd⟩))
      rw [if_pos hm, hzF, hzQ] at hv
      omega
    · intro hd
      by_contra hn
      rw [if_neg hn] at hv
      rcases hd with hd | ⟨q, hq, hd⟩
      · have hpos := vpos p F hp hF0 hd
        omega
      · have hpos := vpos p (q + 1) hp (Nat.succ_ne_zero q) hd
        have hle : padicValNat p (q + 1) ≤ ∑ x ∈ Q, padicValNat p (x + 1) :=
          Finset.single_le_sum (f := fun x => padicValNat p (x + 1))
            (fun _ _ => Nat.zero_le _) hq
        omega

  have hdecrease (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hq : q.Prime) (hq2 : q ≠ 2) (hd : p ∣ q + 1) : p < q := by
    have hodd : q % 2 = 1 := by
      have hn : q % 2 ≠ 0 := by
        intro hz
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
          (Nat.dvd_of_mod_eq_zero hz)
        exact hq2 he.symm
      have hlt := Nat.mod_lt q (by decide : 0 < 2)
      omega
    have heven : 2 ∣ q + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod q 1 2, hodd]
    obtain ⟨k, hk⟩ := hd
    have hk2 : 2 ≤ k := by
      by_contra hn
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · simp at hk
      · have he : q + 1 = p := by simpa using hk
        have hd2 : 2 ∣ p := he ▸ heven
        exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd2).symm
    have hle : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
    rw [← hk, Nat.mul_two] at hle
    have htwo := hp.two_le
    omega

  have hC (p : ℕ) : p ∈ C ↔ p < F + 1 ∧
      (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ F ∧ Relation.ReflTransGen R r p) := by
    simp only [C, Finset.mem_filter, Finset.mem_range]
  have hreach {x y : ℕ} (hxy : Relation.ReflTransGen R x y) : x ∈ Q → y ∈ Q := by
    induction hxy with
    | refl => exact id
    | tail hpath hedge ih =>
      intro hx
      rcases hedge with ⟨hp, hp2, hp3, hd⟩
      exact (hsupport _ hp hp2 hp3).mpr (Or.inr ⟨_, ih hx, hd⟩)
  have hCQ : C ⊆ Q := by
    intro p hp
    obtain ⟨-, r, hr, hr2, hr3, hd, hpath⟩ := (hC p).mp hp
    exact hreach hpath ((hsupport r hr hr2 hr3).mpr (Or.inl hd))
  have hQC : Q ⊆ C := by
    by_contra hn
    let D := Q.filter (fun p => p ∉ C)
    have hD : D.Nonempty := by
      by_contra hempty
      apply hn
      intro p hp
      by_contra hpc
      exact hempty ⟨p, Finset.mem_filter.mpr ⟨hp, hpc⟩⟩
    let p := D.max' hD
    have hpD : p ∈ D := Finset.max'_mem D hD
    have hpbad : p ∈ Q ∧ p ∉ C := Finset.mem_filter.mp hpD
    obtain ⟨hpQ, hpC⟩ := hpbad
    obtain ⟨hp, hp2, hp3⟩ := hQ p hpQ
    apply hpC
    rcases (hsupport p hp hp2 hp3).mp hpQ with hd | ⟨q, hqQ, hd⟩
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hF0) hd
      exact (hC p).mpr ⟨by omega, p, hp, hp2, hp3, hd, Relation.ReflTransGen.refl⟩
    · have hpq := hdecrease p q hp hp2 (hQ q hqQ).1 (hQ q hqQ).2.1 hd
      have hqC : q ∈ C := by
        by_contra hqC
        have hqD : q ∈ D := Finset.mem_filter.mpr ⟨hqQ, hqC⟩
        have hle : q ≤ p := Finset.le_max' D q hqD
        omega
      obtain ⟨hqle, r, hr, hr2, hr3, hrF, hpath⟩ := (hC q).mp hqC
      have hedge : R q p := ⟨hp, hp2, hp3, hd⟩
      exact (hC p).mpr ⟨by omega, r, hr, hr2, hr3, hrF, hpath.tail hedge⟩

  have hEq : Q = C := by
    ext p
    exact ⟨fun hp => hQC hp, fun hp => hCQ hp⟩
  subst Q

  have hF2 : ¬ 2 ∣ F := by
    have hm : 0 < m := by
      dsimp [m]
      positivity
    have hd : 2 ∣ (2 : ℕ) ^ m := by
      simpa only [pow_one] using (pow_dvd_pow (2 : ℕ) (show 1 ≤ m by omega))
    intro hf
    have hz := Nat.mod_eq_zero_of_dvd hf
    change (2 ^ m + 1) % 2 = 0 at hz
    rw [Nat.add_mod (2 ^ m) 1 2, Nat.mod_eq_zero_of_dvd hd] at hz
    norm_num at hz
  have hF3 : ¬ 3 ∣ F := by
    have hm : 2 ∣ m := by
      simpa only [m, pow_one] using (pow_dvd_pow (2 : ℕ) (show 1 ≤ t by omega))
    obtain ⟨k, hk⟩ := hm
    have hfour (n : ℕ) : (4 ^ n) % 3 = 1 := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ, Nat.mul_mod (4 ^ n) 4 3, ih] <;> norm_num
    have hmod : (2 ^ m) % 3 = 1 := by
      rw [hk, pow_mul]
      exact hfour k
    intro hf
    have hz := Nat.mod_eq_zero_of_dvd hf
    change (2 ^ m + 1) % 3 = 0 at hz
    rw [Nat.add_mod (2 ^ m) 1 3, hmod] at hz
    norm_num at hz

  have hsum2 : (∑ q ∈ C, padicValNat 2 (q + 1)) = m - 7 := by
    have hz : (∑ q ∈ C, padicValNat 2 q) = 0 :=
      Finset.sum_eq_zero fun q hq =>
        vprime 2 q Nat.prime_two (hQ q hq).1 (hQ q hq).2.1.symm
    have hv := hbalance 2 Nat.prime_two
    rw [padicValNat.eq_zero_of_not_dvd hF2, vself 2 Nat.prime_two,
      vprime 2 3 Nat.prime_two Nat.prime_three (by decide), hz] at hv
    simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hv
    omega
  have hsum3 : (∑ q ∈ C, padicValNat 3 (q + 1)) = 5 := by
    have hz : (∑ q ∈ C, padicValNat 3 q) = 0 :=
      Finset.sum_eq_zero fun q hq =>
        vprime 3 q Nat.prime_three (hQ q hq).1 (hQ q hq).2.2.symm
    have hv := hbalance 3 Nat.prime_three
    rw [padicValNat.eq_zero_of_not_dvd hF3, vself 3 Nat.prime_three,
      vprime 3 2 Nat.prime_three Nat.prime_two (by decide), hz] at hv
    simpa only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hv

  have hlocal : ∀ p ∈ C, padicValNat p F + (∑ q ∈ C, padicValNat p (q + 1)) = 1 := by
    intro p hp
    obtain ⟨hpp, hp2, hp3⟩ := hQ p hp
    simpa only [if_pos hp] using hocc p hpp hp2 hp3
  have hroots : ∃ r ∈ C, ∃ s ∈ C, r ≠ s ∧ r ∣ F ∧ s ∣ F := by
    obtain ⟨r, hr, s, hs, hrs, hrF, hsF, -, -, -⟩ := hdata
    exact ⟨r, hr, s, hs, hrs, hrF, hsF⟩
  have hmem : 5 ∈ C ∧ 7 ∈ C ∧ 11 ∈ C ∧ 13 ∈ C ∧ 31 ∈ C :=
    ⟨hsmall 5 (by simp), hsmall 7 (by simp), hsmall 11 (by simp),
      hsmall 13 (by simp), h31⟩
  have hmiss : 19 ∉ C ∧ 23 ∉ C ∧ 137 ∉ C ∧ 547 ∉ C := ⟨h19, h23, h137, h547⟩
  by_cases h17 : 17 ∈ C
  · exact (h1 t ht hroots hmem hmiss hsum2 hsum3 hlocal h17).trans (le_max_left _ _)
  · exact (h2 t ht hroots hmem hmiss hsum2 hsum3 hlocal h17).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1_H2_R1
