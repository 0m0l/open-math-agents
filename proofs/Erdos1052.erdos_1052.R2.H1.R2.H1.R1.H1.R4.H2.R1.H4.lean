import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1
import Mathlib

/-! Classify the disjoint supports for binary exponents below ten. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1

private theorem primeFactors_of_row (T : Finset ℕ) (e : ℕ → ℕ) {m : ℕ}
    (hm : (∏ p ∈ T, p ^ e p) = m)
    (hT : ∀ p ∈ T, p.Prime ∧ e p ≠ 0) : m.primeFactors = T := by
  have h0 : ∀ p ∈ T, 0 < p ^ e p := fun p hp => pow_pos (hT p hp).1.pos _
  have hm0 : m ≠ 0 := hm ▸ (Finset.prod_pos h0).ne'
  ext r
  rw [Nat.mem_primeFactors_of_ne_zero hm0]
  constructor
  · rintro ⟨hr, hd⟩
    rw [← hm] at hd
    obtain ⟨p, hp, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p => p ^ e p)).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hT p hp).1).mp (hr.dvd_of_dvd_pow hdiv)
    exact heq ▸ hp
  · intro hr
    exact ⟨(hT r hr).1, (dvd_pow_self r (hT r hr).2).trans
      (hm ▸ Finset.dvd_prod_of_mem (fun p => p ^ e p) hr)⟩

private theorem recover_from_closed_support {n : ℕ} (hn : n ≠ 0) (T : Finset ℕ)
    (htwo : 2 ∈ T) (hT : T ⊆ n.primeFactors)
    (hsupply : ∀ r ∈ n.primeFactors.erase 2,
      ∃ q ∈ n.primeFactors, r ^ n.factorization r ∣ 1 + q ^ n.factorization q)
    (hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T) :
    (∏ q ∈ T, q ^ n.factorization q) = n := by
  let V := fun p : ℕ => p ^ n.factorization p
  have hsub : n.primeFactors ⊆ T := by
    intro p hp
    by_contra hout
    let S := n.primeFactors \ T
    have hs : S.Nonempty := ⟨p, Finset.mem_sdiff.mpr ⟨hp, hout⟩⟩
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image S V hs
    obtain ⟨hrMem, hrOut⟩ := Finset.mem_sdiff.mp hr
    have hr2 : r ≠ 2 := fun he => hrOut (he ▸ htwo)
    have hrPrime := Nat.prime_of_mem_primeFactors hrMem
    have hrPos := hrPrime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrMem)
    have hrDvd : r ∣ V r := dvd_pow_self r hrPos.ne'
    obtain ⟨q, hq, hfull⟩ := hsupply r (Finset.mem_erase.mpr ⟨hr2, hrMem⟩)
    have hrshift : r ∈ (1 + V q).primeFactors :=
      hrPrime.mem_primeFactors (hrDvd.trans hfull) (by omega)
    have hqOut : q ∉ T := fun ht => hrOut (hclosed q ht hrshift)
    have hq2 : q ≠ 2 := fun he => hqOut (he ▸ htwo)
    have hqOdd : Odd (V q) := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
    have hrOdd : Odd (V r) := (hrPrime.odd_of_ne_two hr2).pow
    have hle := hmax q (Finset.mem_sdiff.mpr ⟨hq, hqOut⟩)
    obtain ⟨k, hk⟩ := hfull
    change 1 + V q = V r * k at hk
    have hrmod : V r % 2 = 1 := Nat.odd_iff.mp hrOdd
    have hqmod : V q % 2 = 1 := Nat.odd_iff.mp hqOdd
    have heven : k % 2 = 0 := by
      have h := congrArg (· % 2) hk
      rw [Nat.add_mod, Nat.mul_mod, hrmod, hqmod] at h
      simpa using h.symm
    have hk2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk
      omega
    have hlarge := Nat.mul_le_mul_left (V r) hk2
    have hrle : r ≤ V r := Nat.le_of_dvd (pow_pos hrPrime.pos _) hrDvd
    have := hrPrime.two_le
    omega
  rw [Finset.Subset.antisymm hT hsub]
  exact OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn

private theorem classify_small_exponents : H4 := by
  intro n hn htwo
  dsimp only
  intro hsupply hvaluation huniq ha
  let V := fun p : ℕ => p ^ n.factorization p
  have hn0 := hn.2.ne'
  have ha0 := Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors htwo)
  have send {q r x k : ℕ} (hq : q ∈ n.primeFactors) (hx : V q = x)
      (hr : r.Prime) (hr2 : r ≠ 2) (hk : 0 < k)
      (hd : r ^ k ∣ 1 + x) (hu : ¬ r ^ (k + 1) ∣ 1 + x) :
      r ∈ n.primeFactors ∧ V r = r ^ k := by
    have hx0 : 1 + x ≠ 0 := by omega
    have hdk := (hr.pow_dvd_iff_le_factorization hx0).mp hd
    have huk : ¬ k + 1 ≤ (1 + x).factorization r :=
      fun h => hu ((hr.pow_dvd_iff_le_factorization hx0).mpr h)
    have hv : (1 + x).factorization r = k := by omega
    have hrd : r ∣ 1 + V q := by rw [hx]; exact (dvd_pow_self r hk.ne').trans hd
    have he := hvaluation q hq r hr hr2 hrd
    change n.factorization r = (1 + V q).factorization r at he
    rw [hx, hv] at he
    have hrn : r ∣ n := (dvd_pow_self r hk.ne').trans
      ((hr.pow_dvd_iff_le_factorization hn0).mpr he.ge : r ^ k ∣ n)
    exact ⟨hr.mem_primeFactors hrn hn0, by simp [V, he]⟩
  have overlap {q t r x y : ℕ} (hq : q ∈ n.primeFactors) (ht : t ∈ n.primeFactors)
      (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hne : q ≠ t)
      (hx : V q = x) (hy : V t = y) (hdx : r ∣ 1 + x) (hdy : r ∣ 1 + y) : False := by
    apply hne (huniq r (Finset.mem_erase.mpr ⟨hr2, hr⟩) q hq t ht ?_ ?_)
    · change r ∣ 1 + V q
      simpa only [hx] using hdx
    · change r ∣ 1 + V t
      simpa only [hy] using hdy
  interval_cases haeq : n.factorization 2
  · have hv2 : V 2 = 2 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {2, 3}
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl
      all_goals first | exact htwo | exact hp3
    have hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl
      · change (1 + V 2).primeFactors ⊆ T
        rw [hv2, primeFactors_of_row ({3} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 3).primeFactors ⊆ T
        rw [hv3, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 2) (by decide) (by decide)]
        decide
    have he := recover_from_closed_support hn0 T (by decide) hT hsupply hclosed
    change (∏ q ∈ T, V q) = n at he
    norm_num [T, Finset.prod_insert, hv2, hv3] at he
    exact Or.inl he.symm
  · have hv2 : V 2 = 4 := by norm_num [V, haeq]
    obtain ⟨hp5, hv5⟩ := send htwo hv2 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp5 hv5 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {2, 3, 5}
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl
      all_goals first | exact htwo | exact hp3 | exact hp5
    have hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl
      · change (1 + V 2).primeFactors ⊆ T
        rw [hv2, primeFactors_of_row ({5} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 3).primeFactors ⊆ T
        rw [hv3, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 2) (by decide) (by decide)]
        decide
      · change (1 + V 5).primeFactors ⊆ T
        rw [hv5, primeFactors_of_row ({2, 3} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
    have he := recover_from_closed_support hn0 T (by decide) hT hsupply hclosed
    change (∏ q ∈ T, V q) = n at he
    norm_num [T, Finset.prod_insert, hv2, hv3, hv5] at he
    exact Or.inr (Or.inl he.symm)
  · have hv2 : V 2 = 8 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 2)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp5, hv5⟩ := send hp3 hv3 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp5 hp3 (by decide) (by decide) hv2 hv5
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 16 := by norm_num [V, haeq]
    obtain ⟨hp17, hv17⟩ := send htwo hv2 (r := 17) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp17 hv17 (r := 3) (k := 2)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp5, hv5⟩ := send hp3 hv3 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap hp17 hp5 hp3 (by decide) (by decide) hv17 hv5
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 32 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp11, hv11⟩ := send htwo hv2 (r := 11) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp11 hp3 (by decide) (by decide) hv2 hv11
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 64 := by norm_num [V, haeq]
    obtain ⟨hp5, hv5⟩ := send htwo hv2 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp13, hv13⟩ := send htwo hv2 (r := 13) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp5 hv5 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp7, hv7⟩ := send hp13 hv13 (r := 7) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {2, 3, 5, 7, 13}
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact htwo | exact hp3 | exact hp5 | exact hp7 | exact hp13
    have hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · change (1 + V 2).primeFactors ⊆ T
        rw [hv2, primeFactors_of_row ({5, 13} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 3).primeFactors ⊆ T
        rw [hv3, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 2) (by decide) (by decide)]
        decide
      · change (1 + V 5).primeFactors ⊆ T
        rw [hv5, primeFactors_of_row ({2, 3} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 7).primeFactors ⊆ T
        rw [hv7, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 3) (by decide) (by decide)]
        decide
      · change (1 + V 13).primeFactors ⊆ T
        rw [hv13, primeFactors_of_row ({2, 7} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
    have he := recover_from_closed_support hn0 T (by decide) hT hsupply hclosed
    change (∏ q ∈ T, V q) = n at he
    norm_num [T, Finset.prod_insert, hv2, hv3, hv5, hv7, hv13] at he
    exact Or.inr (Or.inr he.symm)
  · have hv2 : V 2 = 128 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp43, hv43⟩ := send htwo hv2 (r := 43) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp11, hv11⟩ := send hp43 hv43 (r := 11) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp11 hp3 (by decide) (by decide) hv2 hv11
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 256 := by norm_num [V, haeq]
    obtain ⟨hp257, hv257⟩ := send htwo hv2 (r := 257) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp257 hv257 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp43, hv43⟩ := send hp257 hv257 (r := 43) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp11, hv11⟩ := send hp43 hv43 (r := 11) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap hp257 hp11 hp3 (by decide) (by decide) hv257 hv11
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 512 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 3)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp19, hv19⟩ := send htwo hv2 (r := 19) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp5, hv5⟩ := send hp19 hv19 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp5 hp3 (by decide) (by decide) hv2 hv5
      (by decide) (by decide)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1.H4 :=
  OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1.classify_small_exponents
