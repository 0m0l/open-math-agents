import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R3_H4_R1
import Mathlib

/-!
The square-divisor sieve uses @b-ionut-r's congruence count and telescoping
sum in https://github.com/lefttosolve2/open-math-agents/pull/104737.
The digit sieve adapts @7fff-zip's dyadic argument in
https://github.com/lefttosolve2/open-math-agents/pull/164719. Its per-prime
count follows the merged R2.H2.R1.H2.R3.H3.R2.H3.R2.H1 proof.
We separate the denominator in the density bound from the lower prime
cutoff, so that the exponent is uniform in the factorial modulus.
-/

open Finset

namespace OMAR1SqAux

/-- One congruence can hit at most once in each full block of length q. -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+1) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t/q = u/q at heq
    rw [heq, hmod] at ht'
    omega

theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + T/(B+L) ≤ T/B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B+L+1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T/d^2*d ≤ T/d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B+L := by omega
    have ht : T/d^2 + T/d ≤ T/(B+L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T/d^2*(B+L) + T/d*(B+L) := Nat.add_mul _ _ _
        _ ≤ T/d + T/d*(B+L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B+L ≤ d)).trans hc) _
        _ = T/d*d := by change _ = T/d*(B+L+1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + (T/d^2 + 1) + T/d ≤ T/B + (L+1)
    omega

/-- Finite union bound over the large prime square divisors of the window. -/
theorem square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k+1)*(T/B + Nat.sqrt (M*T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-1-i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M*T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B+j+1).Prime then
      (range T).filter (fun t => M*(t+1) ≡ i+1 [MOD (B+j+1)^2])
    else ∅
  let bad := (range (k+1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T/(B+j+1)^2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T/B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M*(t+1)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*T) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p-(B+1)
    have hj : B+j+1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j,L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]; rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1; omega

end OMAR1SqAux


namespace OMA.Erdos396DigitSieve

open Finset

theorem sameDigits {x y p : ℕ} (d : ℕ)
    (h : ∀ j < d, x / p^j % p = y / p^j % p) : x % p^d = y % p^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul, ih (fun j hj => h j (by omega)), h d (by omega)]

theorem prime_count (k M T p d : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hM : 0 < M)
    (hcop : ¬ p ∣ M) (hT : p^(d+1) ≤ T) :
    ((((range T).filter fun t => (M*(t+1)-1) % p ≤ k ∧
        ∀ s < d+1, 2*((M*(t+1)-1)/p^s % p) < p).card : ℕ) : ℚ)
      ≤ 2*((k:ℚ)+1)*(T:ℚ)*(2/3:ℚ)^d/(p:ℚ) := by
  classical
  let Q := p^(d+1)
  let b := (p+1)/2
  let n := fun t : ℕ => M*(t+1)-1
  let S := (range T).filter fun t => (M*(t+1)-1) % p ≤ k ∧
        ∀ s < d+1, 2*((M*(t+1)-1)/p^s % p) < p
  change (S.card : ℚ) ≤ _
  have spec (t : S) := (Finset.mem_filter.mp t.property)
  have unit (t : S) : n t % p < k+1 := by
    have := (spec t).2.1
    change (M*(t.val+1)-1) % p < k+1
    omega
  let f (t : S) : Fin (T/Q+1) × Fin (k+1) × (Fin d → Fin b) :=
    (⟨t.val/Q, by
        have := Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp (spec t).1)) (c := Q)
        omega⟩,
     ⟨n t % p, unit t⟩,
     fun j => ⟨n t / p^(j.val+1) % p, by
        have := (spec t).2.2 (j.val+1) (by omega)
        dsimp [b]
        change 2*((M*(t.val+1)-1)/p^(j.val+1) % p) < p at this
        change (M*(t.val+1)-1)/p^(j.val+1) % p < (p+1)/2
        omega⟩)
  have inj : Function.Injective f := by
    intro x y he
    have hq := congrArg (fun z => z.1.val) he
    have hd := congrArg (fun z => z.2.1.val) he
    have h : n x ≡ n y [MOD Q] := by
      apply sameDigits
      intro j hj
      cases j with
      | zero => simpa [f] using hd
      | succ j => exact congrArg (fun z => (z.2.2 ⟨j, by omega⟩).val) he
    have hr (z : ℕ) : n z + 1 = M*(z+1) := by
      exact Nat.sub_add_cancel (Nat.mul_pos hM (by omega : 0 < z+1))
    have hm := h.add_right 1
    rw [hr, hr] at hm
    have cp : Q.Coprime M := (hp.coprime_iff_not_dvd.mpr hcop).pow_left _
    have ht := (Nat.ModEq.cancel_left_of_coprime cp hm).add_right_cancel' 1
    apply Subtype.ext
    change x.val % Q = y.val % Q at ht
    change x.val/Q = y.val/Q at hq
    have hx := Nat.mod_add_div x.val Q
    have hy := Nat.mod_add_div y.val Q
    rw [ht, hq] at hx
    omega
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at count
  have hblock : (T/Q+1)*Q ≤ 2*T := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self T Q
    change Q ≤ T at hT
    omega
  have small : 3*b ≤ 2*p := by dsimp [b]; omega
  have hs : (b:ℚ)^d ≤ ((2/3:ℚ)*p)^d := by
    apply pow_le_pow_left₀ (by positivity)
    have hh : 3*(b:ℚ) ≤ 2*p := by exact_mod_cast small
    linarith
  have hb : ((T/Q+1:ℕ):ℚ)*p^(d+1) ≤ 2*T := by exact_mod_cast hblock
  have pos : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hcn : (S.card:ℚ) ≤ ((T/Q+1:ℕ):ℚ)*((k:ℚ)+1)*(b:ℚ)^d := by
    push_cast
    exact_mod_cast (by simpa [mul_assoc] using count : S.card ≤ (T/Q+1)*(k+1)*b^d)
  have hlast := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((T/Q+1:ℕ):ℚ)*((k:ℚ)+1))
  rw [mul_pow] at hlast
  calc
    _ ≤ _ := hcn.trans hlast
    _ = (((T/Q+1:ℕ):ℚ)*p^(d+1))*(((k:ℚ)+1)*(2/3:ℚ)^d)/p := by
      field_simp; ring
    _ ≤ (2*(T:ℚ))*(((k:ℚ)+1)*(2/3:ℚ)^d)/p := by gcongr
    _ = _ := by ring

theorem exp_poly : ∀ d : ℕ, 14 ≤ d → (d+2)^2 * 2^d ≤ 3^d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h1 : 2*(d+1+2)^2 ≤ 3*(d+2)^2 := by nlinarith
    calc (d+1+2)^2 * 2^(d+1) = (2*(d+1+2)^2) * 2^d := by ring
      _ ≤ (3*(d+2)^2) * 2^d := by gcongr
      _ = 3 * ((d+2)^2*2^d) := by ring
      _ ≤ 3 * 3^d := by gcongr
      _ = 3^(d+1) := by ring

theorem block_count (a : ℕ) :
    a * ((range (2^(a+1))).filter (fun p => p.Prime ∧ 2^a ≤ p)).card ≤ 2^(a+2) := by
  set S := (range (2^(a+1))).filter (fun p => p.Prime ∧ 2^a ≤ p) with hS
  have h1 : (2^a)^S.card ≤ ∏ p ∈ S, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  have h2 : ∏ p ∈ S, p ≤ primorial (2^(a+1)) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have := Finset.mem_range.mp hp'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'.2.1⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  have h3 := primorial_le_four_pow (2^(a+1))
  have h4 : 2^(a*S.card) ≤ 2^(2^(a+2)) := by
    calc 2^(a*S.card) = (2^a)^S.card := by rw [pow_mul]
      _ ≤ 4^(2^(a+1)) := h1.trans (h2.trans h3)
      _ = 2^(2^(a+2)) := by
        rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
        congr 1
        ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

end OMA.Erdos396DigitSieve


private theorem digit_sieve (k B cut M T : ℕ) (hB : 2 ≤ B) (hcut : B ≤ cut)
    (hM : k + 1 < M) (hMB : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ cut) :
    ∃ E : Finset ℕ, E.card ≤ T / B ∧ ∀ t < T, ∀ p : ℕ, p.Prime → cut < p →
      p ^ (100 * (k + 1) * B) ≤ T → (M * (t + 1) - 1) % p ≤ k →
      (∀ s : ℕ, p ^ (s + 1) ≤ T → 2 * (((M * (t + 1) - 1) / p ^ s) % p) < p) → t ∈ E := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, J = 100*(k+1)*B := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 T := ⟨_, rfl⟩
  have hJ200 : 200 ≤ J := by subst hJ; nlinarith
  let mm : ℕ → ℕ := fun p => L / (Nat.log 2 p + 1)
  let P := (Finset.range (T+1)).filter (fun p => p.Prime ∧ cut < p ∧ p^J ≤ T)
  let bad : ℕ → Finset ℕ := fun p => (Finset.range T).filter (fun t => (M*(t+1)-1) % p ≤ k ∧
        ∀ s < (mm p - 1)+1, 2*((M*(t+1)-1)/p^s % p) < p)
  have key : ∀ p, p.Prime → cut < p → p^J ≤ T →
      1 ≤ Nat.log 2 p ∧ Nat.log 2 p * J ≤ L ∧ 15 ≤ mm p ∧ p^(mm p) ≤ T ∧
      L < (Nat.log 2 p + 1) * (mm p + 1) := by
    intro p hp hBp hpJ
    have hp2 : 2 ≤ p := hp.two_le
    have ha1 : 1 ≤ Nat.log 2 p := Nat.log_pos (by norm_num) hp2
    have hlow : 2^(Nat.log 2 p) ≤ p := Nat.pow_log_le_self 2 (by omega)
    have hhigh : p < 2^(Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hT0 : T ≠ 0 := by
      have : 0 < p^J := pow_pos (by omega) J
      omega
    have haJ : Nat.log 2 p * J ≤ L := by
      rw [hL]
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2^(Nat.log 2 p * J) = (2^(Nat.log 2 p))^J := by rw [pow_mul]
        _ ≤ p^J := Nat.pow_le_pow_left hlow J
        _ ≤ T := hpJ
    have h15 : 15 ≤ mm p := by
      show 15 ≤ L / (Nat.log 2 p + 1)
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have hpow : p^(mm p) ≤ T := by
      calc p^(mm p) ≤ (2^(Nat.log 2 p + 1))^(mm p) := Nat.pow_le_pow_left hhigh.le _
        _ = 2^((Nat.log 2 p + 1) * mm p) := by rw [pow_mul]
        _ ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le L _)
        _ ≤ T := by rw [hL]; exact Nat.pow_log_le_self 2 hT0
    have hlt : L < (Nat.log 2 p + 1) * (mm p + 1) := Nat.lt_mul_div_succ L (by omega)
    exact ⟨ha1, haJ, h15, hpow, hlt⟩
  refine ⟨P.biUnion bad, ?_, ?_⟩
  swap
  · intro t ht p hp hBp hpJ hlow hdig
    rw [← hJ] at hpJ
    have hJpos : J ≠ 0 := by omega
    have hpT : p ≤ T := (Nat.le_self_pow hJpos p).trans hpJ
    obtain ⟨_, _, h15, hpow, _⟩ := key p hp hBp hpJ
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hBp, hpJ⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hlow, fun s hs => hdig s ?_⟩
      have : s + 1 ≤ mm p := by omega
      exact (Nat.pow_le_pow_right hp.pos this).trans hpow
  · have hBpos : 0 < B := by omega
    calc (P.biUnion bad).card ≤ ∑ p ∈ P, (bad p).card := Finset.card_biUnion_le
      _ ≤ T / B := by
        rw [Nat.le_div_iff_mul_le hBpos]
        rcases P.eq_empty_or_nonempty with hP | ⟨p0, hp0⟩
        · simp [hP]
        have hp0' := Finset.mem_filter.mp hp0
        obtain ⟨ha1, haJ, -, -, -⟩ := key p0 hp0'.2.1 hp0'.2.2.1 hp0'.2.2.2
        have hLpos : 0 < L := by nlinarith
        obtain ⟨A, hA⟩ : ∃ A, A = L / J := ⟨_, rfl⟩
        have hAJ : A * J ≤ L := by rw [hA]; exact Nat.div_mul_le_self L J
        let G : ℕ → ℚ := fun a => 2*((k:ℚ)+1)*(T:ℚ)*((a:ℚ)+1)^2/((L:ℚ)^2*2^a)
        have hper : ∀ p ∈ P, ((bad p).card : ℚ) ≤ G (Nat.log 2 p) := by
          intro p hpP
          have hp' := Finset.mem_filter.mp hpP
          obtain ⟨hp, hBp, hpJ⟩ := hp'.2
          obtain ⟨ha1, haJ, h15, hpow, hlt⟩ := key p hp hBp hpJ
          have hcop : ¬ p ∣ M := fun hdvd => by have := hMB p hp hdvd; omega
          have hd1 : mm p - 1 + 1 = mm p := by omega
          have hcount := OMA.Erdos396DigitSieve.prime_count k M T p (mm p - 1) hp (by omega)
            (by omega) hcop (by rw [hd1]; exact hpow)
          refine hcount.trans ?_
          set a := Nat.log 2 p with ha
          set d := mm p - 1 with hd
          have hexp := OMA.Erdos396DigitSieve.exp_poly d (by omega)
          have hexpQ : ((d:ℚ)+2)^2 * 2^d ≤ 3^d := by exact_mod_cast hexp
          have hX : (2/3:ℚ)^d * ((d:ℚ)+2)^2 ≤ 1 := by
            rw [div_pow]
            have h3 : (0:ℚ) < 3^d := by positivity
            rw [div_mul_eq_mul_div, div_le_one h3]
            linarith
          have hLt : (L:ℚ) < ((a:ℚ)+1) * ((d:ℚ)+2) := by
            have hd2 : d + 2 = mm p + 1 := by omega
            have : L < (a+1)*(d+2) := by rw [hd2]; exact hlt
            exact_mod_cast this
          have hpa : (2:ℚ)^a ≤ p := by
            have : 2^a ≤ p := Nat.pow_log_le_self 2 (by omega)
            exact_mod_cast this
          have hLpos' : (0:ℚ) < L := by exact_mod_cast hLpos
          have hppos : (0:ℚ) < p := by exact_mod_cast hp.pos
          have hXnn : (0:ℚ) ≤ (2/3:ℚ)^d := by positivity
          have hkey : (2/3:ℚ)^d / p ≤ ((a:ℚ)+1)^2 / ((L:ℚ)^2*2^a) := by
            rw [div_le_div_iff₀ hppos (by positivity)]
            have hL2 : (L:ℚ)^2 ≤ ((a:ℚ)+1)^2 * ((d:ℚ)+2)^2 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ hLpos'.le hLt.le 2
            have s1 : (2/3:ℚ)^d * (L:ℚ)^2 ≤ ((a:ℚ)+1)^2 := by
              calc (2/3:ℚ)^d * (L:ℚ)^2 ≤ (2/3:ℚ)^d * (((a:ℚ)+1)^2 * ((d:ℚ)+2)^2) :=
                    mul_le_mul_of_nonneg_left hL2 hXnn
                _ = ((a:ℚ)+1)^2 * ((2/3:ℚ)^d * ((d:ℚ)+2)^2) := by ring
                _ ≤ ((a:ℚ)+1)^2 * 1 := mul_le_mul_of_nonneg_left hX (by positivity)
                _ = ((a:ℚ)+1)^2 := by ring
            calc (2/3:ℚ)^d * ((L:ℚ)^2 * 2^a) = ((2/3:ℚ)^d * (L:ℚ)^2) * 2^a := by ring
              _ ≤ ((a:ℚ)+1)^2 * 2^a := mul_le_mul_of_nonneg_right s1 (by positivity)
              _ ≤ ((a:ℚ)+1)^2 * p := mul_le_mul_of_nonneg_left hpa (by positivity)
          have hc : (0:ℚ) ≤ 2*((k:ℚ)+1)*(T:ℚ) := by positivity
          calc 2*((k:ℚ)+1)*(T:ℚ)*(2/3:ℚ)^d/(p:ℚ) = 2*((k:ℚ)+1)*(T:ℚ)*((2/3:ℚ)^d/(p:ℚ)) := by ring
            _ ≤ 2*((k:ℚ)+1)*(T:ℚ)*(((a:ℚ)+1)^2 / ((L:ℚ)^2*2^a)) := mul_le_mul_of_nonneg_left hkey hc
            _ = G a := by simp only [G]; ring
        have hmaps : ∀ p ∈ P, Nat.log 2 p ∈ Finset.Icc 1 A := by
          intro p hpP
          have hp' := Finset.mem_filter.mp hpP
          obtain ⟨ha1, haJ, -, -, -⟩ := key p hp'.2.1 hp'.2.2.1 hp'.2.2.2
          refine Finset.mem_Icc.mpr ⟨ha1, ?_⟩
          rw [hA, Nat.le_div_iff_mul_le (by omega)]
          exact haJ
        have hfib : ∀ a ∈ Finset.Icc 1 A,
            (∑ p ∈ P with Nat.log 2 p = a, G (Nat.log 2 p)) ≤ 32*((k:ℚ)+1)*(T:ℚ)*(A:ℚ)/(L:ℚ)^2 := by
          intro a haA
          obtain ⟨ha1, haA'⟩ := Finset.mem_Icc.mp haA
          have hconst : (∑ p ∈ P with Nat.log 2 p = a, G (Nat.log 2 p))
              = ((P.filter (fun p => Nat.log 2 p = a)).card : ℚ) * G a := by
            rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          set c := (P.filter (fun p => Nat.log 2 p = a)).card with hc
          have hsub : P.filter (fun p => Nat.log 2 p = a) ⊆
              (Finset.range (2^(a+1))).filter (fun p => p.Prime ∧ 2^a ≤ p) := by
            intro p hp
            obtain ⟨hpP, hpa⟩ := Finset.mem_filter.mp hp
            have hp' := (Finset.mem_filter.mp hpP).2.1
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp', ?_⟩
            · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
              rw [hpa] at this
              exact this
            · have := Nat.pow_log_le_self 2 (hp'.ne_zero)
              rw [hpa] at this
              exact this
          have hblk := OMA.Erdos396DigitSieve.block_count a
          have hca : a * c ≤ 2^(a+2) := (Nat.mul_le_mul_left a (Finset.card_le_card hsub)).trans hblk
          have hnat : c * (a+1)^2 ≤ 16 * A * 2^a := by
            have h4 : (a+1)^2 ≤ 4*a*a := by nlinarith
            have h5 : 2^(a+2) = 4 * 2^a := by rw [pow_add]; ring
            calc c * (a+1)^2 ≤ c * (4*a*a) := Nat.mul_le_mul_left c h4
              _ = 4*a*(a*c) := by ring
              _ ≤ 4*a*(4*2^a) := by rw [← h5]; exact Nat.mul_le_mul_left _ hca
              _ = 16*a*2^a := by ring
              _ ≤ 16*A*2^a := by gcongr
          have hq : (c:ℚ) * ((a:ℚ)+1)^2 ≤ 16 * (A:ℚ) * 2^a := by exact_mod_cast hnat
          have hLpos' : (0:ℚ) < L := by exact_mod_cast hLpos
          calc (c:ℚ) * G a = (2*((k:ℚ)+1)*(T:ℚ)) * ((c:ℚ) * ((a:ℚ)+1)^2) / ((L:ℚ)^2*2^a) := by
                simp only [G]; ring
            _ ≤ (2*((k:ℚ)+1)*(T:ℚ)) * (16 * (A:ℚ) * 2^a) / ((L:ℚ)^2*2^a) := by gcongr
            _ = 32*((k:ℚ)+1)*(T:ℚ)*(A:ℚ)/(L:ℚ)^2 := by field_simp; ring
        have hsumQ : ((∑ p ∈ P, (bad p).card : ℕ) : ℚ) ≤ (A:ℚ) * (32*((k:ℚ)+1)*(T:ℚ)*(A:ℚ)/(L:ℚ)^2) := by
          push_cast
          calc ∑ p ∈ P, ((bad p).card : ℚ) ≤ ∑ p ∈ P, G (Nat.log 2 p) := Finset.sum_le_sum hper
            _ = ∑ a ∈ Finset.Icc 1 A, ∑ p ∈ P with Nat.log 2 p = a, G (Nat.log 2 p) :=
                (Finset.sum_fiberwise_of_maps_to hmaps _).symm
            _ ≤ ∑ a ∈ Finset.Icc 1 A, 32*((k:ℚ)+1)*(T:ℚ)*(A:ℚ)/(L:ℚ)^2 := Finset.sum_le_sum hfib
            _ = (A:ℚ) * (32*((k:ℚ)+1)*(T:ℚ)*(A:ℚ)/(L:ℚ)^2) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
        have hnat2 : 64*(k+1)*B*(A*A) ≤ L*L := by
          have hJJ : 64*(k+1)*B ≤ J*J := by subst hJ; nlinarith
          calc 64*(k+1)*B*(A*A) ≤ J*J*(A*A) := Nat.mul_le_mul_right _ hJJ
            _ = (A*J)*(A*J) := by ring
            _ ≤ L*L := Nat.mul_le_mul hAJ hAJ
        have hq2 : 64*((k:ℚ)+1)*(B:ℚ)*((A:ℚ)*(A:ℚ)) ≤ (L:ℚ)*(L:ℚ) := by exact_mod_cast hnat2
        have hLpos' : (0:ℚ) < L := by exact_mod_cast hLpos
        have hfinal : ((∑ p ∈ P, (bad p).card : ℕ) : ℚ) * (B:ℚ) ≤ (T:ℚ) := by
          have hBq : (0:ℚ) ≤ B := by positivity
          calc ((∑ p ∈ P, (bad p).card : ℕ) : ℚ) * (B:ℚ)
              ≤ (A:ℚ) * (32*((k:ℚ)+1)*(T:ℚ)*(A:ℚ)/(L:ℚ)^2) * (B:ℚ) :=
                mul_le_mul_of_nonneg_right hsumQ hBq
            _ = (T:ℚ) * (32*((k:ℚ)+1)*(B:ℚ)*((A:ℚ)*(A:ℚ))) / ((L:ℚ)*(L:ℚ)) := by
                field_simp
            _ ≤ (T:ℚ) * ((L:ℚ)*(L:ℚ)) / ((L:ℚ)*(L:ℚ)) := by
                have hq3 : 32*((k:ℚ)+1)*(B:ℚ)*((A:ℚ)*(A:ℚ)) ≤ (L:ℚ)*(L:ℚ) := by
                  have : (0:ℚ) ≤ ((k:ℚ)+1)*(B:ℚ)*((A:ℚ)*(A:ℚ)) := by positivity
                  linarith
                gcongr
            _ = (T:ℚ) := by field_simp
        exact_mod_cast hfinal

private theorem low_digit {n p : ℕ} (h : ∀ j : ℕ, 1 ≤ j → 2 * (n % p ^ j) < p ^ j)
    (s : ℕ) : 2 * (n / p ^ s % p) < p := by
  have hcarry := h (s+1) (by omega)
  rw [pow_succ, Nat.mod_mul] at hcarry
  by_contra! hbad
  have hmul := Nat.mul_le_mul_left (p^s) hbad
  apply (Nat.not_lt_of_ge ?_) hcarry
  calc p^s*p ≤ p^s*(2*(n/p^s%p)) := hmul
       _ = 2*(p^s*(n/p^s%p)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R3_H4_R1.H2 := by
  classical
  intro k hk C hC
  let Q := 8 * C * (k+1)
  have hQ : 2 ≤ Q := by dsimp [Q]; nlinarith
  have hkQ : k + 1 < Q := by dsimp [Q]; nlinarith
  refine ⟨100*(k+1)*Q, Q, ?_⟩
  intro B hB
  have hQB : Q ≤ B := (le_max_left _ _).trans hB
  let M := B.factorial ^ (k+1)
  have hM : k+1 < M := calc
    k+1 < Q := hkQ
    _ ≤ B := hQB
    _ ≤ B.factorial := Nat.self_le_factorial B
    _ ≤ M := Nat.le_self_pow (by omega) _
  have hMB (p : ℕ) (hp : p.Prime) (hd : p ∣ M) : p ≤ B :=
    hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
  refine ⟨Q^2*(M+1)+Q, ?_⟩
  intro T hT
  dsimp only
  obtain ⟨S, hS, hs⟩ := OMAR1SqAux.square_sieve (M := M) (T := T) (by omega : k < B) hM hMB
  obtain ⟨E, hE, he⟩ := digit_sieve k Q B M T hQ hQB hM hMB
  apply le_trans (Nat.mul_le_mul_left C (Finset.card_le_card (t := S ∪ E) ?_))
  · exact le_trans (Nat.mul_le_mul_left C (Finset.card_union_le S E)) (by
      have hdiv : Q * (T / B) ≤ T :=
        (Nat.mul_le_mul_right (T / B) hQB).trans (Nat.mul_div_le T B)
      have hsqT : Q^2*M ≤ T := by nlinarith
      have hroot : Q * Nat.sqrt (M*T) ≤ T := by
        apply Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide) |>.mp
        calc (Q * Nat.sqrt (M*T))^2 = Q^2 * Nat.sqrt (M*T)^2 := by ring
          _ ≤ Q^2 * (M*T) := Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp (le_refl _))
          _ = (Q^2*M)*T := by ring
          _ ≤ T^2 := by simpa [sq] using Nat.mul_le_mul_right T hsqT
      have hsmall : Q * E.card ≤ T :=
        (Nat.mul_le_mul_left Q hE).trans (Nat.mul_div_le T Q)
      have hsum : Q * (T / B + Nat.sqrt (M*T) + 1) ≤ 3*T := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hsum' : 8*(C*S.card) ≤ 3*T := calc
        8*(C*S.card) ≤ 8*(C*((k+1)*(T / B + Nat.sqrt (M*T) + 1))) := by gcongr
        _ = Q*(T / B + Nat.sqrt (M*T) + 1) := by dsimp [Q]; ring
        _ ≤ _ := hsum
      have he' : 8*(C*E.card) ≤ T := by
        have hq' : 8*C ≤ Q := by dsimp [Q]; nlinarith
        calc 8*(C*E.card) = 8*C*E.card := by ring
             _ ≤ Q*E.card := Nat.mul_le_mul_right _ hq'
             _ ≤ T := hsmall
      rw [Nat.mul_add]; omega)
  · intro u hu
    obtain ⟨hu, hbad⟩ := Finset.mem_filter.mp hu
    have huT := Finset.mem_range.mp hu
    rcases hbad with ⟨i, hi, p, hp, hBp, hd⟩ | ⟨i, hi, p, hp, hBp, hpow, hd, hnc⟩
    · exact Finset.mem_union_left _ (hs u huT i hi p hp hBp hd)
    · apply Finset.mem_union_right _ (he u huT p hp hBp ?_ ?_ ?_)
      · exact (Nat.pow_le_pow_right hp.pos (Nat.le_succ _)).trans hpow
      · have hm := Nat.le_mul_of_pos_right M (by omega : 0 < u+1)
        have him : i ≤ M*(u+1)-1 := by omega
        have hmod := (Nat.modEq_iff_dvd' him).mpr hd
        rw [← show i % p = (M*(u+1)-1) % p from hmod, Nat.mod_eq_of_lt (by omega : i < p)]
        exact hi
      · exact fun s _ => low_digit hnc s
