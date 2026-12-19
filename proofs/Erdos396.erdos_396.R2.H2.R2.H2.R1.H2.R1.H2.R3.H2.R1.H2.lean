import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-! Estimate the loss from deep prime divisors in a smooth progression.
For lack of a carry we first
fix the units digit, then count the residues of the next d digits.
The factor (2/3)^d allows weighting by log p / log T, so that a single
factorial bounds the entire prime sum. All logarithms are integer ones. -/

open Finset
open scoped Classical

namespace OMA.Progression396

-- Adapted from the progression count in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R2.lean
/-- One congruence can hit at most once in each full block of length q. -/
private theorem congruence_count (M T q i a : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+a) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' a he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t/q = u/q at heq
    rw [heq, hmod] at ht'
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R1.H1.lean
/-- Start with a quotient below L and append d small base-p digits. -/
private def cover (p L : ℕ) : ℕ → Finset ℕ
  | 0 => range L
  | d + 1 => image₂ (fun a b => p * a + b) (cover p L d) (range (p / 2 + 1))

private lemma cover_card (p L d : ℕ) : (cover p L d).card ≤ L * (p / 2 + 1) ^ d := by
  induction d with
  | zero => simp [cover]
  | succ d ih =>
    calc
      _ ≤ (cover p L d).card * (range (p / 2 + 1)).card := card_image₂_le _ _ _
      _ ≤ (L * (p / 2 + 1) ^ d) * (p / 2 + 1) := by
        rw [card_range]
        exact Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

private lemma mem_cover {p L n d : ℕ} (hL : n / p ^ d < L)
    (hs : ∀ r < d, 2 * ((n / p ^ r) % p) ≤ p) : n ∈ cover p L d := by
  induction d generalizing n with
  | zero => simpa [cover] using hL
  | succ d ih =>
    have hq : n / p ∈ cover p L d := by
      apply ih
      · rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      · intro r hr
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hs (r + 1) (by omega)
    have hb := hs 0 (Nat.zero_lt_succ d)
    simp only [pow_zero, Nat.div_one] at hb
    exact mem_image₂.mpr ⟨n / p, hq, n % p, mem_range.mpr (by omega), Nat.div_add_mod n p⟩

private lemma pow_upper (n : ℕ) (hn : 2 ≤ n) : n ≤ 2 ^ (2 * Nat.log 2 n) := by
  have := Nat.log_pos (by decide : 1 < 2) hn
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- Charge one log p for each multiple of p up to T. All charges fit into log(T!). -/
private lemma prime_sum (T : ℕ) (hT : 2 ≤ T) (P : Finset ℕ)
    (hP : P ⊆ T.factorial.primeFactors) :
    ∑ p ∈ P, T / p * Nat.log 2 p ≤ 2 * Nat.log 2 T * T := by
  have prime (p : ℕ) (hp : p ∈ T.factorial.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hp).1
  have val (p : ℕ) (hp : p.Prime) : T / p ≤ T.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p T < Nat.log p T + 2 by omega)]
    have h := single_le_sum (f := fun i => T / p^i) (fun i _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p T + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simpa using h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ p ∈ P, 2 ^ (T / p * Nat.log 2 p) := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ P, p ^ T.factorial.factorization p := by
      apply prod_le_prod'
      intro p hp
      have h := prime p (hP hp)
      rw [mul_comm (T/p), pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ h.ne_zero) _).trans
        (Nat.pow_le_pow_right h.pos (val p h))
    _ ≤ ∏ p ∈ T.factorial.primeFactors, p ^ T.factorial.factorization p := by
      apply prod_le_prod_of_subset_of_one_le' hP
      intro p hp _
      exact Nat.pow_pos (prime p hp).pos
    _ = T.factorial := (Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos T).ne').symm
    _ ≤ T^T := Nat.factorial_le_pow T
    _ ≤ 2^(2 * Nat.log 2 T * T) := by
      rw [pow_mul 2 (2 * Nat.log 2 T)]
      exact Nat.pow_le_pow_left (pow_upper T hT) _

/-- Enough digits to absorb the logarithmic weight and an arbitrary fixed constant. -/
private lemma ratio (p d A : ℕ) (hp : 6 ≤ p) (hd : 32 ≤ d) (ha : A ≤ d) :
    A * (d+2) * (p/2+1)^d ≤ p^d := by
  have expo : (d+2)^2 * 2^d ≤ 3^d := by
    clear ha
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      have h : (d+1+2)^2 * 2 ≤ (d+2)^2 * 3 := by nlinarith
      rw [pow_succ 2, pow_succ 3]
      calc
        _ = (d+1+2)^2 * 2 * 2^d := by ring
        _ ≤ (d+2)^2 * 3 * 2^d := Nat.mul_le_mul_right _ h
        _ = (d+2)^2 * 2^d * 3 := by ring
        _ ≤ 3^d * 3 := Nat.mul_le_mul_right _ ih
  have he := Nat.pow_le_pow_left (show 3 * (p/2+1) ≤ 2*p by omega) d
  rw [mul_pow, mul_pow] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
  calc
    _ = (A*(d+2)*2^d) * (p/2+1)^d := by ring
    _ ≤ ((d+2)^2*2^d) * (p/2+1)^d := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    _ ≤ 3^d * (p/2+1)^d := Nat.mul_le_mul_right _ expo
    _ ≤ _ := he

/-- The units digit is fixed, leaving only d digits to count modulo p^(d+1). -/
private def classes (M a T p i d : ℕ) : Finset ℕ :=
  (cover p 1 d).biUnion fun y =>
    (range T).filter fun t => M*(t+a) ≡ p*y+i+1 [MOD p^(d+1)]

private lemma mem_classes {M a T p i d t : ℕ} (ht : t < T) (hi : i < p)
    (hM : i+1 < M) (ha : 1 ≤ a)
    (hd : p ∣ M*(t+a)-1-i)
    (hs : ∀ r < d+1, 2 * ((M*(t+a)-1)/p^r % p) < p) :
    t ∈ classes M a T p i d := by
  let n := M*(t+a)-1
  let q := p^(d+1)
  have hlo : M ≤ M*(t+a) := Nat.le_mul_of_pos_right _ (by omega)
  have hn : n+1 = M*(t+a) := by dsimp [n]; omega
  have hi' : i ≤ n := by omega
  have hp : 0 < p := by omega
  have hres : n % q % p = i := by
    have hu := ((Nat.modEq_iff_dvd' hi').mpr hd).symm
    rw [Nat.mod_mod_of_dvd _ (show p ∣ q by dsimp [q]; exact dvd_pow_self p (by omega))]
    exact Eq.trans (show n % p = i % p from hu) (Nat.mod_eq_of_lt hi)
  have hy : n%q/p ∈ cover p 1 d := by
    apply mem_cover
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by rw [one_mul]; exact Nat.mod_lt _ (by positivity))
    · intro r hr
      have hpow : p^(r+1)*p ∣ q := by
        rw [← pow_succ]
        exact pow_dvd_pow p (by omega)
      rw [Nat.div_div_eq_div_mul, ← pow_succ', ← Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ hpow, Nat.mod_mul_right_div_self]
      exact (hs (r+1) (by omega)).le
  refine mem_biUnion.mpr ⟨_, hy, mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩⟩
  have he : p*(n%q/p)+i = n%q := by rw [← hres, Nat.div_add_mod]
  rw [← hn, he]
  exact Nat.ModEq.add_right _ (show n ≡ n%q [MOD q] from (Nat.mod_mod n q).symm)

private lemma classes_card (M a T p i d : ℕ) (hco : p.Coprime M) :
    (classes M a T p i d).card ≤ (p/2+1)^d * (T / p^(d+1)+1) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun y _ => congruence_count M T _ (p*y+i+1) a (hco.pow_left (d+1)))).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by simpa using cover_card p 1 d)

private lemma weighted_count {D B M T a p i : ℕ} (hB : 64*D + 160 ≤ B) (hT : 2 ≤ T)
    (hpB : B < p) (hpow : p^B ≤ T^2) (hco : p.Coprime M) :
    2 * Nat.log 2 T * D * (classes M a T p i (Nat.log p T / 2 - 1)).card ≤ T/p * Nat.log 2 p := by
  let d := Nat.log p T / 2 - 1
  let L := Nat.log 2 p
  let q := p^(d+1)
  have hp : 1 < p := by omega
  have ht := Nat.lt_pow_succ_log_self hp T
  have hex : B < (Nat.log p T + 1)*2 := by
    apply (Nat.pow_lt_pow_iff_right hp).mp
    rw [pow_mul]
    exact hpow.trans_lt (by rw [sq T, sq]; exact Nat.mul_lt_mul_of_lt_of_lt ht ht)
  have hd : 16*D + 32 ≤ d := by dsimp [d]; omega
  have hq : q ≤ T := (Nat.pow_le_pow_right (by omega : 0 < p)
    (show d+1 ≤ Nat.log p T by dsimp [d]; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have hW : Nat.log 2 T ≤ 4 * (d+2) * L := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ T := Nat.pow_log_le_self _ (by omega)
      _ ≤ p^(Nat.log p T+1) := ht.le
      _ ≤ (2^(2*L))^(Nat.log p T+1) := Nat.pow_le_pow_left (pow_upper p hp) _
      _ = 2^(2*(Nat.log p T+1)*L) := by rw [← pow_mul]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by dsimp [d]; omega))
  have hblocks : T/q+1 ≤ 2*(T/q) := by
    have := (Nat.le_div_iff_mul_le (show 0 < q by dsimp [q]; positivity)).mpr
      (show 1*q ≤ T by simpa using hq)
    omega
  have hdiv : p^d*(T/q) ≤ T/p := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
    rw [show p^d*(T/q)*p = q*(T/q) by dsimp [q]; rw [pow_succ]; ring]
    exact Nat.mul_div_le _ _
  apply (Nat.mul_le_mul_left _ (classes_card M a T p i d hco)).trans
  calc
    _ ≤ 2*(4*(d+2)*L)*D*((p/2+1)^d*(2*(T/q))) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hW))
        (Nat.mul_le_mul_left _ hblocks)
    _ = (16*D*(d+2)*(p/2+1)^d)*(T/q)*L := by ring
    _ ≤ p^d*(T/q)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (ratio p d (16*D) (by omega) (by omega) (by omega)))
    _ ≤ _ := Nat.mul_le_mul_right L hdiv

private lemma digit_sieve {C N B k M T a : ℕ} (hB : 64*(C*(k+1)) + 160 ≤ N) (hNB : N ≤ B)
    (hT : 2 ≤ T) (hk : k < B) (hM : k+1 < M) (ha : 1 ≤ a)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, C * bad.card ≤ T ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        let n := M*(t+a)-1
        p ∣ n-i → p^N ≤ T^2 →
        (∀ r < Nat.log p T / 2, 2 * (n/p^r % p) < p) → t ∈ bad := by
  let D := C*(k+1)
  let P := T.factorial.primeFactors.filter (fun p => B < p ∧ p^N ≤ T^2)
  let U (i p : ℕ) := classes M a T p i (Nat.log p T/2-1)
  let V (i : ℕ) := P.biUnion (U i)
  have bound (i : ℕ) (p : ℕ) (hp : p ∈ P) :
      2 * Nat.log 2 T * D * (U i p).card ≤ T/p * Nat.log 2 p := by
    obtain ⟨hp', hpB, hpT⟩ := mem_filter.mp hp
    have hprime := (Nat.mem_primeFactors.mp hp').1
    have hco := hprime.coprime_iff_not_dvd.mpr (fun h => hpB.not_ge (hsm p hprime h))
    exact weighted_count hB hT (hNB.trans_lt hpB) hpT hco
  have one (i : ℕ) : D * (V i).card ≤ T := by
    apply Nat.le_of_mul_le_mul_left _
      (show 0 < 2 * Nat.log 2 T from Nat.mul_pos (by decide) (Nat.log_pos (by decide) hT))
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_left _ (card_biUnion_le (s := P) (t := U i))).trans
    rw [mul_sum]
    exact (sum_le_sum (bound i)).trans (prime_sum T hT P (filter_subset _ _))
  refine ⟨(range (k+1)).biUnion V, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    rw [← mul_assoc, mul_comm (k+1) C]
    apply (Nat.mul_le_mul_left D card_biUnion_le).trans
    rw [mul_sum]
    exact (sum_le_sum (fun i _ => one i)).trans (by simp)
  · intro t ht i hi p hp hpB n hd hpow hs
    have h2 : p^2 ≤ T := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_lt_of_lt h h
      rw [← sq T, ← sq (p^2), ← pow_mul] at hh
      exact hh.not_ge ((Nat.pow_le_pow_right hp.pos (show 2*2 ≤ N by omega)).trans hpow)
    have hpt : p ≤ T :=
      (Nat.pow_one p).symm.le.trans ((Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 2)).trans h2)
    have hpP : p ∈ P :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, Nat.dvd_factorial hp.pos hpt, (Nat.factorial_pos T).ne'⟩, hpB, hpow⟩
    have hlog : 2 ≤ Nat.log p T := by
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
        (h2.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt T))
      omega
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨p, hpP, ?_⟩⟩
    exact mem_classes ht (by omega) (by omega) ha hd (fun r hr => hs r (by omega))


end OMA.Progression396

open OMA.Progression396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  classical
  intro k D hD E _
  let N := 64*(D*E*(k+1))+160
  refine ⟨N, N, by dsimp [N]; omega, ?_⟩
  intro B hNB hk M hM hsm
  refine ⟨M+2, ?_⟩
  intro T hT G hG
  obtain ⟨bad, hbad, hit⟩ := digit_sieve (C := D*E) (k := k) (a := 1) (N := N)
    le_rfl hNB (show 2 ≤ T by omega) (by omega) hM le_rfl hsm
  refine ⟨G ∩ bad, inter_subset_left, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hD
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (card_le_card inter_subset_right)).trans (hbad.trans hG)
  intro t ht hn i hi p hp hpB x hd hpN
  have htT := mem_range.mp (mem_filter.mp ht).1
  have hm := Nat.le_mul_of_pos_right M (show 0 < t+1 by omega)
  let n := M*(t+1)-1
  have he : x+i = n := by dsimp [x,n]; omega
  have hpx : p^N ≤ T^2 := by
    apply hpN.trans
    have := Nat.mul_le_mul (show M ≤ T by omega) (show t+1 ≤ T by omega)
    rw [sq T]
    dsimp [x]; omega
  -- Subtracting i removes just the units digit. Every higher digit is unchanged.
  have hi' : i < p := by omega
  have hmod : n%p = i := by
    have h := (Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr
      (show p ∣ n-i by rwa [show n-i=x by omega])
    exact Eq.trans (show n%p = i%p from h.symm) (Nat.mod_eq_of_lt hi')
  have hdv : n/p = x/p := by
    have h := Nat.mod_add_div n p
    have h' := Nat.mul_div_cancel' hd
    rw [hmod] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  by_contra! h
  apply hn
  refine mem_inter.mpr ⟨ht, hit t htT i hi p hp hpB hd hpx ?_⟩
  intro r _
  change 2 * (n/p^r % p) < p
  cases r with
  | zero => rw [pow_zero, Nat.div_one, hmod]; omega
  | succ a =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdv, Nat.div_div_eq_div_mul, ← pow_succ']
    exact h a
