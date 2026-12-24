import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H4_R2
import Mathlib

/-! Estimate two exceptional sets in a smooth arithmetic progression.
For prime squares we sum reciprocal squares. For lack of a carry we first
fix the units digit, then count the residues of the next d digits.
The factor (2/3)^d allows weighting by log p / log T, so that a single
factorial bounds the entire prime sum. All logarithms are integer ones. -/

open Finset
open scoped Classical

namespace OMA.Progression396

-- The progression count and square sieve below are adapted from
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

private theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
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
private theorem square_sieve {M T B k a : ℕ} (ha : 1 ≤ a) (haT : a ≤ T) (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k+1)*(T/B + Nat.sqrt (M*(2*T)) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+a)-1-i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M*(2*T)) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B+j+1).Prime then
      (range T).filter (fun t => M*(t+a) ≡ i+1 [MOD (B+j+1)^2])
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
    have hm : M ≤ M*(t+a) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+a) ≤ M*(2*T) := Nat.mul_le_mul_left M (by omega)
    have hterm : 0 < M*(t+a)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*(2*T)) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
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

private lemma digit_sieve {C B k M T a : ℕ} (hB : 64*(C*(k+1)) + 160 ≤ B)
    (hT : 2 ≤ T) (hk : k < B) (hM : k+1 < M) (ha : 1 ≤ a)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, C * bad.card ≤ T ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        let n := M*(t+a)-1
        p ∣ n-i → p^B ≤ T^2 →
        (∀ r < Nat.log p T / 2, 2 * (n/p^r % p) < p) → t ∈ bad := by
  let D := C*(k+1)
  let P := T.factorial.primeFactors.filter (fun p => B < p ∧ p^B ≤ T^2)
  let U (i p : ℕ) := classes M a T p i (Nat.log p T/2-1)
  let V (i : ℕ) := P.biUnion (U i)
  have bound (i : ℕ) (p : ℕ) (hp : p ∈ P) :
      2 * Nat.log 2 T * D * (U i p).card ≤ T/p * Nat.log 2 p := by
    obtain ⟨hp', hpB, hpT⟩ := mem_filter.mp hp
    have hprime := (Nat.mem_primeFactors.mp hp').1
    have hco := hprime.coprime_iff_not_dvd.mpr (fun h => hpB.not_ge (hsm p hprime h))
    exact weighted_count hB hT hpB hpT hco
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
      exact hh.not_ge ((Nat.pow_le_pow_right hp.pos (show 2*2 ≤ B by omega)).trans hpow)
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

private lemma progression_sieve {C B k M a : ℕ} (hB : 64*(2*C*(k+1)) + 160 ≤ B)
    (hk : k < B) (hM : k+1 < M) (ha : 1 ≤ a)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, a ≤ T ∧ 4*M ≤ T ∧
      ∃ bad : Finset ℕ, C * bad.card ≤ T ∧
        ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          let n := M*(t+a)-1
          (p^2 ∣ n-i ∨ (p ∣ n-i ∧ p^B ≤ T^2 ∧
            ∀ r < Nat.log p T / 2, 2 * (n/p^r % p) < p)) → t ∈ bad := by
  let d := 2*C*(k+1)
  have hd : 2*d ≤ B := by dsimp [d]; omega
  refine ⟨(4*d)^2*(M*2) + 4*d + a + 4*M + 2, ?_⟩
  intro T hT
  have haT : a ≤ T := by omega
  have hf : 2*d*(T/B) ≤ T :=
    (Nat.mul_le_mul_right (T/B) hd).trans (Nat.mul_div_le T B)
  have hs : 4*d*Nat.sqrt (M*(2*T)) < T := by
    have hh : (4*d*Nat.sqrt (M*(2*T)))^2 < T^2 := by
      rw [mul_pow]
      calc
        _ ≤ (4*d)^2 * (M*(2*T)) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ = (4*d)^2 * (M*2) * T := by simp only [Nat.mul_assoc]
        _ < T^2 := by
          rw [sq T]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact lt_of_not_ge (fun he => (not_le_of_gt hh) (Nat.pow_le_pow_left he 2))
  obtain ⟨S, hS, hitS⟩ := square_sieve ha haT hk hM hsm
  obtain ⟨U, hU, hitU⟩ := digit_sieve hB (show 2 ≤ T by omega) hk hM ha hsm
  refine ⟨haT, by omega, S ∪ U, ?_, ?_⟩
  · have hs' : 2*C*S.card ≤ T := by
      apply (Nat.mul_le_mul_left _ hS).trans
      rw [← Nat.mul_assoc]
      change d * (T / B + Nat.sqrt (M*(2*T)) + 1) ≤ T
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_assoc] at hf hs
      omega
    apply (Nat.mul_le_mul_left C (card_union_le S U)).trans
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hs' hU
    omega
  · intro t ht i hi p hp hpB n hbad
    rcases hbad with hsq | ⟨hdv, hpow, hsml⟩
    · exact mem_union_left _ (hitS t ht i hi p hp hpB hsq)
    · exact mem_union_right _ (hitU t ht i hi p hp hpB hdv hpow hsml)

end OMA.Progression396

open OMA.Progression396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H4_R2.H2 := by
  classical
  intro k A _ hA
  let B := 64*(2*A*(k+1)) + 160 + k
  let e := (k+1)*(k+1)+1
  let M := B.factorial^e
  have hk : k+1 < B := by dsimp [B]; omega
  have hM : k+1 < M := by
    apply hk.trans_le
    exact (Nat.self_le_factorial B).trans ((Nat.pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (Nat.factorial_pos B) (show 1 ≤ e by dsimp [e]; omega)))
  have hsm (p : ℕ) (hp : p.Prime) (hd : p ∣ M) : p ≤ B :=
    hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
  obtain ⟨T₀, hT₀⟩ := progression_sieve (C := A) (B := B) (k := k) (M := M)
    (a := k+2) (by dsimp [B]; omega) (by omega) hM (by omega) hsm
  refine ⟨B, B, T₀, by omega, by omega, ?_⟩
  intro T hT
  obtain ⟨haT, hMT, bad, hbad, hit⟩ := hT₀ T hT
  apply (Nat.le_div_iff_mul_le hA).mpr
  rw [mul_comm]
  apply le_trans _ hbad
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨htt, p, i, hp, hpB, hi, h⟩ := mem_filter.mp ht
  have htT := mem_range.mp htt
  rw [add_assoc t k 2] at h
  apply hit t htT i hi p hp hpB
  rcases h with h | ⟨hd, hpow, hn⟩
  · exact Or.inl h
  refine Or.inr ⟨hd, hpow.trans ?_, ?_⟩
  · calc
      _ ≤ 2 * (M*(2*T)) := Nat.mul_le_mul_left 2
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left M (by omega)))
      _ = 4*M*T := by ring
      _ ≤ T^2 := by rw [sq T]; exact Nat.mul_le_mul_right _ hMT
  · intro r _
    exact lt_of_not_ge (fun h => hn ⟨r,h⟩)
