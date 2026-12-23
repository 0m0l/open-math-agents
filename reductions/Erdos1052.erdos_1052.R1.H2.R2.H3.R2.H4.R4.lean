import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

/-!
# Large prime powers leaving the binary component

Let a be the exponent of 2 in n and write T for the prime divisors of 2^a+1.
Form Y from the odd parts of 1+q^v_q(n) for q in T. The part of Y supported
outside T exceeds 2^(a-|T|). Some exterior prime power p^v_p(Y) consequently
satisfies a < |T| + 2p^v_p(Y) and 3a < 8p^v_p(Y). The proof uses the
factorization of the unitary product and an elementary lcmUpto bound from
Kummer's carry formula for binomial coefficients.

A general multiplicity bound applies after removing the first h copies of each
exterior prime. With h=1 either an exterior prime p already satisfies
a < |T| + 4p, or some exterior p occurs at least three times, with
a < |T| + 4p^(v_p(Y)-1). The two children ask for uniform bounds in these cases.
-/

namespace BinaryLcm
open Finset Nat

/-- Each prime-power threshold between m and m+k produces a carry in the binomial coefficient. -/
theorem step {m k : ℕ} (km : k ≤ m) :
    lcmUpto (m+k) ∣ lcmUpto m * (m+k).choose k := by
  have cp : 0<(m+k).choose k := Nat.choose_pos (by omega)
  apply (Nat.factorization_le_iff_dvd (lcmUpto_ne_zero _) (Nat.mul_ne_zero (lcmUpto_ne_zero _) cp.ne')).mp
  intro p
  by_cases pp : p.Prime
  · rw [Nat.factorization_mul (lcmUpto_ne_zero _) cp.ne',Finsupp.add_apply,
        factorization_lcmUpto _ pp,factorization_lcmUpto _ pp]
    by_cases nz : m+k=0
    · simp_all
    · let b:=p.log (m+k)+1
      have h := Nat.factorization_choose' (n:=m) (k:=k) (b:=b) pp (Nat.lt_succ_self _)
      have sub : Ico (p.log m+1) b ⊆ (Ico 1 b).filter (fun i => p^i ≤ k%p^i+m%p^i) := by
        intro i im
        obtain ⟨lo,hi⟩ := mem_Ico.mp im
        have high : m<p^i := Nat.lt_pow_of_log_lt pp.one_lt (by omega)
        have limit : p^i ≤ m+k := (Nat.le_log_iff_pow_le pp.one_lt nz).mp (by dsimp [b] at hi;omega)
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hi⟩,by
          rw [Nat.mod_eq_of_lt (lt_of_le_of_lt km high),Nat.mod_eq_of_lt high]
          omega⟩
      have comp := card_le_card sub
      rw [Nat.card_Ico,←h] at comp
      dsimp only [b] at comp
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
    exact Nat.zero_le _

/-- An elementary uniform LCM estimate, using the middle binomial coefficient. -/
theorem uniform (n : ℕ) : lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> decide
    let m:=(n+1)/2
    let k:=n/2
    have mk : m+k=n := by dsimp [m,k];omega
    have km : k ≤ m := by dsimp [m,k];omega
    have mn : m<n := by dsimp [m];omega
    have kpos : 0<k := by dsimp [k];omega
    have h := step km
    rw [mk] at h
    have upper := Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (Nat.choose_pos (by omega))) h
    have hc : n.choose k ≤ 2^(2*k) := by
      by_cases eqn : n=2*k
      · rw [←eqn];exact Nat.choose_le_two_pow _ _
      · have odd : n=2*k+1 := by dsimp [k];omega
        rw [odd]
        exact Nat.choose_succ_le_two_pow _ _
    calc
      _ ≤ _ := upper
      _ ≤ 4^m * 2^(2*k) := Nat.mul_le_mul (ih m mn) hc
      _ = _ := by rw [pow_mul,show (2:ℕ)^2=4 by decide,←pow_add,mk]

end BinaryLcm

namespace BinaryProduct
open Finset

/-- Extend the prime factorization over an additional set, then split off that set. -/
theorem split {Y : ℕ} (nz : Y≠0) (T : Finset ℕ) :
    Y=(∏ p∈T,p^Y.factorization p) * ∏ p∈Y.primeFactors\T,p^Y.factorization p := by
  classical
  have base := Nat.prod_factorization_pow_eq_self nz
  rw [Nat.prod_factorization_eq_prod_primeFactors] at base
  have extend : (∏ p∈Y.primeFactors,p^Y.factorization p)=
      ∏ p∈T∪Y.primeFactors,p^Y.factorization p := by
    apply prod_subset (subset_union_right ..)
    intro p _ out
    have ze : Y.factorization p=0 := Finsupp.notMem_support_iff.mp out
    simp [ze]
  have h := prod_sdiff (s₁:=T) (s₂:=T∪Y.primeFactors) (f:=fun p => p^Y.factorization p) (subset_union_left ..)
  have seteq : (T∪Y.primeFactors)\T=Y.primeFactors\T := by
    ext v
    simp only [mem_sdiff,mem_union]
    tauto
  rw [seteq] at h
  exact base.symm.trans (extend.trans (h.symm.trans (mul_comm ..)))

/-- The part of Y supported outside the binary primes must exceed b/2^|T|. -/
theorem escape {n b Y : ℕ} (bn : b≠0) (yn : Y≠0)
    (capacity : ∀ q∈b.primeFactors, b.factorization q+Y.factorization q≤n.factorization q)
    (growth : (∏ q∈b.primeFactors,q^n.factorization q)<2^b.primeFactors.card*Y) :
    b < 2^b.primeFactors.card*(∏ p∈Y.primeFactors\b.primeFactors,p^Y.factorization p) := by
  let T:=b.primeFactors
  let I:=∏ p∈T,p^Y.factorization p
  let E:=∏ p∈Y.primeFactors\T,p^Y.factorization p
  have bp := Nat.prod_factorization_pow_eq_self bn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at bp
  have cap : b*I ≤ ∏ q∈T,q^n.factorization q := by
    calc
      b*I = (∏ p∈T,p^b.factorization p)*(∏ p∈T,p^Y.factorization p) :=
        congrArg (fun v => v*I) bp.symm
      _ = ∏ p∈T,p^(b.factorization p+Y.factorization p) := by simp [pow_add,prod_mul_distrib]
      _ ≤ _ := prod_le_prod' (fun p pm => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors pm).pos (capacity p pm))
  have yval : Y=I*E := split yn T
  change b<2^T.card*E
  have strict : b*I<(2^T.card*E)*I := calc
    _ ≤ _ := cap
    _ < 2^T.card*Y := growth
    _ = _ := by rw [yval];ac_rfl
  exact Nat.lt_of_mul_lt_mul_right strict

/-- Seventeen is enough to charge four binary exponent units per distinct binary prime. -/
theorem count {a : ℕ} (large : ∀ p∈(2^a+1).primeFactors,17≤p) :
    4*(2^a+1).primeFactors.card ≤ a := by
  let T:=(2^a+1).primeFactors
  by_cases ne : T.Nonempty
  · have h : (∏ q∈T,(16:ℕ))<∏ q∈T,q :=
      prod_lt_prod_of_nonempty (fun _ _ => by decide) (fun q qm => large q qm) ne
    rw [prod_const] at h
    have cap := Nat.le_of_dvd (Nat.succ_pos ((2:ℕ)^a)) (Nat.prod_primeFactors_dvd (2^a+1))
    change (∏ q∈T,q)≤2^a+1 at cap
    have pow : (2:ℕ)^(4*T.card)≤2^a := by rw [pow_mul];change 16^T.card≤2^a;omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow
  · change 4*T.card≤a
    simp [not_nonempty_iff_eq_empty.mp ne]

end BinaryProduct

namespace BinaryRows
open Finset

theorem inputs {n a : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (aval : a=n.factorization 2) (apos : 0<a)
    (info : ∀ q : ℕ,q.Prime → q∣2^a+1 →
      q∈n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1+q^n.factorization q).factorization 2=1) :
    let b : ℕ :=2^a+1
    let T:=b.primeFactors
    let Y:=∏ q∈T,ordCompl[2] (1+q^n.factorization q)
    0<Y ∧ (∀ q∈T,b.factorization q+Y.factorization q ≤ n.factorization q) ∧
      (∏ q∈T,q^n.factorization q)<2^T.card*Y := by
  classical
  let b : ℕ :=2^a+1
  let T:=b.primeFactors
  let f:=fun q : ℕ => 1+q^n.factorization q
  let g:=fun q => ordCompl[2] (f q)
  let Y:=∏ q∈T,g q
  change 0<Y ∧ _ ∧ _
  have bn : b≠0 := Nat.succ_ne_zero _
  have bg : 2 ≤ b := by dsimp [b]; have := Nat.two_pow_pos a;omega
  have ne : T.Nonempty := Nat.nonempty_primeFactors.mpr bg
  have qi (q : ℕ) (qm : q∈T) := info q (Nat.prime_of_mem_primeFactors qm) (Nat.dvd_of_mem_primeFactors qm)
  have yng : 0<Y := prod_pos (fun q _ => Nat.ordCompl_pos _ (by dsimp [f];omega))
  have twice (q : ℕ) (qm : q∈T) : 2*g q=f q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (f q) 2
    change 2^(f q).factorization 2 * g q=f q at h
    have k : (f q).factorization 2=1 := (qi q qm).2.2
    simpa [k] using h
  have rows : (∏ q∈T,f q)=2^T.card*Y := by
    calc
      _ = ∏ q∈T,2*g q := prod_congr rfl (fun q qm => (twice q qm).symm)
      _ = _ := by rw [prod_mul_distrib,prod_const]
  have two : 2∈n.primeFactors := by
    change 2∈n.factorization.support
    exact Finsupp.mem_support_iff.mpr (by omega)
  have out : 2∉T := fun h => (mem_erase.mp (qi 2 h).1).1 rfl
  have sub : insert 2 T⊆n.primeFactors := by
    intro p pm
    rcases mem_insert.mp pm with rfl|other
    · exact two
    · exact mem_of_mem_erase (qi p other).1
  have fromall := prod_dvd_prod_of_subset (insert 2 T) n.primeFactors f sub
  rw [prod_insert out,rows] at fromall
  have binary : f 2=b := by dsimp [f,b];rw [aval,add_comm]
  rw [binary] at fromall
  have all : (∏ q∈n.primeFactors,f q)=2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  rw [all] at fromall
  have div : b*Y∣2*n := (Nat.mul_dvd_mul_left b (dvd_mul_left Y (2^T.card))).trans fromall
  refine ⟨yng,?_,?_⟩
  · intro q qm
    have cmp := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero bn yng.ne') (Nat.mul_ne_zero (by decide) unit.2.ne')).mpr div q
    rw [Nat.factorization_mul bn yng.ne',Nat.factorization_mul (by decide : (2:ℕ)≠0) unit.2.ne',
      Finsupp.add_apply,Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,
      if_neg (Ne.symm (mem_erase.mp (qi q qm).1).1),zero_add] at cmp
    exact cmp
  · change (∏ q∈T,q^n.factorization q)<2^T.card*Y
    rw [←rows]
    exact prod_lt_prod_of_nonempty (fun q qm => pow_pos (Nat.prime_of_mem_primeFactors qm).pos _)
      (fun q _ => by dsimp [f];omega) ne

end BinaryRows

namespace BinaryCollision
open Finset

/-- Two copies in the product are accounted for by a square in one row or by distinct donors. -/
theorem explain {p : ℕ} (pr : p.Prime) (T : Finset ℕ) (f : ℕ→ℕ)
    (pos : ∀ q∈T,0<f q) (twice : 2≤(∏ q∈T,f q).factorization p) :
    (∃ q∈T,p^2∣f q) ∨ ∃ q∈T,∃ r∈T,q≠r ∧ p∣f q ∧ p∣f r := by
  classical
  by_cases sq : ∃ q∈T,p^2∣f q
  · exact Or.inl sq
  right
  let D:=T.filter (fun q => p∣f q)
  have unit (q : ℕ) (qm : q∈D) : (f q).factorization p=1 := by
    obtain ⟨mem,div⟩ := mem_filter.mp qm
    have lo:=pr.factorization_pos_of_dvd (pos q mem).ne' div
    have hi : ¬2≤(f q).factorization p := fun h => sq ⟨q,mem,(pr.pow_dvd_iff_le_factorization (pos q mem).ne').mpr h⟩
    omega
  have mass : (∏ q∈T,f q).factorization p=D.card := by
    rw [Nat.factorization_prod_apply (fun q qm => (pos q qm).ne')]
    calc
      _ = ∑ q∈D,(f q).factorization p := by
        symm
        exact sum_subset (filter_subset ..) (fun q qm out =>
          Nat.factorization_eq_zero_of_not_dvd (fun h => out (mem_filter.mpr ⟨qm,h⟩)))
      _ = ∑ _q∈D,1 := sum_congr rfl unit
      _ = _ := by simp
  rw [mass] at twice
  obtain ⟨q,qm,r,rm,neq⟩ := Finset.one_lt_card.mp twice
  exact ⟨q,(mem_filter.mp qm).1,r,(mem_filter.mp rm).1,neq,(mem_filter.mp qm).2,(mem_filter.mp rm).2⟩

end BinaryCollision

namespace BinaryLayers
open Finset Nat

theorem capped (U : Finset ℕ) (pr : ∀ p∈U,p.Prime) (e : ℕ→ℕ) (M : ℕ)
    (cap : ∀ p∈U,p^(e p) ≤ M) : (∏ p∈U,p^(e p)) ≤ lcmUpto M := by
  classical
  let V:=U.filter (fun p => e p≠0)
  have sub : V⊆U := filter_subset ..
  have eqn : (∏ p∈V,p^e p)=(∏ p∈U,p^e p) := by
    apply prod_subset sub
    intro p pm out
    have zero : e p=0 := by_contra (fun h => out (mem_filter.mpr ⟨pm,h⟩))
    simp [zero]
  have inpr : V⊆primesLE M := by
    intro p pm
    have pp:=pr p (sub pm)
    have ord : 1 ≤ e p := Nat.pos_of_ne_zero (mem_filter.mp pm).2
    have h := Nat.pow_le_pow_right pp.pos ord
    exact mem_primesLE.mpr ⟨(by simpa using h.trans (cap p (sub pm))),pp⟩
  rw [←eqn]
  calc
    _ ≤ ∏ p∈V,p^p.log M := prod_le_prod' (fun p pm => Nat.pow_le_pow_right (pr p (sub pm)).pos
      (Nat.le_log_of_pow_le (pr p (sub pm)).one_lt (cap p (sub pm))))
    _ ≤ ∏ p∈primesLE M,p^p.log M := prod_le_prod_of_subset_of_one_le' inpr
      (fun p pm _ => pow_pos (mem_primesLE.mp pm).2.pos _)
    _ = _ := (lcmUpto_eq_prod_pow_log M).symm

/-- If both every prime and every part above its first h copies are small, their
combined product cannot exceed the (h+1)-st power of the initial-segment LCM. -/
theorem layer_bound (U : Finset ℕ) (pr : ∀ p∈U,p.Prime) (e : ℕ→ℕ) (M h : ℕ)
    (small : ∀ p∈U,p ≤ M) (rest : ∀ p∈U,p^(e p-h) ≤ M) :
    (∏ p∈U,p^e p) ≤ 2^(2*(h+1)*M) := by
  have one := capped U pr (fun _ => 1) M (fun p pm => by simpa using small p pm)
  simp only [pow_one] at one
  have tail := capped U pr (fun p => e p-h) M rest
  have row (p : ℕ) (pm : p∈U) : p^e p ≤ p^h*p^(e p-h) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (pr p pm).pos (by omega)
  have le:=prod_le_prod' row
  rw [prod_mul_distrib,prod_pow] at le
  calc
    _ ≤ _ := le
    _ ≤ (4^M)^h*(4^M) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (one.trans (BinaryLcm.uniform M)) h) (tail.trans (BinaryLcm.uniform M))
    _ = _ := by
      rw [←pow_succ,←pow_mul,show (4:ℕ)=2^2 by decide,←pow_mul]
      congr 1
      ring

theorem witness {a Y : ℕ} (h : ℕ) (large : ∀ p∈(2^a+1).primeFactors,17 ≤ p)
    (escape : 2^a+1 < 2^(2^a+1).primeFactors.card * (∏ p∈Y.primeFactors\(2^a+1).primeFactors,p^Y.factorization p)) :
    let U:=Y.primeFactors\(2^a+1).primeFactors
    let k:=(2^a+1).primeFactors.card
    (∃ p∈U,a<k+2*(h+1)*p) ∨ (∃ p∈U,a<k+2*(h+1)*p^(Y.factorization p-h)) := by
  classical
  let U:=Y.primeFactors\(2^a+1).primeFactors
  let k:=(2^a+1).primeFactors.card
  let D:=2*(h+1)
  let M:=(a-k)/D
  have pos : 0<D := by dsimp [D];omega
  change (∃ p∈U,a<k+D*p) ∨ (∃ p∈U,a<k+D*p^(Y.factorization p-h))
  by_contra! no
  have small (p : ℕ) (pm : p∈U) : p ≤ M := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have bad := no.1 p pm
    change k+D*p ≤ a at bad
    rw [Nat.mul_comm];omega
  have rest (p : ℕ) (pm : p∈U) : p^(Y.factorization p-h) ≤ M := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have bad := no.2 p pm
    change k+D*p^(Y.factorization p-h) ≤ a at bad
    rw [Nat.mul_comm];omega
  have mass:=layer_bound U (fun p pm => Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1)
    (fun p => Y.factorization p) M h small rest
  have total:=lt_of_lt_of_le escape (Nat.mul_le_mul_left (2^k) mass)
  rw [←pow_add] at total
  have expo: a<k+D*M := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.lt_succ_self _).trans total)
  have kle : k ≤ a := by have z:=BinaryProduct.count large;change 4*k ≤ a at z;omega
  have budget : D*M ≤ a-k := by simpa [M,Nat.mul_comm] using Nat.div_mul_le_self (a-k) D
  omega

end BinaryLayers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2_H4_R4
open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    let a:=padicValNat 2 n
    let T:=(2^a+1).primeFactors
    let g:=fun q : ℕ => ordCompl[2] (1+q^n.factorization q)
    let Y:=∏ q∈T,g q
    let U:=Y.primeFactors\T
    (2^(a-T.card)<∏ p∈U,p^Y.factorization p) →
    (∃ p∈U,a<T.card+4*p ∧ 3*a<16*p ∧ ∃ q∈T,p∣g q) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    let a:=padicValNat 2 n
    let T:=(2^a+1).primeFactors
    let g:=fun q : ℕ => ordCompl[2] (1+q^n.factorization q)
    let Y:=∏ q∈T,g q
    let U:=Y.primeFactors\T
    (2^(a-T.card)<∏ p∈U,p^Y.factorization p) →
    (∀ p∈U,T.card+4*p ≤ a) →
    (∃ p∈U,3 ≤ Y.factorization p ∧ a<T.card+4*p^(Y.factorization p-1) ∧ 3*a<16*p^(Y.factorization p-1) ∧ a<T.card+2*p^Y.factorization p ∧ 3*a<8*p^Y.factorization p ∧
      ((∃ q∈T,p^2∣g q) ∨ ∃ q∈T,∃ r∈T,q≠r ∧ p∣g q ∧ p∣g r)) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,fun n unit nsq apos four no3 no5 mod8 => ?_⟩
  dsimp only
  intro balance info weight someR
  let a:=padicValNat 2 n
  let b : ℕ :=2^a+1
  let T:=b.primeFactors
  let g:=fun q : ℕ => ordCompl[2] (1+q^n.factorization q)
  let Y:=∏ q∈T,g q
  let U:=Y.primeFactors\T
  have av : a=n.factorization 2 := (Nat.factorization_def _ Nat.prime_two).symm
  obtain ⟨yp,capacity,growth⟩ := BinaryRows.inputs unit av apos info
  have bn : b≠0 := Nat.succ_ne_zero _
  have land (q : ℕ) (qm : q∈T) : 17 ≤ q :=
    (info q (Nat.prime_of_mem_primeFactors qm) (Nat.dvd_of_mem_primeFactors qm)).2.1
  have cut := BinaryProduct.escape (b:=b) (Y:=Y) bn yp.ne' capacity growth
  have size := BinaryProduct.count (a:=a) land
  have kle : T.card ≤ a := by change 4*T.card ≤ a at size;omega
  have total : 2^(a-T.card)<∏ p∈U,p^Y.factorization p := by
    have z : 2^a<2^T.card*(∏ p∈U,p^Y.factorization p) := (Nat.lt_succ_self _).trans cut
    have rebuild : 2^T.card*2^(a-T.card)=2^a := by rw [←pow_add];congr 1;omega
    rw [←rebuild] at z
    exact Nat.lt_of_mul_lt_mul_left z
  have alternatives := BinaryLayers.witness (Y:=Y) 1 land cut
  by_cases direct : ∃ p∈U,a<T.card+4*p
  · obtain ⟨d,dm,dbig⟩ := direct
    have dp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp dm).1
    have dy := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp dm).1
    have link : ∃ q∈T,d∣g q := (dp.prime.dvd_finsetProd_iff g).mp dy
    have dlin : 3*a<16*d := by change 4*T.card ≤ a at size;omega
    exact (hA n unit nsq apos four no3 no5 mod8 balance info weight someR total
      ⟨d,dm,dbig,dlin,link⟩).trans (le_max_left ..)
  have cap (v : ℕ) (vm : v∈U) : T.card+4*v ≤ a := Nat.le_of_not_gt (fun z => direct ⟨v,vm,z⟩)
  obtain ⟨p,pm,surplus⟩ := alternatives.resolve_left direct
  change p∈U at pm
  change a<T.card+4*p^(Y.factorization p-1) at surplus
  have pp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  have epos : 0<Y.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_sdiff.mp pm).1)
  have excess : p < p^(Y.factorization p-1) := by have z:=cap p pm;omega
  have e3 : 3 ≤ Y.factorization p := by
    by_contra! lo
    have h : Y.factorization p-1 ≤ 1 := by omega
    have z := Nat.pow_le_pow_right pp.pos h
    rw [pow_one] at z
    omega
  have prod : 2*p^(Y.factorization p-1) ≤ p^Y.factorization p := by
    calc
      _ ≤ p*p^(Y.factorization p-1) := Nat.mul_le_mul_right _ pp.two_le
      _ = _ := by rw [Nat.mul_comm,←pow_succ];congr 1;omega
  have sharp : a<T.card+2*p^Y.factorization p := by omega
  have lin : 3*a<8*p^Y.factorization p := by change 4*T.card ≤ a at size;omega
  have slin : 3*a<16*p^(Y.factorization p-1) := by change 4*T.card ≤ a at size;omega
  have expl := BinaryCollision.explain pp T g (fun q _ => Nat.ordCompl_pos _ (by positivity)) (by omega : 2 ≤ Y.factorization p)
  exact (hB n unit nsq apos four no3 no5 mod8 balance info weight someR total cap
    ⟨p,pm,e3,surplus,slin,sharp,lin,expl⟩).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2_H4_R4
