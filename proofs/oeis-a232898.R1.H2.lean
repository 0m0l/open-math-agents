import OMAReductions.R_oeis_a232898_R1

open Finset
open scoped Function

namespace EvenCoverage

-- Carry-count and prime-power gluing lemmas from the parent reduction.
private lemma count_carries (p k : ℕ) (hp : p.Prime) :
    (Nat.centralBinom k).factorization p =
      ((Ico 1 (Nat.log p (k+k)+1)).filter
        (fun i => p^i ≤ k%p^i + k%p^i)).card := by
  simpa only [Nat.centralBinom, two_mul] using
    (Nat.factorization_choose' (n := k) (k := k) hp (Nat.lt_succ_self _))

private lemma mod_near_end {A B k r : ℕ} (hAB : B ≤ A)
    (hr : r < B) (h : k+B ≡ r [MOD A]) : k%A = A-B+r := by
  have htarget : (A-B+r)+B ≡ r [MOD A] := by
    have eq : (A-B+r)+B = r+A := by omega
    rw [eq]
    exact Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr (dvd_refl A))
  have hcong := Nat.ModEq.add_right_cancel' B (h.trans htarget.symm)
  change k%A = (A-B+r)%A at hcong
  rwa [Nat.mod_eq_of_lt (show A-B+r<A by omega)] at hcong

/-- The factorization includes every index in any finite set of carries. -/
private lemma lower_carries {p k : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hcarry : ∀ i ∈ S, 0 < i ∧ p^i ≤ k%p^i+k%p^i) :
    S.card ≤ (Nat.centralBinom k).factorization p := by
  rw [count_carries p k hp]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hip,hc⟩ := hcarry i hi
  have hle : p^i ≤ k+k :=
    hc.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have hl : i ≤ Nat.log p (k+k) := Nat.le_log_of_pow_le hp.one_lt hle
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hip,by omega⟩,hc⟩

private lemma carry_from_block {p k e i r : ℕ} (hp : p.Prime) (hi : e+1 ≤ i)
    (hr : r < p^e) (hk : k+p^e ≡ r [MOD p^i]) :
    p^i ≤ k%p^i+k%p^i := by
  have lepi : 2*p^e ≤ p^i := calc
    2*p^e ≤ p*p^e := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(e+1) := by ring
    _ ≤ p^i := Nat.pow_le_pow_right hp.pos hi
  rw [mod_near_end (by omega) hr hk]
  omega

private lemma modEq_primePowers {n a b : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, a ≡ b [MOD p^(n.factorization p)]) : a ≡ b [MOD n] := by
  let s := fun p : ℕ => p^(n.factorization p)
  let L := n.primeFactors.toList
  have co : L.Pairwise (Nat.Coprime on s) := by
    apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (by simpa [L] using hp))
      (Nat.prime_of_mem_primeFactors (by simpa [L] using hq)) hpq
  have eq : (L.map s).prod = n := by
    have hn' := Nat.prod_factorization_pow_eq_self hn
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hn'
    simpa [L,s] using hn'
  rw [← eq]
  apply (Nat.modEq_list_map_prod_iff co).mpr
  intro p hp
  exact h p (by simpa [L] using hp)

/-- A run of carries can use either of two leading digits, provided
the specified residue is still in the upper half at the last position. -/
private lemma odd_block {p e k r t : ℕ} (hp : p.Prime) (he : 0 < e)
    (hlo : t + p^e ≡ r % p^e [MOD p^(2*e-1)])
    (ht₁ : p^(2*e) ≤ t+t) (ht₂ : t < p^(2*e))
    (hk : k ≡ t [MOD p^(2*e)]) :
    Nat.centralBinom k + k ≡ r [MOD p^e] := by
  have hB : 0 < p^e := pow_pos hp.pos _
  have hr : r % p^e < p^e := Nat.mod_lt _ hB
  have hmid := ((hk.of_dvd (pow_dvd_pow p (by omega : 2*e-1 ≤ 2*e))).add_right (p^e)).trans hlo
  have hlow := hmid.of_dvd (pow_dvd_pow p (by omega : e ≤ 2*e-1))
  have hkr : k ≡ r [MOD p^e] := by simpa [Nat.ModEq] using hlow
  have hd : p^e ∣ Nat.centralBinom k := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mpr
    rw [← show (Ico (e+1) (2*e+1)).card = e by simp; omega]
    apply lower_carries hp
    intro i hi
    obtain ⟨hil, hiu⟩ := mem_Ico.mp hi
    refine ⟨by omega, ?_⟩
    by_cases h : i = 2*e
    · subst i
      have hval : k % p^(2*e) = t := Eq.trans hk (Nat.mod_eq_of_lt ht₂)
      rwa [hval]
    · exact carry_from_block hp hil hr (hmid.of_dvd (pow_dvd_pow p (by omega)))
  simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add hkr

/-- For each odd prime power, prescribe a residue modulo its square.
Except for the prime power 3, we can avoid any one forbidden residue. -/
private lemma odd_choice {p e : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p) (he : 0 < e)
    (r bad : ℕ) :
    ∃ t : ℕ, ((4 ≤ p ∨ 2 ≤ e) → ¬ bad ≡ t [MOD p^(2*e)]) ∧
      ∀ k : ℕ, k ≡ t [MOD p^(2*e)] → Nat.centralBinom k + k ≡ r [MOD p^e] := by
  let B := p^e
  let H := p^(2*e-1)
  let M := p^(2*e)
  let R := r % B
  have hB : 0 < B := pow_pos hp.pos _
  have hH : 0 < H := pow_pos hp.pos _
  have hR : R < B := Nat.mod_lt _ hB
  have hBH : B ≤ H := Nat.pow_le_pow_right hp.pos (by omega)
  have hMH : M = H*p := by
    dsimp [M,H]
    rw [← pow_succ, show 2*e-1+1 = 2*e by omega]
  have hdM : H ∣ M := hMH ▸ dvd_mul_right _ _
  have hmem (o : ℕ) (ho : H ∣ o) (hb : 2*(B+o) ≤ M) :
      ∀ k : ℕ, k ≡ M-(B+o)+R [MOD M] → Nat.centralBinom k + k ≡ r [MOD B] := by
    intro k hk
    let t := M-(B+o)+R
    have ht : t+B+o = M+R := by dsimp [t]; omega
    have hc : t+B ≡ R [MOD H] := calc
      t+B ≡ t+B+o [MOD H] := by
        simpa using ((Nat.modEq_zero_iff_dvd.mpr ho).add_left (t+B)).symm
      _ = M+R := ht
      _ ≡ R [MOD H] := by simpa using (Nat.modEq_zero_iff_dvd.mpr hdM).add_right R
    apply odd_block hp he hc (t := t) _ _ hk
    · change M ≤ t+t
      dsimp [t]
      omega
    · change t < M
      dsimp [t]
      omega
  have hnorm : 2*B ≤ M := by rw [hMH]; nlinarith
  let t := M-B+R
  have hsmall : t < M := by dsimp [t]; omega
  by_cases hc : (4 ≤ p ∨ 2 ≤ e) ∧ bad ≡ t [MOD M]
  · have hbig : 2*(B+H) ≤ M := by
      rcases hc.1 with h | h
      · rw [hMH]
        nlinarith [Nat.mul_le_mul_left H h]
      · have hl : B*p ≤ H := by
          dsimp [B,H]
          rw [← pow_succ]
          exact Nat.pow_le_pow_right hp.pos (by omega)
        rw [hMH]
        nlinarith [Nat.mul_le_mul_left B hp₃, Nat.mul_le_mul_left H hp₃]
    let u := M-(B+H)+R
    have hu : u < t := by dsimp [u,t]; omega
    refine ⟨u, ?_, hmem H (dvd_refl H) hbig⟩
    intro _ hb
    have htu := hc.2.symm.trans hb
    change t%M = u%M at htu
    rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (hu.trans hsmall)] at htu
    omega
  · refine ⟨t, fun h h' => hc ⟨h,h'⟩, ?_⟩
    simpa only [Nat.add_zero] using hmem 0 (dvd_zero H) (by simpa)

/-- CRT combines the odd conditions, including avoidance at at least one prime. -/
private lemma odd_part (b r bad : ℕ) (hb : Odd b) (hb₃ : 3 < b) :
    ∃ u : ℕ, ¬ bad ≡ u [MOD b^2] ∧
      ∀ k : ℕ, k ≡ u [MOD b^2] → Nat.centralBinom k+k ≡ r [MOD b] := by
  classical
  let E := fun p => b.factorization p
  let M := fun p => p^(2*E p)
  have prime (p : ℕ) (h : p ∈ b.primeFactors) := Nat.prime_of_mem_primeFactors h
  have posE (p : ℕ) (h : p ∈ b.primeFactors) : 0 < E p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [E] using h))
  have large (p : ℕ) (h : p ∈ b.primeFactors) : 3 ≤ p := by
    have hn : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
    have := (prime p h).two_le
    omega
  have ht (p : ℕ) (h : p ∈ b.primeFactors) :=
    odd_choice (prime p h) (large p h) (posE p h) r bad
  let T := fun p => if h : p ∈ b.primeFactors then (ht p h).choose else 0
  have hT (p : ℕ) (h : p ∈ b.primeFactors) :
      ((4 ≤ p ∨ 2 ≤ E p) → ¬ bad ≡ T p [MOD M p]) ∧
      ∀ k : ℕ, k ≡ T p [MOD M p] → Nat.centralBinom k+k ≡ r [MOD p^(E p)] := by
    simpa only [T, dif_pos h] using (ht p h).choose_spec
  have hM (p : ℕ) (h : p ∈ b.primeFactors) : M p ≠ 0 := pow_ne_zero _ (prime p h).ne_zero
  have co : Set.Pairwise (b.primeFactors : Set ℕ) (Nat.Coprime on M) := by
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (prime p hp) (prime q hq) hpq
  let c := Nat.chineseRemainderOfFinset T M b.primeFactors hM co
  have hd (p : ℕ) : M p ∣ b^2 := by
    dsimp [M,E]
    rw [mul_comm 2, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd b p) 2
  refine ⟨c.val, ?_, ?_⟩
  · intro hbad
    obtain ⟨p,hp⟩ := Nat.exists_factorization_lt_of_lt (by decide : 3 ≠ 0) hb₃
    have h : p ∈ b.primeFactors := by
      have hpos : b.factorization p ≠ 0 := by omega
      simpa using (Finsupp.mem_support_iff.mpr hpos)
    have hgood : 4 ≤ p ∨ 2 ≤ E p := by
      have := large p h
      by_cases h3 : p = 3
      · subst p
        have hval : (3:ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by decide)
        dsimp [E]
        omega
      · omega
    exact (hT p h).1 hgood ((hbad.of_dvd (hd p)).trans (c.prop p h))
  · intro k hk
    apply modEq_primePowers (by omega)
    intro p h
    exact (hT p h).2 k ((hk.of_dvd (hd p)).trans (c.prop p h))

/-- The prescribed block gives d binary carries. The highest bit of k
adds one further carry once k is beyond the first block. -/
private lemma binary_extra (d k r : ℕ) (hlarge : 2^(d+1+d) ≤ k)
    (hk : k+2^(d+1) ≡ r % 2^(d+1) [MOD 2^(d+1+d)]) :
    Nat.centralBinom k+k ≡ r [MOD 2^(d+1)] := by
  let j := Nat.log 2 k + 1
  have hkpos : 0 < k := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) hlarge
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge
  have hj : d+1+d < j := by dsimp [j]; omega
  have htop : 2^j ≤ k+k := by
    have h := Nat.pow_log_le_self 2 hkpos.ne'
    dsimp [j]
    rw [pow_succ]
    omega
  let S := insert j (Ico (d+2) (d+1+d+1))
  have hcard : S.card = d+1 := by
    dsimp [S]
    rw [card_insert_of_notMem (by simp; omega), Nat.card_Ico]
    omega
  have hdiv : 2^(d+1) ∣ Nat.centralBinom k := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mpr
    rw [← hcard]
    apply lower_carries Nat.prime_two
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine ⟨by omega, ?_⟩
      rwa [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)]
    · obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      exact ⟨by omega, carry_from_block Nat.prime_two (by omega)
        (Nat.mod_lt r (pow_pos (by decide) _)) (hk.of_dvd (pow_dvd_pow 2 (by omega)))⟩
  have hl := hk.of_dvd (pow_dvd_pow 2 (by omega : d+1 ≤ d+1+d))
  have hkr : k ≡ r [MOD 2^(d+1)] := by simpa [Nat.ModEq] using hl
  simpa using (Nat.modEq_zero_iff_dvd.mpr hdiv).add hkr

private lemma mixed (d b r : ℕ) (hb : Odd b) (hb₃ : 3 < b) (hr : r < 2^(d+1)*b) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (2^(d+1)*b)^2+6 ∧
      (Nat.centralBinom k+k)%(2^(d+1)*b)=r := by
  let B : ℕ := 2^(d+1)
  let D : ℕ := 2^(d+1+d)
  let R := r % B
  let bad := D-B+R
  have hB : 0 < B := pow_pos (by decide) _
  have hD : 0 < D := pow_pos (by decide) _
  have hBD : B ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
  have hR : R < B := Nat.mod_lt _ hB
  have hbad : bad < D := by dsimp [bad]; omega
  obtain ⟨u,hu,hoodd⟩ := odd_part b r bad hb hb₃
  have cop : Nat.Coprime 2 b := Nat.coprime_two_left.mpr hb
  have co : Nat.Coprime D (b^2) := (cop.pow_left _).pow_right _
  let c := Nat.chineseRemainder co bad u
  let k := c.val
  have hbin : k ≡ bad [MOD D] := c.prop.1
  have hodd : k ≡ u [MOD b^2] := c.prop.2
  have hk : k < D*b^2 := Nat.chineseRemainder_lt_mul co bad u hD.ne' (by positivity)
  have hlarge : D ≤ k := by
    by_contra! h
    have heq : k = bad := by simpa [Nat.ModEq, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hbad] using hbin
    exact hu (heq ▸ hodd)
  have hshift : k+B ≡ R [MOD D] := calc
    k+B ≡ bad+B [MOD D] := hbin.add_right B
    _ = D+R := by dsimp [bad]; omega
    _ ≡ R [MOD D] := by simp [Nat.ModEq]
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_left (d+1))).mp
    ⟨binary_extra d k r hlarge hshift, hoodd k hodd⟩
  have heq : 2*D = B^2 := by dsimp [D,B]; ring
  refine ⟨k, by omega, ?_, ?_⟩
  · change 2*k ≤ (B*b)^2+6
    rw [mul_pow, ← heq]
    nlinarith
  · exact Eq.trans hmod (Nat.mod_eq_of_lt hr)

/-- A witness table for the small moduli, checked using the factorial
formula for the central binomial coefficient. -/
private lemma from_table (n : ℕ) (w : List ℕ)
    (h : ∀ i : Fin n, let k := w[i.val]?.getD 0
      1 ≤ k ∧ 2*k ≤ n^2+6 ∧
      ((k+k).factorial / (k.factorial*k.factorial) + k)%n = i.val) (r : ℕ) (hr : r < n) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n^2+6 ∧ (Nat.centralBinom k+k)%n=r := by
  refine ⟨w[r]?.getD 0, ?_⟩
  simpa only [Nat.centralBinom, two_mul, Nat.add_choose] using h ⟨r,hr⟩

private lemma small_6 (r : ℕ) (hr : r < 6) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ 6^2+6 ∧ (Nat.centralBinom k+k)%6=r := by
  apply from_table 6 [
    6, 7, 2, 1, 12, 3] _ r hr
  decide +kernel

private lemma small_12 (r : ℕ) (hr : r < 12) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ 12^2+6 ∧ (Nat.centralBinom k+k)%12=r := by
  apply from_table 12 [
    24, 25, 4, 1, 12, 5, 6, 7, 2, 13, 16, 3] _ r hr
  decide +kernel

private lemma small_24 (r : ℕ) (hr : r < 24) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ 24^2+6 ∧ (Nat.centralBinom k+k)%24=r := by
  apply from_table 24 [
    132, 25, 4, 1, 52, 9, 18, 7, 2, 57, 58, 11, 24, 61, 8, 15, 12, 5, 6, 19, 28, 13, 16, 3] _ r hr
  decide +kernel

private lemma small_48 (r : ℕ) (hr : r < 48) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ 48^2+6 ∧ (Nat.centralBinom k+k)%48=r := by
  apply from_table 48 [
    168, 25, 26, 1, 76, 9, 18, 55, 2, 57, 58, 27, 48, 61, 8, 15, 88, 5, 6, 115, 28, 13, 16, 3,
    132, 49, 4, 75, 52, 17, 78, 7, 56, 177, 178, 11, 24, 181, 14, 87, 12, 81, 162, 19, 40, 21, 22,
    47] _ r hr
  decide +kernel

private lemma small_96 (r : ℕ) (hr : r < 96) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ 96^2+6 ∧ (Nat.centralBinom k+k)%96=r := by
  apply from_table 96 [
    168, 481, 26, 1, 340, 53, 54, 103, 2, 57, 58, 27, 48, 133, 8, 207, 496, 41, 450, 115, 28, 165,
    16, 3, 456, 97, 50, 75, 52, 17, 78, 127, 152, 177, 178, 11, 180, 229, 14, 231, 12, 89, 234,
    19, 92, 33, 30, 47, 480, 25, 242, 99, 76, 9, 18, 55, 176, 105, 106, 35, 96, 61, 10, 15, 88, 5,
    6, 451, 80, 13, 34, 23, 132, 49, 4, 171, 84, 29, 174, 7, 56, 225, 226, 179, 24, 181, 118, 87,
    208, 81, 162, 43, 40, 21, 22, 95] _ r hr
  decide +kernel

end EvenCoverage

open EvenCoverage in
theorem OMA.solution : OMA.R_oeis_a232898_R1.H2 := by
  intro n r hn heven hpow hthree _ hr
  obtain ⟨e,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  cases e with
  | zero =>
    simp only [pow_zero, one_mul] at heven
    exact False.elim ((Nat.not_even_iff_odd.mpr hb) heven)
  | succ d =>
    have hb₁ : b ≠ 1 := by
      rintro rfl
      exact hpow ⟨d+1, mul_one _⟩
    by_cases h : b = 3
    · subst b
      have hsmall : d+1 < 6 := by
        by_contra! h
        exact hthree ⟨d+1,h,rfl⟩
      have hd : d ≤ 4 := by omega
      interval_cases d
      · exact small_6 r hr
      · exact small_12 r hr
      · exact small_24 r hr
      · exact small_48 r hr
      · exact small_96 r hr
    · have hlarge : 3 < b := by obtain ⟨l,hl⟩ := hb; omega
      exact mixed d b r hb hlarge hr
