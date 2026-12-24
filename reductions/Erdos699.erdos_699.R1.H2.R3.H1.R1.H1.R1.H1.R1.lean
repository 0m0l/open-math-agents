import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1

-- Reduction Erdos699.erdos_699.R1.H2.R3.H1.R1.H1.R1.H1.R1 of step Erdos699.erdos_699.R1.H2.R3.H1.R1.H1.R1.H1
-- Credit: @minimumnz

namespace OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H1_R1

/- A counterexample would force each prime power dividing M = n/2 - 1
to divide one of j, j-1, j-2. If any of those three classes is empty,
the two neighbouring moduli force an exact quadratic equation.
In the remaining case we obtain a stronger cubic size bound as well. -/

-- Thin quadratic exceptional family for the complementary index k.
def H1 : Prop :=
  ∀ a j k M : ℕ, 4 ≤ a → 4 < j → j < k → j+k = 2^(2*a) → j+k = 2*M+2 →
    3*(k*(k-1)) = 2*((2*M+1)*M) →
    ∃ p b c : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < b ∧ 0 < c ∧
      (j+k)%p^b < 3%p^b ∧ (j+k)%p^c < j%p^c

-- All three residue classes represented by primes above three.
def H2 : Prop :=
  ∀ a j k M : ℕ, 4 ≤ a → 4 < j → j < k → j+k = 2^(2*a) → j+k = 2*M+2 →
    2*M+1 ∣ 3*j*(j-1) → (2*M+1)*M ∣ 3*(j*(j-1)*(j-2)) →
    (2*M+1)*M ≤ 3*(j*(j-1)*(j-2)) →
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ M ∧ p ∣ j) →
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ M ∧ p ∣ j-1) →
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ M ∧ p ∣ j-2) →
    ∃ p b c : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < b ∧ 0 < c ∧
      (j+k)%p^b < 3%p^b ∧ (j+k)%p^c < j%p^c

-- Every prime power above 3 dividing either neighbour forces j into
-- the initial segment ending at that neighbour's residue.
lemma lock {n j p a r : ℕ} (hp : p.Prime) (ha : 0 < a) (hp3 : 3 ≤ p)
    (hpow : 3 < p^a) (hr : r < 3) (hn : n ≡ r [MOD p^a])
    (nc : ¬∃ q b c : ℕ, q.Prime ∧ 3 ≤ q ∧ 0 < b ∧ 0 < c ∧
      n%q^b < 3%q^b ∧ n%q^c < j%q^c) :
    j%p^a ≤ r := by
  have h : n%p^a = r := Eq.trans hn (Nat.mod_eq_of_lt (hr.trans hpow))
  by_contra! bad
  exact nc ⟨p,a,a,hp,hp3,ha,ha,by rw [h,Nat.mod_eq_of_lt hpow]; exact hr,by rwa [h]⟩

lemma prevLock {n j k m : ℕ} (hn : n = 2*m+2) (hk : j+k=n)
    (nc : ¬∃ q b c : ℕ, q.Prime ∧ 3 ≤ q ∧ 0 < b ∧ 0 < c ∧
      n%q^b < 3%q^b ∧ n%q^c < j%q^c) :
    2*m+1 ∣ 3*j*(j-1) ∧ 2*m+1 ∣ 3*j*k ∧ 2*m+1 ∣ 3*k*(k-1) := by
  simp only [Nat.dvd_iff_prime_pow_dvd_dvd _ (2*m+1)]
  have all (p a : ℕ) (hp : p.Prime) (hd : p^a ∣ 2*m+1) :
      p^a ∣ 3 ∨ (p^a ∣ j ∧ p^a ∣ k-1) ∨ (p^a ∣ j-1 ∧ p^a ∣ k) := by
    by_cases h : a = 0
    · left; simp [h]
    have p3 : 3 ≤ p := by
      have hpd := (dvd_pow_self p h).trans hd
      by_contra! low
      rw [show p=2 by have := hp.two_le; omega] at hpd
      omega
    have pa := Nat.le_self_pow h p
    by_cases he : p^a = 3
    · exact .inl (he ▸ dvd_refl _)
    have e : n ≡ 1 [MOD p^a] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr (by rwa [show n-1=2*m+1 by omega])).symm
    have hj := lock hp (Nat.pos_of_ne_zero h) p3 (by omega) (by decide) e nc
    have hn0 := Nat.zero_le (j%p^a)
    have hm : j%p^a=0 ∨ j%p^a=1 := by omega
    have hsub (x : ℕ) (hx : x%p^a=1) : p^a ∣ x-1 := by
      have : 0 < x := by by_contra! hn; rw [show x=0 by omega, Nat.zero_mod] at hx; omega
      apply (Nat.modEq_iff_dvd' this).mp
      exact (show x ≡ 1 [MOD p^a] from hx.trans (Nat.mod_eq_of_lt (by omega)).symm).symm
    have hsum : (j+k)%p^a = 1 := by rw [hk];exact Eq.trans e (Nat.mod_eq_of_lt (by omega))
    rw [Nat.add_mod] at hsum
    rcases hm with hj0 | hj1
    · rw [hj0,zero_add,Nat.mod_mod] at hsum
      exact .inr (.inl ⟨Nat.dvd_of_mod_eq_zero hj0, hsub k hsum⟩)
    · have k0 : p^a ∣ k := by
        have h1 : j ≡ 1 [MOD p^a] := hj1.trans (Nat.mod_eq_of_lt (by omega)).symm
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel h1
          (by rw [hk,add_zero];exact e : j+k ≡ 1+0 [MOD p^a]))
      exact .inr (.inr ⟨hsub j hj1,k0⟩)
  refine ⟨?_,?_,?_⟩ <;> intro p a hp hd <;>
    rcases all p a hp hd with h|⟨h,g⟩|⟨h,g⟩ <;>
    first | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
          | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
          | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g _) _
          | exact dvd_mul_of_dvd_right h _
          | exact dvd_mul_of_dvd_right g _

lemma residue {x r b : ℕ} (hr : r ≤ x) (h : x%b=r) (hb : r < b) : b ∣ x-r :=
  (Nat.modEq_iff_dvd' hr).mp (Eq.trans (Nat.mod_eq_of_lt hb) h.symm)

lemma splitM {n j k m : ℕ} (hn : n = 2*m+2) (hk : j+k=n) (hj : 4<j) (hj2 : 2*j<n)
    (hm : m%8=7) (hm3 : m%3=1)
    (nc : ¬∃ q b c : ℕ, q.Prime ∧ 3 ≤ q ∧ 0 < b ∧ 0 < c ∧
      n%q^b < 3%q^b ∧ n%q^c < j%q^c) :
    m ∣ j*(j-1)*(j-2) ∧
    (m ∣ j*(j-1) ∨ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ p ∣ j-2) ∧
    (m ∣ j*k ∨ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ p ∣ j-1) ∧
    (m ∣ k*(k-1) ∨ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ p ∣ j) := by
  have all (p a : ℕ) (hp : p.Prime) (hd : p^a ∣ m) (ha : a ≠ 0) :
      3 < p ∧ p ∣ m ∧
      ((p^a ∣ j ∧ p^a ∣ k-2) ∨ (p^a ∣ j-1 ∧ p^a ∣ k-1) ∨ (p^a ∣ j-2 ∧ p^a ∣ k)) := by
    have pd := (dvd_pow_self p ha).trans hd
    have h3 : 3 < p := by
      by_contra! low
      have := hp.two_le
      interval_cases p <;> omega
    have big := h3.trans_le (Nat.le_self_pow ha p)
    have en : n ≡ 2 [MOD p^a] :=
      ((Nat.modEq_iff_dvd' (by omega : 2 ≤ n)).mpr
        (by rw [show n-2=2*m by omega]; exact dvd_mul_of_dvd_right hd _)).symm
    have small := lock hp (Nat.pos_of_ne_zero ha) h3.le big (by decide) en nc
    have hj0 := Nat.zero_le (j%p^a)
    have both (r : ℕ) (hr : r ≤ 2) (he : j%p^a = r) : p^a ∣ j-r ∧ p^a ∣ k-(2-r) := by
      have je : j ≡ r [MOD p^a] := Eq.trans he (Nat.mod_eq_of_lt (by omega)).symm
      have ke : k ≡ 2-r [MOD p^a] := Nat.ModEq.add_left_cancel je (by
        rw [hk, Nat.add_sub_of_le hr]; exact en : j+k ≡ r+(2-r) [MOD p^a])
      exact ⟨residue (by omega) he (by omega),
        (Nat.modEq_iff_dvd' (by omega : 2-r ≤ k)).mp ke.symm⟩
    refine ⟨h3,pd,?_⟩
    rcases (show j%p^a=0 ∨ j%p^a=1 ∨ j%p^a=2 by omega) with h|h|h
    · exact .inl (both 0 (by decide) h)
    · exact .inr (.inl (both 1 (by decide) h))
    · exact .inr (.inr (both 2 (by decide) h))
  constructor
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hd
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨_,_,h⟩ := all p a hp hd ha
    rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  refine ⟨?_,?_,?_⟩ <;> apply or_iff_not_imp_right.mpr <;> intro bad <;>
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr <;> intro p a hp hd <;>
    by_cases ha : a = 0
  all_goals try simp [ha]
  all_goals
    obtain ⟨h3,pd,h⟩ := all p a hp hd ha
    rcases h with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
    all_goals
      first | exact dvd_mul_of_dvd_left h _
            | exact dvd_mul_of_dvd_right h _
            | exact dvd_mul_of_dvd_left g _
            | exact dvd_mul_of_dvd_right g _
            | exact False.elim (bad ⟨p,hp,h3,pd,(dvd_pow_self p ha).trans h⟩)

lemma productEq {j k m x : ℕ} (hn : j+k=2*m+2) (hm : 127 ≤ m)
    (pos : 0 < x) (small : x ≤ j*k) (hd : (2*m+1)*m ∣ 3*x) :
    3*x = (2*m+1)*m := by
  have hsq : j*k ≤ (m+1)^2 := by
    have e := congrArg (fun n : ℕ => n^2) hn
    have w : 2*j*k ≤ j^2+k^2 := by
      exact_mod_cast (show 2*(j:ℤ)*k ≤ (j:ℤ)^2+(k:ℤ)^2 by nlinarith [sq_nonneg ((j:ℤ)-k)])
    nlinarith
  obtain ⟨c,hc⟩ := hd
  have hl : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hc; omega)
  have hu : c < 2 := by
    by_contra! h
    have b := Nat.mul_le_mul_left ((2*m+1)*m) h
    nlinarith [Nat.mul_le_mul_right m hm]
  rw [hc, show c=1 by omega, mul_one]

lemma central {j k m : ℕ} (hn : j+k=2*m+2) (hm : m%8 = 7)
    (eq : 3*(j*k) = (2*m+1)*m) : False := by
  have tab : ∀ a b : Fin 8, (a.val + b.val)%8 = 0 → (3*(a.val*b.val))%8 ≠ 1 := by decide
  apply tab ⟨j%8,Nat.mod_lt _ (by decide)⟩ ⟨k%8,Nat.mod_lt _ (by decide)⟩
  · change (j%8 + k%8)%8 = 0
    rw [← Nat.add_mod, hn]; omega
  · change 3*(j%8*(k%8))%8 = 1
    have he := congrArg (fun t : ℕ => t%8) eq
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, hm] at he ⊢
    exact he

lemma lastEq {j k m : ℕ} (hn : j+k=2*m+2) (hj : 4 < j) (hk : j < k)
    (odd : m%8 = 7) (hd : (2*m+1)*m ∣ 3*(k*(k-1))) :
    3*(k*(k-1)) = 2*((2*m+1)*m) ∨ 3*(k*(k-1)) = 4*((2*m+1)*m) := by
  obtain ⟨c,hc⟩ := hd
  have hk' : 0 < k-1 := by omega
  have lo : 0 < c := by
    by_contra! h
    have : 0 < k := by omega
    have hpos : 0 < 3*(k*(k-1)) := by positivity
    rw [show c=0 by omega,mul_zero] at hc; omega
  have hi : c < 6 := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left ((2*m+1)*m) h
    have h2 := Nat.mul_le_mul (show k ≤ 2*m by omega) (show k-1 ≤ 2*m by omega)
    nlinarith
  have par : c%2 = 0 := by
    have he := congrArg (fun t : ℕ => t%2) hc
    have h1 : (2*m+1)%2=1 := by omega
    have h2 : m%2=1 := by omega
    rw [Nat.mul_mod _ c, Nat.mul_mod (2*m+1), h1,h2] at he
    rw [Nat.mul_mod 3, Nat.mul_mod k] at he
    rcases (show k%2=0 ∧ (k-1)%2=1 ∨ k%2=1 ∧ (k-1)%2=0 by omega) with ⟨h,g⟩|⟨h,g⟩ <;>
      rw [h,g] at he <;> omega
  rcases (show c=2 ∨ c=4 by omega) with h|h
  · left; rw [hc,h,mul_comm _ 2]
  · right; rw [hc,h,mul_comm _ 4]

-- The second possible multiplier would make 3 a square modulo 4M+1.
lemma excludeFour {k m : ℕ} (hm : m%3 = 1) (hk : 1 ≤ k)
    (eq : 3*(k*(k-1)) = 4*((2*m+1)*m)) : False := by
  have he : 3*((k:ℤ)*(k-1)) = 4*((2*m+1)*m) := by
    have hx : (3:ℤ)*(↑k*↑(k-1:ℕ)) = 4*((2*↑m+1)*↑m) := by exact_mod_cast eq
    rwa [Nat.cast_sub hk, Nat.cast_one] at hx
  have mod : (3:ℤ) ≡ (3*(2*(k:ℤ)-1))^2 [ZMOD (↑(4*m+1:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨6*(4*m+1:ℤ),?_⟩
    push_cast
    linear_combination 12*he
  have js := jacobiSym.mod_left' mod
  have j3 : jacobiSym 3 (4*m+1) = -1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four'
      (a := 3) (b := 4*m+1) (by decide) (by omega)
    push_cast at h
    rw [h, jacobiSym.mod_left, show ((4*(m:ℤ)+1)%((3:ℕ):ℤ)) = 2 by omega]
    rw [jacobiSym.at_two (by decide)]
    decide
  rw [j3, jacobiSym.pow_left] at js
  nlinarith [sq_nonneg (jacobiSym (3*(2*(k:ℤ)-1)) (4*m+1))]
theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro quad mixed a j ha hj hsmall _ _ _
  change ∃ p b c : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < b ∧ 0 < c ∧
    (2^(2*a))%p^b < 3%p^b ∧ (2^(2*a))%p^c < j%p^c
  let k := 2^(2*a)-j
  let M := 2^(2*a-1)-1
  have eq : j+k = 2^(2*a) := by unfold k; omega
  have big : 256 ≤ (2:ℕ)^(2*a) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 2*a)
  have hn : j+k = 2*M+2 := by
    unfold M
    have h : 2^(2*a) = 2^(2*a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have hm : M%8 = 7 := by
    have h : 16 ∣ 2^(2*a) := pow_dvd_pow 2 (by omega : 4 ≤ 2*a)
    omega
  have h3 : M%3 = 1 := by
    have he : 2^(2*a) ≡ 1 [MOD 3] := by
      rw [pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow a
    change 2^(2*a)%3 = 1%3 at he
    omega
  have hc : Nat.Coprime (2*M+1) M := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h2 2)).mpr h1
    exact hp.not_dvd_one this
  have jk : j < k := by omega
  rw [← eq]
  by_contra nc
  obtain ⟨h0,h1,h2⟩ := prevLock hn rfl nc
  obtain ⟨hM,d0,d1,d2⟩ := splitM hn rfl hj (by omega) hm h3 nc
  have merge (x : ℕ) (h : 2*M+1 ∣ 3*x) (d : M ∣ x) : (2*M+1)*M ∣ 3*x :=
    hc.mul_dvd_of_dvd_of_dvd h (dvd_mul_of_dvd_right d _)
  rw [mul_assoc] at h1 h2
  have h0' := h0
  rw [mul_assoc] at h0'
  rcases d0 with d|d
  · have e := productEq hn (by omega) (Nat.mul_pos (by omega : 0 < j) (by omega : 0 < j-1))
      (Nat.mul_le_mul_left j (by omega)) (merge _ h0' d)
    have he := congrArg (fun z : ℕ => z%2) e
    have h : (2*M+1)%2 = 1 := by omega
    have o : M%2 = 1 := by omega
    rw [Nat.mul_mod (2*M+1),h,o,Nat.mul_mod 3,Nat.mul_mod j] at he
    rcases (show j%2=0 ∧ (j-1)%2=1 ∨ j%2=1 ∧ (j-1)%2=0 by omega) with ⟨r,s⟩|⟨r,s⟩ <;>
      rw [r,s] at he <;> omega
  rcases d1 with g|g
  · exact central hn hm (productEq hn (by omega) (Nat.mul_pos (by omega : 0 < j) (by omega : 0 < k))
      le_rfl (merge _ h1 g))
  rcases d2 with w|w
  · rcases lastEq hn hj jk hm (merge _ h2 w) with z|z
    · exact nc (quad a j k M ha hj jk eq hn z)
    · exact excludeFour h3 (by omega) z
  have cubic := merge _ (by rw [← mul_assoc 3]; exact dvd_mul_of_dvd_left h0' _) hM
  have p1 : 0 < j-1 := by omega
  have p2 : 0 < j-2 := by omega
  exact nc (mixed a j k M ha hj jk eq hn h0 cubic (Nat.le_of_dvd (by positivity) cubic) w g d)
end OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H1_R1
