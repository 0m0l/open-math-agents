import OMAReductions.R_oeis_a190786_R1_H2_R1_H1_R1

-- Credit: @damred
/-!
Exclude the entire three-prime case. Write A = p+q-1 and δ = KA-pq.
The equation in the symmetric functions is a conic. The useful Vieta jump
gives A ∣ δ²+6-3K. Since K < p < q, this multiple of A must vanish,
which would make 3 a square modulo 9. Primality, the upper bound on p
and all of the extra exponent restrictions are unnecessary for this step.
-/

lemma A190786_vieta (K p q : ℤ) (hK : 3 ≤ K) (hk : 3 ∣ K)
    (hp : K < p) (hq : p < q) :
    (K-1)*(p^2+p+1)*(q^2+q+1) ≠ K*p^2*q^2+3 := by
  intro he
  let A := p+q-1
  let δ := K*A-p*q
  have hA : A = p+q-1 := rfl
  have hid : δ*(p+1)*(q+1) = (p-K)*(p+1)+(q-K)*(q+1)+4 := by
    dsimp [δ,A]
    linear_combination he
  have hjump : A*((K+1)*(δ+3)-6-A) = δ^2+6-3*K := by
    dsimp [δ,A]
    linear_combination he
  have hprod : (p-K)*(q-K) = K^2-K-δ := by
    dsimp [δ,A]
    ring
  have pp : 0 < p+1 := by omega
  have qq : 0 < q+1 := by omega
  have hd : 0 < δ := by
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h pp.le) qq.le
    have u := mul_pos (show 0 < p-K by omega) pp
    have v := mul_pos (show 0 < q-K by omega) qq
    omega
  have hsmall : (δ-1)*(p+1) < q-K := by
    apply lt_of_mul_lt_mul_right _ qq.le
    have h := mul_le_mul_of_nonneg_right (show p-K+1 ≤ q+1 by omega) pp.le
    nlinarith only [hid,h,pp,hp,hK]
  have hqK : δ*K < q := by
    have h := mul_le_mul_of_nonneg_left (show K ≤ p+1 by omega) (show 0 ≤ δ-1 by omega)
    nlinarith only [h,hsmall]
  have hq' : q < K^2 := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ p-K by omega) (show 0 ≤ q-K by omega)
    nlinarith only [h,hprod,hd]
  have hdK : δ < K := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ K by omega)
    nlinarith only [hqK,hq']
  have hsq : δ^2 < q := by
    nlinarith only [mul_lt_mul_of_pos_left hdK hd,hqK]
  have hl : 2*K-1 ≤ q := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_right (show p-K ≤ K by omega) (show 0 ≤ q-K by omega)
    have h2 := mul_le_mul_of_nonneg_left (show q-K ≤ K-2 by omega) (show 0 ≤ K by omega)
    nlinarith only [h1,h2,hdK,hprod]
  have hzero : (K+1)*(δ+3)-6-A = 0 := by
    have hpos : 0 ≤ A := by omega
    rcases lt_trichotomy ((K+1)*(δ+3)-6-A) 0 with h|h|h
    · have h1 := mul_le_mul_of_nonneg_left (show (K+1)*(δ+3)-6-A ≤ -1 by omega) hpos
      nlinarith only [h1,hjump,hA,sq_nonneg δ,hp,hl]
    · exact h
    · have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ (K+1)*(δ+3)-6-A by omega) hpos
      nlinarith only [h1,hjump,hA,hsq,hp,hK]
  have hn : δ^2 + 6 = 3*K := by rw [hzero] at hjump; omega
  obtain ⟨k,hk⟩ := hk
  have h9 : (δ:ZMod 9)^2 = 3 := by
    rw [hk] at hn
    have h := congrArg (fun z : ℤ => (z:ZMod 9)) hn
    push_cast at h
    have hz : (9:ZMod 9) = 0 := by decide
    linear_combination h + ((k:ZMod 9)-1)*hz
  exact (show ∀ z : ZMod 9, z^2 ≠ 3 by decide) _ h9

theorem OMA.solution : OMA.R_oeis_a190786_R1_H2_R1_H1_R1.H1 := by
  intro e p q _ _ _ _ _ hpq K hp _ _ he
  have hk : 3 ∣ K := dvd_pow_self 3 (Nat.succ_ne_zero e)
  have hK : 3 ≤ K := Nat.le_of_dvd (by unfold K; positivity) hk
  apply A190786_vieta K p q (by exact_mod_cast hK) (by exact_mod_cast hk)
    (by exact_mod_cast hp) (by exact_mod_cast hpq)
  rw [show (K:ℤ)-1 = ↑(K-1:ℕ) by rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp]
  exact_mod_cast he
