import OMAStatements.S_oeis_a092671

-- Credit: @JohannesDav
-- uses note #582518

namespace EgyptianMass

def harm (m : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 m, (1:ℚ) / j

def oddPrimes (m : ℕ) : Finset ℕ := (Finset.Icc 3 m).filter Nat.Prime

def numOther (m p : ℕ) := ((oddPrimes m).erase p).card

def scale (k : ℕ) := 2^k.log2

private theorem scale_pos (k : ℕ) : 0 < scale k := by simp [scale]
private theorem scale_mono {a b : ℕ} (h : a ≤ b) : scale a ≤ scale b :=
  Nat.pow_le_pow_right (by decide) (by
    by_cases ha : a = 0
    · simp [ha]
    · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le ha).trans h))
private theorem lt_twice_scale (k : ℕ) : k < 2 * scale k := by
  simpa [scale, pow_succ, Nat.mul_comm] using Nat.lt_log2_self (n:=k)

private theorem harm_nonneg (m : ℕ) : 0 ≤ harm m := by
  unfold harm
  positivity

private theorem harm_bound (m : ℕ) : harm m ≤ (m:ℚ) / 5 + 2 := by
  induction m with
  | zero => norm_num [harm]
  | succ m ih =>
    have hrec : harm (m+1) = harm m + 1/((m:ℚ)+1) := by
      unfold harm
      have hh : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
        ext x
        simp
        omega
      rw [hh, Finset.sum_insert (by simp)]
      simp [add_comm]
    rw [hrec]
    by_cases hm : m < 4
    · interval_cases m <;> decide +kernel
    · have hv : (5:ℚ) ≤ (m:ℚ)+1 := by exact_mod_cast (show 5 ≤ m+1 by omega)
      have hr : (1:ℚ)/((m:ℚ)+1) ≤ 1/5 := by gcongr
      push_cast
      linarith

private theorem oddPrimes_bound (m : ℕ) : (oddPrimes m).card ≤ m/3+1 := by
  rw [← Finset.card_range (m/3+1)]
  apply Finset.card_le_card_of_injOn (s := oddPrimes m) (t := Finset.range (m/3+1))
    (fun q => if q = 3 then 0 else q / 3)
  · intro q hq
    change q ∈ oddPrimes m at hq
    change (if q = 3 then 0 else q/3) ∈ Finset.range _
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hq
    simp only [Finset.mem_range]
    split <;> omega
  · intro q hq r hr h
    change q ∈ oddPrimes m at hq
    change r ∈ oddPrimes m at hr
    change (if q = 3 then 0 else q/3) = (if r=3 then 0 else r/3) at h
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hq hr
    have ho {u : ℕ} (hu : u.Prime) (hl : 3 ≤ u) : u % 2 = 1 :=
      Nat.odd_iff.mp (hu.odd_of_ne_two (by omega))
    have ht {u : ℕ} (hu : u.Prime) (hl : 3 ≤ u) (hne : u ≠ 3) : u % 3 ≠ 0 := by
      intro eq
      have hd := (Nat.dvd_prime hu).mp (Nat.dvd_of_mod_eq_zero eq : 3 ∣ u)
      omega
    have oq := ho hq.2 hq.1.1
    have ore := ho hr.2 hr.1.1
    by_cases hq3 : q=3 <;> by_cases hr3 : r=3 <;> simp [hq3,hr3] at h
    all_goals first | omega | (have := ht hq.2 hq.1.1 hq3; have := ht hr.2 hr.1.1 hr3; omega)

private theorem coarse_bound {m : ℕ} (hm : 8 ≤ m) :
    harm m / (m + 1 : ℕ) + (((oddPrimes m).card:ℚ)+1)/scale m < 1 := by
  by_cases hlarge : 64 ≤ m
  · have hpos : (0:ℚ) < m := by positivity
    have hm64 : (64:ℚ) ≤ m := by exact_mod_cast hlarge
    have hscale : (m:ℚ) / 2 ≤ scale m := by
      have : m < 2*scale m := lt_twice_scale m
      have hh : (m:ℚ) < 2*(scale m:ℚ) := by exact_mod_cast this
      linarith
    have hcard := oddPrimes_bound m
    have hn : 3 * (oddPrimes m).card ≤ m + 3 := by omega
    have hcount : (3:ℚ) * (oddPrimes m).card ≤ m+3 := by exact_mod_cast hn
    calc
      _ ≤ ((m:ℚ)/5+2)/m + ((m:ℚ)/3+2)/(m/2) := by
        push_cast
        apply add_le_add
        · gcongr
          · exact harm_bound m
          · linarith
        · apply div_le_div₀ (by positivity) (by linarith) (by positivity) hscale
      _ < 1 := by
        field_simp
        nlinarith
  · have tab : ∀ j : Fin 64, 8 ≤ j.val →
        harm j.val / (j.val + 1 : ℕ) + (((oddPrimes j.val).card:ℚ)+1)/scale j.val < 1 := by
      decide +kernel
    exact tab ⟨m,by omega⟩ hm

def extra (m p e : ℕ) : ℚ :=
  if p ≠ 2 ∧ 2 ≤ e then 1/(scale (max m p):ℚ) else 0

private theorem extra_le {m p e : ℕ} : extra m p e ≤ 1/(scale m:ℚ) := by
  unfold extra
  split
  · have hs : (0:ℚ) < scale m := by exact_mod_cast scale_pos m
    have hn := scale_mono (Nat.le_max_left m p)
    gcongr
  · positivity

private theorem mass_small : ∀ m : Fin 8, ∀ p : Fin 32, ∀ e : Fin 5,
    2 ≤ m.val → p.val.Prime → 0 < e.val → m.val < p.val^e.val → p.val^e.val < 32 →
    ¬p.val ∣ m.val → ¬(m.val=7 ∧ p.val=2 ∧ p.val^e.val=8) →
    harm m.val/(p.val^e.val:ℕ) + (numOther m.val p.val:ℚ)/scale (p.val^e.val-1) +
      extra m.val p.val e.val < 1 := by decide +kernel

theorem mass_bound {m p e : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (he : 0 < e)
    (hP : m < p^e) (hcop : ¬p ∣ m) (hex : ¬(m=7 ∧ p=2 ∧ p^e=8)) :
    harm m/(p^e:ℕ) + (numOther m p:ℚ)/scale (p^e-1) + extra m p e < 1 := by
  have hcount : numOther m p ≤ (oddPrimes m).card :=
    Finset.card_le_card (Finset.erase_subset _ _)
  have hnum : (numOther m p:ℚ) ≤ (oddPrimes m).card := by exact_mod_cast hcount
  have hs := scale_pos m
  have hs' : 0 < (scale m:ℚ) := by exact_mod_cast hs
  by_cases hbig : 8 ≤ m
  · calc
      _ ≤ harm m/(m+1:ℕ) + ((oddPrimes m).card:ℚ)/scale m + 1/(scale m:ℚ) := by
        have hz := harm_nonneg m
        have hden : m+1 ≤ p^e := by omega
        have hsc := scale_mono (show m ≤ p^e-1 by omega)
        apply add_le_add _ extra_le
        gcongr
      _ = _ := by rw [add_div]; ring
      _ < 1 := coarse_bound hbig
  · by_cases hwide : 32 ≤ p^e
    · have hh := harm_bound m
      have hz := harm_nonneg m
      have h7 : (m:ℚ) ≤ 7 := by exact_mod_cast (show m ≤ 7 by omega)
      have h' : (16:ℕ) ≤ scale (p^e-1) := scale_mono (a:=16) (by omega)
      have h'' : (2:ℕ) ≤ scale m := scale_mono (a:=2) hm
      have hcard := oddPrimes_bound m
      have hq : numOther m p ≤ 3 := by omega
      have hh7 : harm m ≤ 7 := by linarith
      have hqr : (numOther m p:ℚ) ≤ 3 := by exact_mod_cast hq
      have hsr : (16:ℚ) ≤ scale (p^e-1) := by exact_mod_cast h'
      have hpr : (32:ℚ) ≤ ((p^e:ℕ):ℚ) := by exact_mod_cast hwide
      have hsr' : (2:ℚ) ≤ scale m := by exact_mod_cast h''
      calc
        _ ≤ (7:ℚ)/32+3/16+1/2 := by
          apply add_le_add _ (extra_le.trans (by gcongr))
          gcongr
        _ < 1 := by norm_num
    · have h2 := hp.two_le
      have hpp : p ≤ p^e := Nat.le_self_pow he.ne' p
      have he5 : e < 5 := by
        by_contra! h
        have := calc (32:ℕ) = 2^5 := by decide
                     _ ≤ p^5 := Nat.pow_le_pow_left h2 _
                     _ ≤ p^e := Nat.pow_le_pow_right hp.pos h
        omega
      exact mass_small ⟨m,by omega⟩ ⟨p,by omega⟩ ⟨e,he5⟩ hm hp he hP (Nat.lt_of_not_ge hwide) hcop hex
end EgyptianMass

namespace EgyptianClearing

/-- Split off one odd prime power with a user-chosen dyadic scale. -/
private theorem split_one (N : ℤ) {A M Q v : ℕ}
    (hA : 0 < A) (hQ : 0 < Q) (hv : 0 < v) (hM : M ∣ A)
    (hcop : Nat.Coprime ((A/M)*v) Q) :
    ∃ c : ℕ, c < Q ∧ ∃ w : ℤ,
      (N : ℚ) / (A * Q * v) = (c : ℚ) / (M * Q) + (w : ℚ) / (A * v) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  let b := (A/M)*v
  let u := ZMod.unitOfCoprime b hcop
  let r : ZMod Q := (N : ZMod Q) * (↑u⁻¹ : ZMod Q)
  have eqn : (r.val : ZMod Q) * (b : ZMod Q) = (N : ZMod Q) := by
    rw [ZMod.natCast_zmod_val]
    change r * ↑u = _
    simp [r, mul_assoc]
  have hd : (Q : ℤ) ∣ N - (r.val : ℤ) * (b : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    push_cast
    exact eqn
  obtain ⟨w, hw⟩ := hd
  refine ⟨r.val, ZMod.val_lt r, w, ?_⟩
  have hMpos := Nat.pos_of_dvd_of_pos hM hA
  have scale : ((A/M : ℕ) : ℚ) * M = (A : ℚ) := by exact_mod_cast Nat.div_mul_cancel hM
  have bval : (b : ℚ) * M = (A : ℚ) * v := by
    simp only [b, Nat.cast_mul]
    linear_combination (v : ℚ) * scale
  have hw' : (N : ℚ) - r.val * (b : ℚ) = Q * (w : ℚ) := by exact_mod_cast hw
  field_simp
  linear_combination (M : ℚ) * hw' + (r.val : ℚ) * bval

/-- Partial fractions with the same dyadic denominator A remaining after each split. -/
theorem split_all (s : Finset ℕ) (Q M : ℕ → ℕ) (A : ℕ) (hA : 0 < A)
    (hQ : ∀ i ∈ s, 0 < Q i) (hM : ∀ i ∈ s, M i ∣ A)
    (hcA : ∀ i ∈ s, Nat.Coprime (Q i) A)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (Q i) (Q j))
    (N : ℤ) :
    ∃ (c : ℕ → ℕ) (w : ℤ), (∀ i ∈ s, c i < Q i) ∧
      (N : ℚ) / (A * (∏ i ∈ s, Q i : ℕ)) =
        (w : ℚ) / A + ∑ i ∈ s, (c i : ℚ) / (M i * Q i) := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty => exact ⟨fun _ => 0, N, by simp, by simp⟩
  | @insert i s hi ih =>
    let v := ∏ j ∈ s, Q j
    have hv : 0 < v := Finset.prod_pos fun j hj => hQ j (Finset.mem_insert_of_mem hj)
    have hQi := hQ i (Finset.mem_insert_self ..)
    have hMi := hM i (Finset.mem_insert_self ..)
    have hcAi := hcA i (Finset.mem_insert_self ..)
    have cp : Nat.Coprime (Q i) v := Nat.Coprime.prod_right fun j hj =>
      hc i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (by rintro rfl; contradiction)
    have dvd : A / M i ∣ A := Nat.div_dvd_of_dvd hMi
    obtain ⟨d, hd, z, hz⟩ := split_one N hA hQi hv hMi
      ((Nat.Coprime.of_dvd_right dvd hcAi).mul_right cp).symm
    obtain ⟨c,w,hw,he⟩ := ih (fun j hj => hQ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hM j (Finset.mem_insert_of_mem hj))
      (fun j hj => hcA j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hc j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)) z
    refine ⟨Function.update c i d,w,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using hd
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hw j hj
    · rw [Finset.prod_insert hi, Finset.sum_insert hi]
      simp only [Nat.cast_mul, Function.update_self]
      have hs : (∑ j ∈ s, ((Function.update c i d j : ℕ) : ℚ) / (M j * Q j))
          = ∑ j ∈ s, (c j : ℚ) / (M j * Q j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rw [hs]
      change (N : ℚ) / (A * (Q i * (v : ℚ))) = _
      rw [← mul_assoc, hz]
      rw [show (z : ℚ) / (A * (v : ℚ)) = _ from he]
      ring


/-- The odd prime powers in the reduced denominator of r. -/
def oddSupport (r : ℚ) : Finset ℕ := r.den.primeFactors.erase 2

theorem support_prime {q : ℕ} {r : ℚ} (hq : q ∈ oddSupport r) : Nat.Prime q ∧ q ≠ 2 :=
  ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).1, (Finset.mem_erase.mp hq).1⟩

private theorem factor_den (r : ℚ) :
    r.den = 2 ^ r.den.factorization 2 * ∏ q ∈ oddSupport r, q ^ r.den.factorization q := by
  classical
  have h := Nat.prod_primeFactors_pow_factorization r.den_ne_zero
  by_cases h2 : 2 ∈ r.den.primeFactors
  · exact h.trans (Finset.mul_prod_erase _ _ h2).symm
  · rw [oddSupport, Finset.erase_eq_of_notMem h2]
    have hf : r.den.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hdiv => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hdiv,r.den_ne_zero⟩)
    simpa [hf] using h

/-- Exact decomposition of a small positive remainder, with a nonnegative
dyadic part and a specified power-of-two scale for each odd prime block. -/
theorem decompose (r : ℚ) (H : ℕ) (h : ℕ → ℕ)
    (hden : r.den.factorization 2 ≤ H) (hh : ∀ q ∈ oddSupport r, h q ≤ H)
    (hmass : ∑ q ∈ oddSupport r, (1 : ℚ) / 2 ^ h q < r) (hr : r < 1) :
    ∃ (c : ℕ → ℕ) (w : ℕ), (∀ q ∈ oddSupport r, c q < q ^ r.den.factorization q) ∧
      w < 2 ^ H ∧ r = (w : ℚ) / 2 ^ H +
        ∑ q ∈ oddSupport r, (c q : ℚ) / (2 ^ h q * (q : ℚ) ^ r.den.factorization q) := by
  classical
  let D := ∏ q ∈ oddSupport r, q ^ r.den.factorization q
  let K := 2 ^ (H - r.den.factorization 2)
  have hk : 2 ^ H = K * 2 ^ r.den.factorization 2 := by
    rw [← pow_add, Nat.sub_add_cancel hden]
  have hden' : 2 ^ H * D = K * r.den := by
    rw [hk, mul_assoc]; exact congrArg (K * ·) (factor_den r).symm
  have hkpos : 0 < K := by dsimp [K]; positivity
  have rep : ((r.num * K : ℤ) : ℚ) / ((2 ^ H : ℕ) * (D : ℚ)) = r := by
    have hcast : ((2 ^ H : ℕ) : ℚ) * (D : ℚ) = (K : ℚ) * r.den := by exact_mod_cast hden'
    rw [hcast]
    conv_rhs => rw [← Rat.num_div_den r]
    push_cast
    field_simp
  obtain ⟨c,z,hc,hz⟩ := split_all (oddSupport r) (fun q => q ^ r.den.factorization q)
    (fun q => 2 ^ h q) (2 ^ H) (by positivity)
    (fun q hq => pow_pos (support_prime hq).1.pos _)
    (fun q hq => pow_dvd_pow 2 (hh q hq))
    (fun q hq => (((Nat.coprime_primes (support_prime hq).1 Nat.prime_two).mpr (support_prime hq).2).pow_left _).pow_right _)
    (fun q hq j hj ne => ((Nat.coprime_primes (support_prime hq).1 (support_prime hj).1).mpr ne).pow_left _ |>.pow_right _)
    (r.num * K)
  change _ / ((2 ^ H : ℕ) * (D : ℚ)) = _ at hz
  rw [rep] at hz
  push_cast at hz
  have hsum : (∑ q ∈ oddSupport r, (c q : ℚ) / (2 ^ h q * (q : ℚ) ^ r.den.factorization q))
      ≤ ∑ q ∈ oddSupport r, (1 : ℚ) / 2 ^ h q := by
    apply Finset.sum_le_sum
    intro q hq
    have hqp := (support_prime hq).1.pos
    have hcp : (c q : ℚ) ≤ (q : ℚ) ^ r.den.factorization q := by exact_mod_cast (hc q hq).le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hcp (show (0 : ℚ) ≤ 2 ^ h q by positivity)]
  have hnon : 0 ≤ ∑ q ∈ oddSupport r, (c q : ℚ) / (2 ^ h q * (q : ℚ) ^ r.den.factorization q) := by positivity
  have positive : (0 : ℚ) < (z : ℚ) / 2 ^ H := by linarith
  have small : (z : ℚ) / 2 ^ H < 1 := by linarith
  have zpos : (0 : ℚ) < z := (div_pos_iff_of_pos_right (by positivity)).mp positive
  have zint : (0 : ℤ) ≤ z := by exact_mod_cast zpos.le
  have zbound := (div_lt_iff₀ (by positivity)).mp small
  refine ⟨c,z.toNat,hc,?_,?_⟩
  · have zlt : z < (2:ℤ)^H := by exact_mod_cast (by simpa using zbound : (z:ℚ)<2^H)
    exact_mod_cast ((Int.toNat_of_nonneg zint) ▸ zlt)
  · have hcast : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg zint
    rw [hcast]
    exact hz

end EgyptianClearing

namespace EgyptianBlocks

theorem binaryBlock (h c Q : ℕ) (hQ : 0 < Q) (hc : c < 2^(h+1)) :
    ∃ S : Finset ℕ, (∀ d ∈ S, ∃ i ≤ h, d = 2^i * Q) ∧
      (∑ d ∈ S, 1/(d : ℚ)) = (c : ℚ) / (2^h * Q) := by
  classical
  induction h generalizing c with
  | zero =>
    norm_num at hc
    interval_cases c
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{Q}, by simp, by simp⟩
  | succ h ih =>
    have hdiv : c/2 < 2^(h+1) := by
      rw [pow_succ (n := h+1)] at hc
      omega
    obtain ⟨S, hs, hsum⟩ := ih (c/2) hdiv
    have hQr : (Q : ℚ) ≠ 0 := by positivity
    have includeOld : ∀ d ∈ S, ∃ i ≤ h+1, d = 2^i * Q := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := hs d hd
      exact ⟨i, by omega, rfl⟩
    by_cases heven : c % 2 = 0
    · refine ⟨S, includeOld, ?_⟩
      have hcast : (c : ℚ) = 2 * (c/2 : ℕ) := by exact_mod_cast (show c=2*(c/2) by omega)
      rw [hsum, hcast, pow_succ]
      field_simp
    · let d := 2^(h+1) * Q
      have fresh : d ∉ S := by
        intro hd
        obtain ⟨i, hi, eq⟩ := hs d hd
        have lt : 2^i * Q < d := Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_right (by decide) (by omega)) hQ
        omega
      refine ⟨insert d S, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨h+1, le_rfl, rfl⟩
        · exact includeOld _ hx
      · have hcast : (c : ℚ) = 2*(c/2 : ℕ)+1 := by
          exact_mod_cast (show c=2*(c/2)+1 by omega)
        rw [Finset.sum_insert fresh, hsum, hcast]
        simp only [d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        field_simp
        ring

theorem oddFactorization {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) (i j : ℕ) :
    (2^i * q^j).factorization q = j := by
  simp [Nat.factorization_mul (pow_ne_zero i (by decide : (2:ℕ) ≠ 0))
    (pow_ne_zero j hq.ne_zero), Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow hq, ho]

theorem primeBlock (h c q e : ℕ) (hq : q.Prime) (ho : q ≠ 2)
    (hc : c < q^e) (hbase : q ≤ 2^(h+1)) :
    ∃ S : Finset ℕ, (∀ d ∈ S, ∃ i ≤ h, ∃ j, 1 ≤ j ∧ j ≤ e ∧ d = 2^i * q^j) ∧
      (∑ d ∈ S, 1/(d : ℚ)) = (c : ℚ) / (2^h * q^e) := by
  classical
  induction e generalizing c with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hc
    subst c
    exact ⟨∅, by simp, by simp⟩
  | succ e ih =>
    have hdiv : c/q < q^e := by
      exact (Nat.div_lt_iff_lt_mul hq.pos).mpr (by simpa [pow_succ] using hc)
    obtain ⟨S, hs, hsum⟩ := ih (c/q) hdiv
    obtain ⟨T, ht, tsum⟩ := binaryBlock h (c%q) (q^(e+1)) (pow_pos hq.pos _)
      ((Nat.mod_lt _ hq.pos).trans_le hbase)
    have disj : Disjoint S T := by
      refine Finset.disjoint_left.mpr ?_
      intro d hd hd'
      obtain ⟨i, _, j, _, he, eq⟩ := hs d hd
      obtain ⟨u, _, eq'⟩ := ht d hd'
      have hval := congrArg (fun x : ℕ => x.factorization q) (eq.symm.trans eq')
      simp only [oddFactorization hq ho] at hval
      omega
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · obtain ⟨i, hi, j, hj, hj', eq⟩ := hs _ hd
        exact ⟨i, hi, j, hj, by omega, eq⟩
      · obtain ⟨i, hi, eq⟩ := ht _ hd
        exact ⟨i, hi, e+1, by omega, le_rfl, eq⟩
    · have hcast : (c : ℚ) = (c%q : ℕ) + (q : ℚ) * (c/q : ℕ) := by
        exact_mod_cast (Nat.mod_add_div c q).symm
      have hQr : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rw [Finset.sum_union disj, hsum, tsum, hcast]
      push_cast
      rw [pow_succ]
      field_simp
      ring

theorem dyadicBlock (h c : ℕ) (hc : c < 2^(h+1)) :
    ∃ S : Finset ℕ, (∀ d ∈ S, ∃ i ≤ h, d = 2^i) ∧
      (∑ d ∈ S, 1/(d : ℚ)) = (c : ℚ)/2^h := by
  simpa using binaryBlock h c 1 (by decide) hc

theorem shapeBounds {d i j h e q : ℕ} (hq : 0 < q) (hi : i ≤ h) (hj : j ≤ e)
    (hd : d = 2^i*q^j) : 0 < d ∧ d ≤ 2^h*q^e := by
  subst d
  exact ⟨by positivity, Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    (Nat.pow_le_pow_right hq hj)⟩

theorem oddFactorizationOther {p q : ℕ} (hq : q.Prime) (hp : p ≠ 2)
    (hpq : p ≠ q) (i j : ℕ) : (2^i * q^j).factorization p = 0 := by
  simp [Nat.factorization_mul (pow_ne_zero i (by decide : (2:ℕ) ≠ 0))
    (pow_ne_zero j hq.ne_zero), Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow hq, hp, hpq]

end EgyptianBlocks

namespace EgyptianBlocks

theorem assemble {n hA : ℕ} {R s : Finset ℕ} {E h c : ℕ → ℕ} {w : ℤ}
    (hR : R ⊆ Finset.Icc 1 n) (hn : n ∈ R)
    (hw : 0 ≤ w) (hw' : w < (2:ℤ)^hA)
    (hprime : ∀ q ∈ s, q.Prime ∧ q ≠ 2 ∧ 0 < E q)
    (hc : ∀ q ∈ s, c q < q^(E q))
    (hscale : ∀ q ∈ s, c q < 2^(h q + 1) ∨ q ≤ 2^(h q + 1))
    (hdyad : ∀ i ≤ hA, 2^i ≤ n ∧ 2^i ∉ R)
    (hshape : ∀ q ∈ s, ∀ i ≤ h q, ∀ j, 1 ≤ j → j ≤ E q →
      2^i*q^j ≤ n ∧ 2^i*q^j ∉ R)
    (hmass : (1:ℚ) = (∑ d ∈ R, 1/(d:ℚ)) + (w:ℚ)/2^hA +
      ∑ q ∈ s, (c q:ℚ)/(2^(h q)*(q:ℚ)^(E q))) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ (∑ d ∈ S, 1/(d:ℚ)) = 1 := by
  classical
  have hwcast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw
  have hwlt : w.toNat < (2:ℕ)^hA := by exact_mod_cast (hwcast ▸ hw')
  have hwr : (w.toNat : ℚ) = (w:ℚ) := by exact_mod_cast hwcast
  obtain ⟨D, dshape, dsum⟩ := dyadicBlock hA w.toNat (hwlt.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ hA)))
  have blocks (q : ℕ) (hq : q ∈ s) : ∃ T : Finset ℕ,
      (∀ d ∈ T, ∃ i ≤ h q, ∃ j, 1 ≤ j ∧ j ≤ E q ∧ d=2^i*q^j) ∧
      (∑ d ∈ T, 1/(d:ℚ)) = (c q:ℚ)/(2^(h q)*(q:ℚ)^(E q)) := by
    obtain ⟨qp, oddq, epos⟩ := hprime q hq
    rcases hscale q hq with sm | lg
    · obtain ⟨T, ts, th⟩ := binaryBlock (h q) (c q) (q^(E q)) (pow_pos qp.pos _) sm
      refine ⟨T, ?_, by simpa using th⟩
      intro d hd
      obtain ⟨i, hi, hdi⟩ := ts d hd
      exact ⟨i, hi, E q, epos, le_rfl, hdi⟩
    · exact primeBlock _ _ _ _ qp oddq (hc q hq) lg
  choose! T tShape tSum using blocks
  let U := s.biUnion T
  have disjointBlocks : (s : Set ℕ).PairwiseDisjoint T := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro d dp dq
    obtain ⟨i, _, j, hj, _, eq⟩ := tShape p hp d dp
    obtain ⟨k, _, l, _, _, eq'⟩ := tShape q hq d dq
    have eqv := congrArg (fun x : ℕ => x.factorization p) (eq.symm.trans eq')
    rw [oddFactorization (hprime p hp).1 (hprime p hp).2.1,
      oddFactorizationOther (hprime q hq).1 (hprime p hp).2.1 hpq] at eqv
    omega
  have usum : (∑ d ∈ U, 1/(d:ℚ)) = ∑ q ∈ s, (c q:ℚ)/(2^(h q)*(q:ℚ)^(E q)) := by
    dsimp only [U]
    rw [Finset.sum_biUnion disjointBlocks]
    exact Finset.sum_congr rfl tSum
  have usableD : ∀ d ∈ D, d ∈ Finset.Icc 1 n ∧ d ∉ R := by
    intro d dd
    obtain ⟨i, hi, rfl⟩ := dshape d dd
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), (hdyad i hi).1⟩, (hdyad i hi).2⟩
  have usableU : ∀ d ∈ U, d ∈ Finset.Icc 1 n ∧ d ∉ R ∧ d ∉ D := by
    intro d du
    obtain ⟨q,hq,dt⟩ := Finset.mem_biUnion.mp du
    obtain ⟨i,hi,j,hj,hje,eq⟩ := tShape q hq d dt
    obtain ⟨le, out⟩ := hshape q hq i hi j hj hje
    have qpos := (hprime q hq).1.pos
    refine ⟨eq ▸ Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), le⟩, eq ▸ out, ?_⟩
    intro dd
    obtain ⟨k,_,hk⟩ := dshape d dd
    have hh : 2^i*q^j = 2^k*q^0 := by simpa using eq.symm.trans hk
    have v := congrArg (fun x : ℕ => x.factorization q) hh
    simp only [oddFactorization (hprime q hq).1 (hprime q hq).2.1] at v
    omega
  have rd : Disjoint R D := Finset.disjoint_left.mpr fun _ hd dD => (usableD _ dD).2 hd
  have ru : Disjoint (R ∪ D) U := by
    refine Finset.disjoint_left.mpr fun _ hd hu => ?_
    exact (Finset.mem_union.mp hd).elim (usableU _ hu).2.1 (usableU _ hu).2.2
  refine ⟨R ∪ D ∪ U, ?_, by simp [hn], ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hr | hu
    · exact (Finset.mem_union.mp hr).elim (fun hd => hR hd) (fun hd => (usableD _ hd).1)
    · exact (usableU _ hu).1
  · rw [Finset.sum_union ru, Finset.sum_union rd, dsum, hwr, usum, ← hmass]

end EgyptianBlocks

namespace A092671Residual

private lemma sum_den_bound {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 m) :
    q ^ (∑ j ∈ J, 1 / (j:ℚ)).den.factorization q ≤ m := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using (show 1 ≤ m by omega)
  | @insert x S hx ih =>
    have hxs := Finset.mem_Icc.mp (hJ (Finset.mem_insert_self _ _))
    have hS := ih (fun _ h => hJ (Finset.mem_insert_of_mem h))
    rw [Finset.sum_insert hx]
    let a := 1/(x:ℚ)
    let b := ∑ j ∈ S, 1/(j:ℚ)
    change q^(a+b).den.factorization q ≤ m
    have hfac := (Nat.factorization_le_iff_dvd (a+b).den_nz
      (Nat.lcm_ne_zero a.den_nz b.den_nz)).mpr (Rat.add_den_dvd_lcm a b) q
    rw [Nat.factorization_lcm a.den_nz b.den_nz] at hfac
    change (a+b).den.factorization q ≤ max (a.den.factorization q) (b.den.factorization q) at hfac
    have hxa : q ^ a.den.factorization q ≤ m := by
      have ha : a.den = x := by simp [a, show x ≠ 0 by omega]
      rw [ha]
      exact (Nat.le_of_dvd hxs.1 (Nat.ordProj_dvd x q)).trans hxs.2
    exact (Nat.pow_le_pow_right hq.pos hfac).trans (by
      rcases le_total (a.den.factorization q) (b.den.factorization q) with h | h
      · rw [max_eq_right h]; exact hS
      · simpa [max_eq_left h] using hxa)

/-- Prime powers in the reduced denominator after reserving the terms indexed by J. -/
theorem residual_bounds {m p e : ℕ} {J : Finset ℕ} (hm : 0 < m)
    (hJ : J ⊆ Finset.Icc 1 m) (hp : p.Prime) (he : 0 < e)
    (hd : (p:ℤ) ∣ (∑ j ∈ J, 1 / (j:ℚ)).num) :
    let r := 1 - (∑ j ∈ J, 1 / (j:ℚ)) / (p:ℚ)^e
    p ^ r.den.factorization p ≤ p^(e-1) ∧
      ∀ q : ℕ, q.Prime → q ≠ p → q ^ r.den.factorization q ≤ m := by
  classical
  let u := ∑ j ∈ J, 1 / (j:ℚ)
  change (p:ℤ) ∣ u.num at hd
  have cop := hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left (Int.ofNat_dvd_left.mp hd) u.reduced)
  obtain ⟨k, hk⟩ := hd
  let D := u.den * p^(e-1)
  have D0 : D ≠ 0 := mul_ne_zero u.den_nz (pow_ne_zero _ hp.ne_zero)
  have urat : u / (p:ℚ)^e = Rat.divInt k (D:ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, ← u.num_div_den, hk]
    simp only [Int.cast_mul, Int.cast_natCast, D, Nat.cast_mul, Nat.cast_pow]
    obtain _ | e := e
    · omega
    simp only [Nat.add_one_sub_one, pow_succ]
    field_simp [show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero]
  have ud : (u/(p:ℚ)^e).den ∣ D := by
    rw [urat]
    exact_mod_cast Rat.den_dvd k (D:ℤ)
  let r := 1 - u/(p:ℚ)^e
  change p ^ r.den.factorization p ≤ _ ∧ _
  have rd : r.den ∣ D := by
    apply Dvd.dvd.trans _ ud
    simp [r]
  have fac := (Nat.factorization_le_iff_dvd r.den_nz D0).mpr rd
  have expansion : D.factorization = u.den.factorization + Finsupp.single p (e-1) := by
    rw [Nat.factorization_mul u.den_nz (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  constructor
  · apply Nat.pow_le_pow_right hp.pos
    have h := fac p
    simpa [expansion, Nat.factorization_eq_zero_of_not_dvd cop] using h
  · intro q hq hqp
    have h := fac q
    have hv : r.den.factorization q ≤ u.den.factorization q := by
      simpa [expansion, Finsupp.single_apply, Ne.symm hqp] using h
    exact (Nat.pow_le_pow_right hq.pos hv).trans (sum_den_bound hm hq J hJ)

theorem scaled_sum {m P : ℕ} {J : Finset ℕ} (hP : 0 < P) (hJ : J ⊆ Finset.Icc 1 m) (hmJ : m ∈ J) :
    let R := J.image (P * ·)
    R ⊆ Finset.Icc 1 (P*m) ∧ P*m ∈ R ∧ (∀ d ∈ R, P ∣ d) ∧
      (∑ d ∈ R, 1 / (d:ℚ)) = (∑ j ∈ J, 1 / (j:ℚ)) / (P:ℚ) ∧
      (∑ d ∈ R, 1 / (d:ℚ)) ≤ harmonic m / (P:ℚ) := by
  classical
  let R := J.image (P * ·)
  have eqn : (∑ d ∈ R, 1 / (d:ℚ)) = (∑ j ∈ J, 1 / (j:ℚ)) / (P:ℚ) := by
    rw [Finset.sum_div, Finset.sum_image (by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hP hab)]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  refine ⟨?_, Finset.mem_image_of_mem _ hmJ, ?_, eqn, ?_⟩
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (hJ hj)
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hP h1, Nat.mul_le_mul_left _ h2⟩
  · intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact dvd_mul_right _ _
  · rw [eqn, harmonic_eq_sum_Icc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [one_div]
    exact Finset.sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by positivity)

end A092671Residual

namespace A092671Necessity

private def positiveValuation (p : ℕ) [Fact p.Prime] : AddSubgroup ℚ where
  carrier := {r | r = 0 ∨ 0 < padicValRat p r}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    rcases hx with rfl | hx
    · simpa using hy
    rcases hy with rfl | hy
    · simpa using Or.inr hx
    by_cases h : x+y = 0
    · exact Or.inl h
    · exact Or.inr ((lt_min hx hy).trans_le (padicValRat.min_le_padicValRat_add h))
  neg_mem' {x} hx := by
    rcases hx with rfl | hx
    · exact Or.inl (neg_zero)
    · exact Or.inr (by simpa using hx)

/-- Extract from a representation all denominators divisible by a chosen
prime power. The remaining scaled reciprocals have positive valuation. -/
theorem necessity {n p e : ℕ} (hp : p.Prime) (he : 0 < e) (hd : p^e ∣ n)
    (hS : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ x ∈ S, (1 / (x : ℚ)) = 1) :
    ∃ T ⊆ Finset.Ico 1 (n / p^e),
      (p : ℤ) ∣ (1 / ((n / p^e : ℕ) : ℚ) + ∑ x ∈ T, (1 / (x : ℚ))).num := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hSn, hn, hs⟩ := hS
  let P := p^e
  have hP : 0 < P := pow_pos hp.pos _
  let A := S.filter (fun x => P ∣ x)
  let J := A.image (fun x => x/P)
  have memA {x : ℕ} (hx : x ∈ A) : x ∈ S ∧ P ∣ x := Finset.mem_filter.mp hx
  have hnJ : n/P ∈ J := Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hd⟩, rfl⟩
  refine ⟨J.erase (n/P), ?_, ?_⟩
  · intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hxs, hdx⟩ := memA hx
    obtain ⟨hx1,hxn⟩ := Finset.mem_Icc.mp (hSn hxs)
    have hxP : P ≤ x := Nat.le_of_dvd hx1 hdx
    exact Finset.mem_Ico.mpr ⟨Nat.div_pos hxP hP, lt_of_le_of_ne (Nat.div_le_div_right hxn) hne⟩
  have scaled : ∑ j ∈ J, (1/(j:ℚ)) = ∑ x ∈ A, (P:ℚ)/(x:ℚ) := by
    unfold J
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl (fun x hx => ?_)
      obtain ⟨hxs,hdx⟩ := memA hx
      have hx1 := (Finset.mem_Icc.mp (hSn hxs)).1
      rw [Nat.cast_div hdx (by exact_mod_cast hP.ne')]
      field_simp
    · intro x hx y hy hxy
      have := congrArg (· * P) hxy
      simpa [Nat.div_mul_cancel (memA hx).2, Nat.div_mul_cancel (memA hy).2] using this
  have hrest : ∑ x ∈ S.filter (fun x => ¬P ∣ x), (P:ℚ)/(x:ℚ) ∈ positiveValuation p := by
    apply AddSubgroup.sum_mem
    intro x hx
    obtain ⟨hxs, hdx⟩ := Finset.mem_filter.mp hx
    have hxpos := (Finset.mem_Icc.mp (hSn hxs)).1
    have hx0 : x ≠ 0 := by omega
    have hv : padicValNat p x < e := lt_of_not_ge (fun h => hdx ((padicValNat_dvd_iff_le hx0).mpr h))
    apply Or.inr
    rw [padicValRat.div (by exact_mod_cast hP.ne') (by exact_mod_cast hx0)]
    simp only [P, Nat.cast_pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat.of_nat]
    omega
  have hall : (∑ x ∈ A, (P:ℚ)/(x:ℚ)) + ∑ x ∈ S.filter (fun x => ¬P ∣ x), (P:ℚ)/(x:ℚ) = P := by
    unfold A
    rw [Finset.sum_filter_add_sum_filter_not]
    simpa [Finset.mul_sum, div_eq_mul_inv] using congrArg (fun z : ℚ => (P:ℚ) * z) hs
  have hPmem : (P:ℚ) ∈ positiveValuation p := by
    apply Or.inr
    simp [P, padicValRat.self hp.one_lt, he]
  have hJmem : ∑ j ∈ J, (1/(j:ℚ)) ∈ positiveValuation p := by
    rw [scaled, eq_sub_of_add_eq hall]
    exact (positiveValuation p).sub_mem hPmem hrest
  change (p : ℤ) ∣ (1/((n/P:ℕ):ℚ) + ∑ x ∈ J.erase (n/P), 1/(x:ℚ)).num
  rw [Finset.add_sum_erase _ (fun j : ℕ => 1/(j:ℚ)) hnJ]
  rcases hJmem with h | h
  · rw [h]; simp
  · rw [padicValRat_def] at h
    rw [← pow_one (p:ℤ), padicValInt_dvd_iff]
    exact Or.inr (by omega)

end A092671Necessity

namespace EgyptianLargeShapes

def mu (p e : ℕ) := Nat.log2 (p^e - 1)
def nu (m p : ℕ) := Nat.log2 (max m p)
def h (m p e q : ℕ) := if q=p then nu m p else mu p e
def H (m p e : ℕ) := max (mu p e) (if p ≠ 2 ∧ 2 ≤ e then nu m p else 0)

/-- A small-prime residue fits in the binary block. -/
theorem small_digit_bound {m p e q E : ℕ} (hP : m < p^e) (hQ : q^E ≤ m) :
    q^E < 2^(mu p e+1) := by
  exact lt_of_le_of_lt (by omega : q^E ≤ p^e-1) Nat.lt_log2_self

theorem large_digit_bound (m p : ℕ) : p < 2^(nu m p+1) :=
  lt_of_le_of_lt (Nat.le_max_right m p) Nat.lt_log2_self

theorem height_le {m p e q E : ℕ} (hp : p.Prime) (hodd : q≠2)
    (hE : 0<E) (hQ : q=p → q^E ≤ p^(e-1)) : h m p e q ≤ H m p e := by
  by_cases heq : q=p
  · subst q
    have hh := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hQ rfl)
    have he : 2 ≤ e := by omega
    simp [h,H,hodd,he]
  · simp [h,H,heq]

private theorem mu_lt {m p e i : ℕ} (hm : 2 ≤ m) (hP : m < p^e)
    (hi : i ≤ mu p e) : 2^i < p^e := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hmax : 2^(mu p e) ≤ p^e-1 := Nat.log2_self_le (by omega)
  omega

private theorem nu_le {m p i : ℕ} (hm : 2 ≤ m) (hi : i ≤ nu m p) :
    2^i ≤ max m p := by
  exact (Nat.pow_le_pow_right (by decide) hi).trans
    (Nat.log2_self_le (by have := Nat.le_max_left m p; omega))

/-- The denominators in an odd-prime block fit below the terminal denominator and
cannot coincide with one of the originally reserved multiples of p^e. -/
theorem block_shape {m p e q E i j : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (he : 0 < e) (hP : m < p^e) (hq : q.Prime) (hodd : q≠2)
    (hQ : if q=p then q^E ≤ p^(e-1) else q^E ≤ m)
    (hi : i ≤ h m p e q) (hj : j ≤ E) :
    2^i*q^j < p^e*m ∧ ¬p^e ∣ 2^i*q^j := by
  have hqpow := Nat.pow_le_pow_right hq.pos hj
  by_cases heq : q=p
  · subst q
    simp only [if_true] at hQ
    simp only [h, if_true] at hi
    have hqp := hqpow.trans hQ
    have hpe : p^(e-1)*p=p^e := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    have hmax : max m p < m*p := by
      have h2 := hp.two_le
      have hp2 := Nat.mul_le_mul_left m h2
      have hm2 := Nat.mul_le_mul_right p hm
      omega
    constructor
    · calc
        2^i*p^j ≤ max m p * p^(e-1) := Nat.mul_le_mul (nu_le hm hi) hqp
        _ < (m*p)*p^(e-1) :=
          Nat.mul_lt_mul_of_pos_right hmax (pow_pos hp.pos _)
        _ = p^e*m := by rw [← hpe]; ring
    · have hc := ((Nat.coprime_primes hp Nat.prime_two).2 hodd).pow_left e |>.pow_right i
      intro hd
      have hle := Nat.le_of_dvd (pow_pos hp.pos j) (hc.dvd_of_dvd_mul_left hd)
      have hlt := Nat.pow_lt_pow_right hp.one_lt (show e-1<e by omega)
      omega
  · simp only [heq, if_false] at hQ
    simp only [h, heq, if_false] at hi
    have hlt := mu_lt hm hP hi
    constructor
    · calc
        2^i*q^j ≤ 2^i*m := Nat.mul_le_mul_left _ (hqpow.trans hQ)
        _ < p^e*m := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    · have hc := ((Nat.coprime_primes hp hq).2 (Ne.symm heq)).pow_left e |>.pow_right j
      intro hd
      exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd (by positivity) (hc.dvd_of_dvd_mul_right hd))

theorem dyadic_shape {m p e i : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (he : 0 < e) (hP : m < p^e) (hi : i ≤ H m p e) :
    2^i < p^e*m ∧ ¬p^e ∣ 2^i := by
  have hh : 2^i ≤ p^e := by
    unfold H at hi
    by_cases hodd : p ≠ 2 ∧ 2 ≤ e
    · simp [hodd] at hi
      rcases hi with hh | hh
      · exact (mu_lt hm hP hh).le
      · exact (nu_le hm hh).trans (max_le hP.le (Nat.le_self_pow he.ne' p))
    · simp [hodd] at hi
      exact (mu_lt hm hP hi).le
  have hprod : p^e*1<p^e*m := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos _)
  refine ⟨lt_of_le_of_lt hh (by simpa using hprod), ?_⟩
  by_cases heq : p=2
  · subst p
    simp [H] at hi
    exact fun hd => (Nat.not_le.mpr (mu_lt hm hP hi)) (Nat.le_of_dvd (by positivity) hd)
  · intro hd
    have hv := hp.dvd_of_dvd_pow (Nat.dvd_of_pow_dvd he hd)
    exact heq ((Nat.dvd_prime Nat.prime_two).mp hv |>.resolve_left hp.ne_one)

end EgyptianLargeShapes

namespace EgyptianLarge

open EgyptianClearing OMA.S_oeis_a092671

private theorem support_exp {q : ℕ} {r : ℚ} (hq : q ∈ oddSupport r) :
    0 < r.den.factorization q :=
  (support_prime hq).1.factorization_pos_of_dvd r.den_ne_zero
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).2.1

private theorem support_cost (r : ℚ) {m p e : ℕ} (hp : p.Prime)
    (hsmall : ∀ q, q.Prime → q ≠ p → q ^ r.den.factorization q ≤ m)
    (hprimary : p ^ r.den.factorization p ≤ p ^ (e-1)) :
    (∑ q ∈ oddSupport r, (1:ℚ) /
        2^(if q=p then (max m p).log2 else (p^e-1).log2)) ≤
      (EgyptianMass.numOther m p:ℚ) / EgyptianMass.scale (p^e-1) + EgyptianMass.extra m p e := by
  classical
  let s := oddSupport r
  let f := fun q : ℕ => (1:ℚ) / 2^(if q=p then (max m p).log2 else (p^e-1).log2)
  have only_small (q) (hq : q ∈ s.erase p) : q ∈ (EgyptianMass.oddPrimes m).erase p := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hq
    obtain ⟨qp,q2⟩ := support_prime hs
    have h1 : q ≤ q ^ r.den.factorization q := by
      simpa using Nat.pow_le_pow_right qp.pos (show 1 ≤ r.den.factorization q from support_exp hs)
    have h2 := h1.trans (hsmall q qp hne)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := qp.two_le; omega,h2⟩,qp⟩⟩
  have count := Finset.card_le_card only_small
  have erase_sum : (∑ q ∈ s.erase p, f q) =
      ((s.erase p).card:ℚ) / EgyptianMass.scale (p^e-1) := by
    calc
      _ = ∑ _q ∈ s.erase p, (1:ℚ) / EgyptianMass.scale (p^e-1) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp [f, (Finset.mem_erase.mp hq).1, EgyptianMass.scale]
      _ = _ := by simp [div_eq_mul_inv]
  have bound : ∑ q ∈ s.erase p, f q ≤ (EgyptianMass.numOther m p:ℚ) / EgyptianMass.scale (p^e-1) := by
    rw [erase_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast count
  change ∑ q ∈ s, f q ≤ _
  by_cases hps : p ∈ s
  · have ⟨_, hp2⟩ := support_prime hps
    have hpow := (Nat.pow_le_pow_iff_right hp.one_lt).mp hprimary
    have hpos := support_exp hps
    have hge : 2 ≤ e := by omega
    rw [← Finset.sum_erase_add _ _ hps]
    apply add_le_add bound
    simp [f,EgyptianMass.extra,hp2,hge,EgyptianMass.scale]
  · rw [Finset.erase_eq_of_notMem hps] at bound
    have : 0 ≤ EgyptianMass.extra m p e := by unfold EgyptianMass.extra; split <;> positivity
    linarith

open EgyptianLargeShapes

theorem large {n p e m : ℕ} {J : Finset ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (he : 0 < e) (hlt : m < p^e) (hn : n=p^e*m) (hcop : ¬p∣m)
    (hex : ¬(m=7 ∧ p=2 ∧ p^e=8)) (hJ : J⊆Finset.Icc 1 m) (hmJ : m∈J)
    (hd : (p:ℤ)∣(∑j∈J,1/(j:ℚ)).num) : InA092671 n := by
  classical
  subst n
  let r : ℚ := 1 - (∑ j ∈ J, 1/(j:ℚ))/(p:ℚ)^e
  let R := J.image (p^e * ·)
  obtain ⟨hprimary, hsmall⟩ := A092671Residual.residual_bounds (by omega) hJ hp he hd
  change p^r.den.factorization p ≤ p^(e-1) at hprimary
  change ∀ q : ℕ, q.Prime → q ≠ p → q^r.den.factorization q ≤ m at hsmall
  obtain ⟨hrange, hlast, hdvd, hsum, hreserved⟩ := A092671Residual.scaled_sum
    (pow_pos hp.pos e) hJ hmJ
  change (∑ d ∈ R, 1/(d:ℚ)) = _ at hsum
  change (∑ d ∈ R, 1/(d:ℚ)) ≤ _ at hreserved
  push_cast at hsum
  have rsum : r = 1 - ∑ d ∈ R, 1/(d:ℚ) := by rw [hsum]
  have strict : r < 1 := by
    rw [rsum]; apply sub_lt_self
    apply Finset.sum_pos
    · intro d hd
      have := (Finset.mem_Icc.mp (hrange hd)).1
      positivity
    · exact ⟨_,hlast⟩
  have bound := EgyptianMass.mass_bound hm hp he hlt hcop hex
  have harm_eq : harmonic m = EgyptianMass.harm m := by
    simp only [EgyptianMass.harm, harmonic_eq_sum_Icc, one_div]
  rw [harm_eq] at hreserved
  have cost := support_cost r hp hsmall hprimary
  have small_cost : (∑ q ∈ oddSupport r, (1:ℚ)/2^(h m p e q)) < r := by
    change (∑ q ∈ oddSupport r, (1:ℚ)/2^(if q=p then (max m p).log2 else (p^e-1).log2)) < r
    linarith only [cost, rsum, bound, hreserved]

  have h2 : 2 ^ r.den.factorization 2 ≤ p^e-1 := by
    by_cases eq : 2=p
    · subst p
      have hs : 2^(e-1) < 2^e := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    · have := hsmall 2 Nat.prime_two eq
      omega
  have hmu : r.den.factorization 2 ≤ mu p e := (Nat.le_log2 (by omega : p^e-1 ≠ 0)).mpr h2
  have hh q (hq : q∈oddSupport r) : h m p e q ≤ H m p e := height_le hp (support_prime hq).2 (support_exp hq)
    (fun eq => by subst q; exact hprimary)
  obtain ⟨c,w,hc,hw,decomp⟩ := decompose r (H m p e) (h m p e)
    (hmu.trans (Nat.le_max_left ..)) hh small_cost strict
  apply EgyptianBlocks.assemble (R:=R) (s:=oddSupport r) (h:=h m p e) (E:=r.den.factorization)
    (hA:=H m p e) (w:=(w:ℤ)) (c:=c) hrange hlast (by positivity) (by exact_mod_cast hw)
    (fun q hq => ⟨(support_prime hq).1,(support_prime hq).2,support_exp hq⟩) hc
  · intro q hq
    by_cases eq : q=p
    · subst q
      right
      simpa [h] using (large_digit_bound m p).le
    · left
      simpa [h,eq] using (hc q hq).trans (small_digit_bound hlt (hsmall q (support_prime hq).1 eq))
  · intro i hi
    have sh := dyadic_shape hm hp he hlt hi
    exact ⟨sh.1.le,fun hr => sh.2 (hdvd _ hr)⟩
  · intro q hq i hi j _ hj
    have cond : if q=p then q^r.den.factorization q ≤ p^(e-1) else q^r.den.factorization q ≤ m := by
      split
      next eq => subst q; exact hprimary
      next ne => exact hsmall q (support_prime hq).1 ne
    have sh := block_shape hm hp he hlt (support_prime hq).1 (support_prime hq).2 cond hi hj
    exact ⟨sh.1.le,fun hr => sh.2 (hdvd _ hr)⟩
  · push_cast
    linarith [decomp,rsum]

end EgyptianLarge

open OMA.S_oeis_a092671

namespace EgyptianBalanced

theorem balanced {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (he : 0 < e)
    (great : IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p^e))
    (bal : p^e ≤ n / p^e) : InA092671 n := by
  classical
  let P := p^e
  let H := P.log2
  let M := 2^H
  let r : ℚ := 1 - 1/(n:ℚ)
  let s := EgyptianClearing.oddSupport r
  have hP : 1 < P := one_lt_pow₀ hp.one_lt he.ne'
  have hM : 0 < M := pow_pos (by decide : 0 < (2:ℕ)) _
  have hMP : M ≤ P := Nat.log2_self_le (by omega)
  have hP2M : P < 2*M := by simpa [M,H,pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=P)
  have hb : P*P ≤ n := by
    change p^e * p^e ≤ n
    calc p^e * p^e ≤ p^e * (n / p^e) := Nat.mul_le_mul_left _ bal
         _ = n := Nat.mul_div_cancel' great.1.1
  have hPn : P < n := lt_of_lt_of_le (by nlinarith : P < P*P) hb
  have hden : r.den ∣ n := by
    exact (Rat.sub_den_dvd (1:ℚ) (1/(n:ℚ))).trans (by simp [one_div,show n ≠ 0 by omega])
  have primeBound {q : ℕ} (hq : q.Prime) : q ^ r.den.factorization q ≤ P := by
    by_cases hz : r.den.factorization q = 0
    · simp [hz,hP.le]
    · exact great.2 ⟨(Nat.ordProj_dvd _ _).trans hden,hq.isPrimePow.pow hz⟩
  have qprops {q : ℕ} (hq : q ∈ s) : q.Prime ∧ q ≠ 2 ∧ 0 < r.den.factorization q := by
    obtain ⟨qp,oddq⟩ := EgyptianClearing.support_prime hq
    exact ⟨qp,oddq,qp.factorization_pos_of_dvd r.den_ne_zero
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).2.1⟩
  have small {q : ℕ} (hq : q ∈ s) : q < 2*M := by
    have ⟨qp,_,epos⟩ := qprops hq
    exact (calc q = q^1 := (pow_one _).symm
                _ ≤ q^r.den.factorization q := Nat.pow_le_pow_right qp.pos epos
                _ ≤ P := primeBound qp).trans_lt hP2M
  have count : s.card < M := by
    have bound : s.card ≤ (Finset.Ico 1 M).card := by
      apply Finset.card_le_card_of_injOn (fun q : ℕ => q/2)
      · intro q hq
        obtain ⟨qp,neq,_⟩ := qprops hq
        have := qp.two_le
        have := small hq
        change q/2 ∈ Finset.Ico 1 M
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro q hq t ht eq
        obtain ⟨qp,neq,_⟩ := qprops hq
        obtain ⟨tp,ne2,_⟩ := qprops ht
        have := Nat.odd_iff.mp (qp.odd_of_ne_two neq)
        have := Nat.odd_iff.mp (tp.odd_of_ne_two ne2)
        change q/2 = t/2 at eq
        omega
    rw [Nat.card_Ico] at bound
    omega
  have mass : ∑ _q ∈ s, (1:ℚ)/2^H < r := by
    have mn : (M:ℚ) < n := by exact_mod_cast (hMP.trans_lt hPn)
    have count' : (s.card:ℚ)+1 ≤ M := by exact_mod_cast count
    have nr : 0 < (n:ℚ) := by exact_mod_cast (by omega : 0 < n)
    have mr : 0 < (M:ℚ) := by exact_mod_cast hM
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (s.card:ℚ)*(1/(2:ℚ)^H) < 1 - 1/(n:ℚ)
    have castM : (M:ℚ) = 2^H := by simp [M]
    rw [←castM]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right count' nr.le]
  have hr : r < 1 := by
    have nr : (0:ℚ) < n := by exact_mod_cast (by omega : 0<n)
    exact sub_lt_self _ (one_div_pos.mpr nr)
  obtain ⟨c,w,hc,hw,eq⟩ := EgyptianClearing.decompose r H (fun _ => H)
    ((Nat.le_log2 (by omega : P ≠ 0)).mpr (primeBound Nat.prime_two))
    (fun _ _ => le_rfl) mass hr
  apply EgyptianBlocks.assemble (R:={n}) (s:=s) (E:=r.den.factorization) (h:=fun _ => H)
    (hA:=H) (w:=(w:ℤ)) (c:=c) (by simpa using hn.le) (by simp) (by positivity)
    (by exact_mod_cast hw) (fun q hq => qprops hq) hc
  · intro q hq
    left
    exact (hc q hq).trans_le ((primeBound (qprops hq).1).trans (Nat.lt_log2_self.le))
  · intro i hi
    have hlt : 2^i < n := (Nat.pow_le_pow_right (by decide) hi).trans_lt (hMP.trans_lt hPn)
    exact ⟨hlt.le,by simpa using hlt.ne⟩
  · intro q hq i hi j hj he'
    obtain ⟨qp,oddq,_⟩ := qprops hq
    have vl : 2^i ≤ P := (Nat.pow_le_pow_right (by decide) hi).trans hMP
    have vr : q^j ≤ P := (Nat.pow_le_pow_right qp.pos he').trans (primeBound qp)
    have different : 2^i ≠ q^j := by
      intro same
      have hh : 2^i*q^0 = 2^0*q^j := by simpa using same
      have vv := congrArg (fun a : ℕ => a.factorization q) hh
      simp only [EgyptianBlocks.oddFactorization qp oddq] at vv
      omega
    have hlt : 2^i*q^j < P*P := by
      by_cases heq : 2^i=P
      · rw [heq]
        exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne vr (by omega)) (by omega)
      · exact Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne vl heq) vr (by omega)
    exact ⟨hlt.le.trans hb, by simpa using (hlt.trans_le hb).ne⟩
  · simp only [Finset.sum_singleton, Int.cast_natCast]
    dsimp only [r] at eq
    linarith

end EgyptianBalanced

open OMA.S_oeis_a092671

private theorem egyptian56 : InA092671 56 := by
  refine ⟨{2,3,8,42,56}, by decide, by decide, ?_⟩
  norm_num [Finset.sum_insert]

theorem OMA.solution : type_of% @OMA.S_oeis_a092671.main := by
  classical
  intro n hn p e hp he hg
  have hpow : 0 < p^e := pow_pos hp.pos _
  let m := n / p^e
  have hnprod : n = p^e*m := (Nat.mul_div_cancel' hg.1.1).symm
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hg.1.1) hpow
  have hcop : ¬p ∣ m := by
    rintro ⟨k,hk⟩
    have hd : p^(e+1) ∣ n := ⟨k, by rw [hnprod, hk, pow_succ, Nat.mul_assoc]⟩
    have bound := hg.2 (show p^(e+1) ∈ {d : ℕ | d ∣ n ∧ IsPrimePow d} from
      ⟨hd, hp.isPrimePow.pow (Nat.succ_ne_zero e)⟩)
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)).not_ge bound
  constructor
  · exact A092671Necessity.necessity hp he hg.1.1
  · rintro ⟨T,hT,hnum⟩
    change T ⊆ Finset.Ico 1 m at hT
    change (p : ℤ) ∣ (1/(m:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num at hnum
    have hmtwo : 2 ≤ m := by
      by_contra! hc
      have hm : m = 1 := by omega
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
        have h := Finset.mem_Ico.mp (hT hx)
        omega)
      have hdiv : (p:ℤ) ∣ 1 := by simpa [hm, ht] using hnum
      exact hp.not_dvd_one (by exact_mod_cast hdiv)
    let J := insert m T
    have hmT : m ∉ T := fun h => (lt_irrefl m) (Finset.mem_Ico.mp (hT h)).2
    have hJ : J ⊆ Finset.Icc 1 m := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact Finset.mem_Icc.mpr ⟨hmpos, le_rfl⟩
      · obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp (hT h)
        exact Finset.mem_Icc.mpr ⟨h1,h2.le⟩
    have hd : (p:ℤ) ∣ (∑ j ∈ J, 1/(j:ℚ)).num := by
      simpa only [J, Finset.sum_insert hmT] using hnum
    by_cases hlt : m < p^e
    · by_cases hex : m = 7 ∧ p = 2 ∧ p^e = 8
      · have h56 : n = 56 := by rw [hnprod, hex.2.2, hex.1]
        exact h56 ▸ egyptian56
      · exact EgyptianLarge.large hmtwo hp he hlt hnprod hcop hex hJ (Finset.mem_insert_self _ _) hd
    · exact EgyptianBalanced.balanced hn hp he hg (le_of_not_gt hlt)
