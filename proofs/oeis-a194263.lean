import OMAStatements.S_oeis_a194263

/-!
A shorter disproof by @LRC07 for A194263. Original solution by @caa1982 (#72411).
We use Robert Price's repeated value, as recorded in the statement. We do not
have to compute its rank. The single prime factor 373 forces every odd index
that could produce the value to divide 93. At every such index replacing the
last prime by 1303 already gives a smaller product.
-/

open OMA.S_oeis_a194263

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a194263.main) := by
  classical
  intro h
  -- The same three primes are minimal for both 124 and 372.
  have common (n : ℕ) (hn : 124 ∣ n) (hn' : n ∣ 372) : A n = 620378449 := by
    obtain ⟨b, hb⟩ := hn'
    have ok : ∀ x : Fin 12, Nat.Prime (124*x.val+1) → x.val = 3 ∨ x.val = 9 := by
      decide +kernel
    have bound (p : ℕ) (hp : p.Prime) (e : ∃ i, p = n*i+1) :
        p = 373 ∨ p = 1117 ∨ 1489 ≤ p := by
      obtain ⟨i,rfl⟩ := e
      obtain ⟨j,ej⟩ := dvd_trans hn (dvd_mul_right n i)
      rw [ej] at hp ⊢
      by_cases hj : j < 12
      · have : j = 3 ∨ j = 9 := ok ⟨j,hj⟩ hp
        omega
      omega
    unfold A
    have minimum (S : Set ℕ) (mem : 620378449 ∈ S) (low : ∀ v ∈ S, 620378449 ≤ v) :
        sInf S = 620378449 := le_antisymm (Nat.sInf_le mem) (low _ (Nat.sInf_mem ⟨_,mem⟩))
    apply minimum
    · exact ⟨373,1117,1489,by decide +kernel,by decide +kernel,by decide +kernel,by decide,by decide,
        ⟨b,by omega⟩,⟨b*3,by rw [← mul_assoc,← hb]; decide⟩,⟨b*4,by rw [← mul_assoc,← hb]; decide⟩,rfl⟩
    · rintro _ ⟨p,q,r,hp,hq,hr,pq,qr,ep,eq,er,rfl⟩
      have := bound p hp ep
      have := bound q hq eq
      have := bound r hr er
      exact Nat.mul_le_mul (Nat.mul_le_mul (show 373 ≤ p by omega)
        (show 1117 ≤ q by omega)) (show 1489 ≤ r by omega)
  -- Take the first occurrence, wherever it is, and use its rank.
  have ex : ∃ i, 0 < i ∧ A i = 620378449 := ⟨124,by decide,common _ (by decide) (by decide)⟩
  obtain ⟨pos,val⟩ := Nat.find_spec ex
  have first : IsFirstRepeat (Nat.find ex) := by
    refine ⟨pos, ⟨372,?_, (common _ (by decide) (by decide)).trans val.symm⟩,?_⟩
    · exact lt_of_le_of_lt (Nat.find_min' ex (show 0 < 124 ∧ A 124 = 620378449 from
        ⟨by decide,common _ (by decide) (by decide)⟩)) (by decide)
    · exact fun i hi lt e => Nat.find_min ex lt ⟨hi,e.trans val⟩
  have hit := h (Nat.count IsFirstRepeat (Nat.find ex)+1) (by omega)
  rw [a,Nat.add_sub_cancel,Nat.nth_count first,val] at hit
  generalize Nat.count IsFirstRepeat (Nat.find ex)+1 = m at hit
  let n := 2*m+1
  have mem (s : Set ℕ) (e : 620378449 = sInf s) : 620378449 ∈ s := by
    rw [e]
    apply Nat.sInf_mem
    by_contra! he
    have := Nat.sInf_eq_zero.mpr (Or.inr he)
    omega
  change 620378449 = A n at hit
  unfold A at hit
  obtain ⟨p,q,r,hp,hq,hr,_,_,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,e⟩ := mem _ hit
  -- An odd index must divide the odd part of 373 - 1.
  have P : Nat.Prime 373 := by decide +kernel
  have d : 373 ∣ p*q*r := by rw [← e]; decide
  rw [P.dvd_mul,P.dvd_mul,Nat.prime_dvd_prime_iff_eq P hp,
    Nat.prime_dvd_prime_iff_eq P hq,Nat.prime_dvd_prime_iff_eq P hr] at d
  have dv : n ∣ 372 := by
    rcases d with (d|d)|d
    · exact ⟨x,by omega⟩
    · exact ⟨y,by omega⟩
    · exact ⟨z,by omega⟩
  have co : n.Coprime 2 := Odd.coprime_two_right ⟨m,by unfold n; omega⟩
  obtain ⟨b,hb⟩ := co.dvd_of_dvd_mul_left (n := 93) (co.dvd_of_dvd_mul_left dv)
  have smaller : A n ≤ 373*1117*1303 :=
    Nat.sInf_le ⟨373,1117,1303,by decide +kernel,by decide +kernel,by decide +kernel,by decide,by decide,
      ⟨b*4,by rw [← mul_assoc,← hb]; decide⟩,⟨b*12,by rw [← mul_assoc,← hb]; decide⟩,
      ⟨b*14,by rw [← mul_assoc,← hb]; decide⟩,rfl⟩
  change 620378449 = A n at hit
  omega
