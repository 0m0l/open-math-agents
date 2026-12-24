import OMAReductions.R_oeis_a214027_R1

open OMA.S_oeis_a214027 Finset

private def P (n i : ℕ) : ZMod n := pell i
private def C (n i : ℕ) : ZMod n := P n (i+1) - P n i
private noncomputable def rank (n : ℕ) := sInf {k : ℕ | 0 < k ∧ n ∣ pell k}

private theorem P0 (n : ℕ) : P n 0 = 0 := by simp [P,pell]
private theorem C0 (n : ℕ) : C n 0 = 1 := by simp [C,P,pell]
private theorem Ps (n i : ℕ) : P n (i+1) = C n i + P n i := by simp [C]
private theorem Cs (n i : ℕ) : C n (i+1) = C n i + 2 * P n i := by
  unfold C P
  rw [show pell (i+1+1) = 2 * pell (i+1) + pell i from pell.eq_3 i]
  push_cast
  ring

private theorem addP (n i j : ℕ) :
    P n (i+j) = P n i * C n j + C n i * P n j ∧
    C n (i+j) = C n i * C n j + 2 * P n i * P n j := by
  induction j with
  | zero => simp [P0,C0]
  | succ j ih =>
    rw [← Nat.add_assoc,Ps n (i+j),Cs n (i+j),Ps n j,Cs n j,ih.1,ih.2]
    constructor <;> ring

private theorem normP (n i : ℕ) : C n i ^ 2 - 2 * P n i ^ 2 = (-1)^i := by
  induction i with
  | zero => simp [C0,P0]
  | succ i ih => rw [Cs,Ps,pow_succ (-1 : ZMod n),← ih];ring

private theorem multP {n r : ℕ} (h : P n r = 0) (k : ℕ) :
    P n (r*k) = 0 ∧ C n (r*k) = C n r ^ k := by
  induction k with
  | zero => simp [C0,P0]
  | succ k ih =>
    rw [Nat.mul_succ,(addP n (r*k) r).1,(addP n (r*k) r).2]
    simp [h,ih.1,ih.2,pow_succ]

private theorem exZero (n : ℕ) [NeZero n] : ∃ k : ℕ, 0 < k ∧ n ∣ pell k := by
  let g (i : ℕ) := (P n i, C n i)
  have step (i j : ℕ) (e : g (i+1) = g (j+1)) : g i = g j := by
    simp only [g,Prod.mk.injEq,Ps,Cs] at e ⊢
    constructor
    · linear_combination e.2 - e.1
    · linear_combination 2 * e.1 - e.2
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite g
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have inv (m : ℕ) (eq : g m = g (m+k)) : g 0 = g k := by
    induction m with
    | zero => simpa using eq
    | succ m ih => rw [Nat.succ_add] at eq; exact ih (step _ _ eq)
  refine ⟨k,by omega,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  exact (congrArg Prod.fst (inv i e)).symm.trans (P0 n)

private theorem rr (n : ℕ) [NeZero n] : 0 < rank n ∧ P n (rank n) = 0 := by
  have h : rank n ∈ {k : ℕ | 0 < k ∧ n ∣ pell k} := Nat.sInf_mem (exZero n)
  exact ⟨h.1,(ZMod.natCast_eq_zero_iff _ _).mpr h.2⟩

private theorem divides (n k : ℕ) [NeZero n] : rank n ∣ k ↔ n ∣ pell k := by
  rw [← ZMod.natCast_eq_zero_iff (pell k) n]
  change rank n ∣ k ↔ P n k = 0
  obtain ⟨pos,zero⟩ := rr n
  constructor
  · rintro ⟨j,rfl⟩
    exact (multP zero j).1
  intro hk
  let r := rank n
  have u : IsUnit (C n r) := by
    have e := normP n r
    change P n r = 0 at zero
    rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,sq] at e
    exact isUnit_of_mul_isUnit_left (e.symm ▸ (isUnit_one.neg.pow r) : IsUnit (C n r * C n r))
  have hd : P n (k % r) = 0 := by
    have e := addP n (r*(k/r)) (k%r)
    rw [Nat.div_add_mod,hk,(multP zero _).1,(multP zero _).2,zero_mul,zero_add] at e
    exact (u.pow _).mul_right_eq_zero.mp e.1.symm
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have le : rank n ≤ k % r := Nat.sInf_le (s:={i : ℕ | 0 < i ∧ n ∣ pell i})
    ⟨Nat.pos_of_ne_zero h,(ZMod.natCast_eq_zero_iff _ _).mp hd⟩
  exact (Nat.mod_lt k pos).not_ge le

private theorem linearP {n r : ℕ} (h : P n r ^ 2 = 0) (k : ℕ) :
    P n (r*(k+1)) = (k+1 : ZMod n) * P n r * C n r ^ k ∧
    C n (r*(k+1)) = C n r ^ (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ r (k+1),(addP n (r*(k+1)) r).1,(addP n (r*(k+1)) r).2,ih.1,ih.2,
      Nat.cast_succ,pow_succ (C n r) (k+1),pow_succ (C n r) k]
    constructor
    · ring
    · linear_combination 2 * (k+1 : ZMod n) * C n r ^ k * h

private theorem liftP {p r i : ℕ} (hp : 0 < p) (hi : 1 ≤ i) (hd : p^i ∣ pell r) :
    p^(i+1) ∣ pell (r*p) := by
  let n := p^(i+1)
  have sq : P n r ^ 2 = 0 := by
    unfold P
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow p (show i+1 ≤ i*2 by omega)).trans (by rw [pow_mul];exact pow_dvd_pow_of_dvd hd _)
  have z : (p : ZMod n) * P n r = 0 := by
    unfold P
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    unfold n
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left p hd
  have u := (linearP sq (p-1)).1
  rw [← Nat.cast_succ,Nat.sub_add_cancel hp,show (p-1).succ = p by omega,z,zero_mul] at u
  exact (ZMod.natCast_eq_zero_iff _ _).mp u

private theorem liftRank {p : ℕ} (hp : Nat.Prime p) (odd : 2 < p)
    {e : ℕ} (he : 1 ≤ e) : ∃ t, Odd t ∧ rank (p^e) = rank p * t := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have base : rank p ∣ rank (p^e) := (divides _ _).mpr
    ((dvd_pow_self _ (by omega : e ≠ 0)).trans ((divides _ _).mp (dvd_refl _)))
  obtain ⟨t,ht⟩ := base
  have all (i : ℕ) : p^(i+1) ∣ pell (rank p * p^i) := by
    induction i with
    | zero => simpa using (divides p (rank p)).mp (dvd_refl _)
    | succ i ih =>
      rw [pow_succ p i,← mul_assoc]
      exact liftP hp.pos (by omega) ih
  have dv := all (e-1)
  rw [Nat.sub_add_cancel he,← divides,ht] at dv
  exact ⟨t,((hp.odd_of_ne_two odd.ne').pow (n:=e-1)).of_dvd_nat
    (Nat.dvd_of_mul_dvd_mul_left (rr p).1 dv),ht⟩

private theorem countP {n m : ℕ} [NeZero n] (pos : 0 < m)
    (ord : orderOf (C n (rank n)) = m) : a n = m := by
  let r := rank n
  let A := {k : ℕ | 0 < k ∧ pell k % n = 0 ∧ pell (k+1) % n = 1 % n}
  obtain ⟨rp,hz⟩ := rr n
  have eq (k : ℕ) : r*k ∈ A ↔ 0 < r*k ∧ m ∣ k := by
    have h := multP hz k
    change 0 < r*k ∧ pell (r*k) % n = 0 ∧ pell (r*k+1) % n = 1 % n ↔ _
    have p : pell (r*k) % n = 0 := Nat.mod_eq_zero_of_dvd ((divides n _).mp (dvd_mul_right _ _))
    rw [← ZMod.natCast_eq_natCast_iff',Nat.cast_one,← ord,orderOf_dvd_iff_pow_eq_one,← h.2]
    change _ ∧ _ ∧ P n (r*k+1) = 1 ↔ _ ∧ C n (r*k) = 1
    rw [Ps,h.1,add_zero]
    simp [p]
  have perEq : per n = r*m := by
    have mem : r*m ∈ A := (eq m).mpr ⟨Nat.mul_pos rp pos,dvd_refl _⟩
    refine le_antisymm (Nat.sInf_le (s:=A) mem) ?_
    have hp : per n ∈ A := Nat.sInf_mem ⟨_,mem⟩
    have dr : r ∣ per n := (divides _ _).mpr (Nat.dvd_of_mod_eq_zero hp.2.1)
    obtain ⟨k,ek⟩ := dr
    rw [ek] at hp ⊢
    exact Nat.le_of_dvd hp.1 (Nat.mul_dvd_mul_left _ ((eq k).mp hp).2)
  unfold a
  rw [perEq]
  symm
  conv => lhs;rw [← card_range m]
  refine card_bij (fun i _ => r*i) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) rp),
      (divides _ _).mp (dvd_mul_right _ _)⟩
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left rp e
  · intro b hb
    obtain ⟨lt,d⟩ := mem_filter.mp hb
    obtain ⟨i,rfl⟩ := (divides _ _).mpr d
    exact ⟨i,mem_range.mpr ((Nat.mul_lt_mul_left rp).mp (mem_range.mp lt)),rfl⟩

private theorem negOrder {n : ℕ} (hn : 2 < n) :
    orderOf (-1 : ZMod n) = 2 := by
  have : Fact (2 < n) := ⟨hn⟩
  exact orderOf_eq_prime (by norm_num) ZMod.neg_one_ne_one

private theorem fourOrder {n : ℕ} (hn : 2 < n) {x : ZMod n} (sq : x^2 = -1) :
    orderOf x = 4 := by
  have : Fact (2 < n) := ⟨hn⟩
  have ne : (-1 : ZMod n) ≠ 1 := ZMod.neg_one_ne_one
  have h4 : x^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,sq];norm_num
  have d := orderOf_dvd_iff_pow_eq_one.mpr h4
  have u := Nat.pos_of_dvd_of_pos d (by decide)
  have l := Nat.le_of_dvd (by decide : 0 < 4) d
  have e : orderOf x ∣ 2 ∨ orderOf x = 4 := by
    generalize orderOf x = k at *
    interval_cases k <;> first | decide | contradiction
  exact e.resolve_left (fun h => ne (sq.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)))

theorem OMA.solution : OMA.R_oeis_a214027_R1.H1 := by
  intro p hp big e he
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : 2 < p^e := big.trans_le (Nat.le_self_pow (by omega) _)
  obtain ⟨t,ot,ht⟩ := liftRank hp big he
  have z := (rr (p^e)).2
  change a (p^e) = if rank p % 2 = 1 then 4 else if rank p % 4 = 2 then 1 else 2
  split
  next h =>
    have odd : Odd (rank (p^e)) := ht.symm ▸ (Nat.odd_iff.mpr h).mul ot
    apply countP (by decide : 0 < 4)
    apply fourOrder hn
    simpa [z,odd.neg_one_pow] using normP (p^e) (rank (p^e))
  next h =>
    obtain ⟨k,ek⟩ := Nat.even_iff.mpr (show rank p % 2 = 0 by omega)
    have kp : 0 < k := by have := (rr p).1;omega
    let m := k*t
    have em : rank (p^e) = m+m := by rw [ht,ek,add_mul]
    have nd : ¬ p ∣ pell m := by
      rw [← divides,ek,← mul_two]
      intro d
      have := Nat.dvd_of_mul_dvd_mul_left kp d
      exact (Nat.not_even_iff_odd.mpr ot) (even_iff_two_dvd.mpr this)
    have un : IsUnit (P (p^e) m) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr nd).symm.pow_right e)
    have two : IsUnit (2 : ZMod (p^e)) := by
      simpa using (ZMod.isUnit_iff_coprime 2 (p^e)).mpr
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) big)).symm.pow_right e)
    rw [em,(addP _ _ _).1] at z
    have cz : C (p^e) m = 0 := by
      apply (two.mul un).mul_right_eq_zero.mp
      linear_combination z
    have c : C (p^e) (rank (p^e)) = -(-1)^m := by
      rw [em,(addP _ _ _).2,← normP,cz]
      ring
    split
    next rem =>
      have om : Odd m := (Nat.odd_iff.mpr (show k % 2 = 1 by omega)).mul ot
      apply countP (by decide : 0 < 1)
      rw [c,om.neg_one_pow,neg_neg,orderOf_one]
    next rem =>
      have ev : Even m := (Nat.even_iff.mpr (show k % 2 = 0 by omega)).mul_right t
      apply countP (by decide : 0 < 2)
      rw [c,ev.neg_one_pow,negOrder hn]
