import OMAStatements.S_oeis_a256366

-- Credit: @brennanmceachran
namespace OMA.R_oeis_a256366_R1
open OMA.S_oeis_a256366 Finset

private theorem step_cons (l : List ℕ) : step l = (step l).headI :: l := by
  cases l with
  | nil => rfl
  | cons x l =>
    cases l with
    | nil => rfl
    | cons y rest =>
      simp only [step]
      split <;> rfl

private theorem hist (n : ℕ) : L (n+1) = A (n+1) :: L n := step_cons _
private theorem length_hist (n : ℕ) : (L n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist, ih]

private theorem in_hist {v n : ℕ} : v ∈ L n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ A i = v := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [hist, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i,hi,hi',he⟩)
      · exact ⟨_,by omega,le_rfl,rfl⟩
      · exact ⟨i,hi,by omega,he⟩
    · rintro ⟨i,hi,hi',he⟩
      rcases Nat.lt_or_eq_of_le hi' with h | rfl
      · exact Or.inr ⟨i, hi, by omega, he⟩
      · exact Or.inl he.symm

private theorem greedy (n : ℕ) : A (n+4) = sInf (({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ)) := by
  have hh := length_hist (n+3)
  rw [hist (n+2), hist (n+1)] at hh
  change (step (L (n+3))).headI = _
  rw [hist (n+2), hist (n+1)]
  simp only [step, hh, show ¬ n+3 < 3 by omega, if_false]
  rfl

private theorem extendible {n : ℕ} (hy : 2 ≤ A (n+2)) (hx : 2 ≤ A (n+3))
    (hc : Nat.Coprime (A (n+2)) (A (n+3))) : (({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ)).Nonempty := by
  classical
  let M := (range (n+4)).sup A
  have bound {j : ℕ} (hj : j < n+4) : A j ≤ M := le_sup (f := A) (mem_range.mpr hj)
  obtain ⟨P,hP,primeP⟩ := Nat.exists_infinite_primes (M+1)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (by omega : A (n+2) ≠ 1)
  have cpy := primeP.coprime_iff_not_dvd.mpr (fun d =>
    (Nat.lt_of_le_of_lt (bound (by omega)) (by omega : M < P)).not_ge (Nat.le_of_dvd (by omega : 0 < A (n+2)) d))
  have cpx := primeP.coprime_iff_not_dvd.mpr (fun d =>
    (Nat.lt_of_le_of_lt (bound (by omega)) (by omega : M < P)).not_ge (Nat.le_of_dvd (by omega : 0 < A (n+3)) d))
  refine ⟨P*q, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i,_,hi,eq⟩ := in_hist.mp h
    have bb := bound (j := i) (by omega)
    have := Nat.le_mul_of_pos_right P hq.pos
    omega
  · rwa [Nat.gcd_comm, Nat.gcd_mul_of_coprime_of_dvd cpy dq]
  · exact cpx.symm.mul_right (hc.of_dvd_left dq).symm

private theorem properties (n : ℕ) : 2 ≤ A (n+2) ∧ 2 ≤ A (n+3) ∧
    Nat.Coprime (A (n+2)) (A (n+3)) ∧ A (n+4) ∈ ({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ) := by
  have step_spec (k : ℕ) (hy : 2 ≤ A (k+2)) (hx : 2 ≤ A (k+3))
      (c : Nat.Coprime (A (k+2)) (A (k+3))) : A (k+4) ∈ ({m : ℕ | m ∉ L (k+3) ∧ (Nat.gcd (A (k+2)) m).Prime ∧ Nat.Coprime (A (k+3)) m} : Set ℕ) := by
    rw [greedy]; exact Nat.sInf_mem (extendible hy hx c)
  induction n with
  | zero =>
    have hy : A 2 = 2 := rfl
    have hx : A 3 = 3 := rfl
    have cp : Nat.Coprime (A 2) (A 3) := by rw [hy,hx]; decide
    have hx2 : 2 ≤ A 3 := by omega
    exact ⟨hy.ge,hx2,cp,step_spec 0 hy.ge hx2 cp⟩
  | succ k ih =>
    obtain ⟨hy,hx,_,_,prime,c⟩ := ih
    have hz : 2 ≤ A (k+4) := by
      by_contra! small
      interval_cases h : A (k+4) <;> simp_all [Nat.Coprime, Nat.not_prime_one]
    exact ⟨hx,hz,c,step_spec (k+1) hx hz c⟩

private theorem late_large (B : ℕ) : ∃ N, ∀ n ≥ N, B < A (n+4) := by
  let f := fun n => A (n+4)
  have neq {i j : ℕ} (hlt : i < j) : f i ≠ f j := by
    intro h
    apply (properties j).2.2.2.1
    exact in_hist.mpr ⟨i+4,by omega,by omega,h⟩
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with l | e | l
    · exact (neq l eq).elim
    · exact e
    · exact (neq l eq.symm).elim
  exact Filter.eventually_atTop.mp (inj.nat_tendsto_atTop.eventually_gt_atTop B)

/-- Every prime divides arbitrarily late terms of the underlying sequence.
A complete Lean proof is available at https://lefttoask.com/contribute/cf4710009ed7d1128796
and follows the prime-power idea of Applegate et al. for the Yellowstone permutation. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ i ≥ N, p ∣ A (i+2)

theorem every_prime_occurs (recurrence : H1) {p : ℕ} (hp : p.Prime) : ∃ k ≥ 2, a k = p := by
  by_contra! missing
  have unused (n : ℕ) : p ∉ L n := by
    intro mem
    obtain ⟨j,hj,_,e⟩ := in_hist.mp mem
    match j with
    | 0 => omega
    | 1 => exact hp.ne_one e.symm
    | 2 | 3 =>
      first
      | exact missing 2 (by decide) ((Nat.prime_dvd_prime_iff_eq (properties 0).2.2.2.2.1 hp).mp
          (e ▸ (Nat.gcd_dvd_left (A 2) (A 4))))
      | exact missing 3 (by decide) ((Nat.prime_dvd_prime_iff_eq (properties 1).2.2.2.2.1 hp).mp
          (e ▸ (Nat.gcd_dvd_left (A 3) (A 5))))
    | i+4 =>
      apply missing (i+2) (by omega)
      apply (Nat.prime_dvd_prime_iff_eq (properties i).2.2.2.2.1 hp).mp
      rw [← e]
      exact Nat.gcd_dvd_right .. 
  obtain ⟨N,hN⟩ := late_large p
  obtain ⟨i,hi,d⟩ := recurrence p hp N
  apply (hN i hi).not_ge
  rw [greedy]
  apply Nat.sInf_le (s := ({m : ℕ | m ∉ L (i+3) ∧ (Nat.gcd (A (i+2)) m).Prime ∧ Nat.Coprime (A (i+3)) m} : Set ℕ))
  exact ⟨unused _, by rwa [Nat.gcd_eq_right d], ((properties i).2.2.1.of_dvd_left d).symm⟩

/-- At the first entry divisible by a fresh prime q, every smaller prime has
appeared as a divisor strictly earlier. The replacement argument in the
OEIS A256366 comment is due to Danny Rorabaugh (2015). -/
theorem earlier_divisor {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (lo : 2 ≤ n) (dq : q ∣ A n) :
    ∃ i, 2 ≤ i ∧ i < n ∧ p ∣ A i := by
  by_contra! missing
  have noP {j : ℕ} (hj : 1 ≤ j) (hj' : j < n) : ¬p ∣ A j := by
    rcases eq_or_lt_of_le hj with e | h
    · subst j; exact fun d => hp.not_dvd_one d
    · exact missing j (by omega) hj'
  have noQ (j : ℕ) (h : 2 ≤ j) (hj : j ≤ n) : ¬q ∣ A j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hit
      by_cases sm : j ≤ 3
      · interval_cases j
        · change q ∣ 2 at hit
          have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hit
          have := hp.two_le; omega
        · change q ∣ 3 at hit
          have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hit
          have hp2 : p = 2 := by have := hp.two_le; omega
          exact noP (j := 2) (by decide) (by omega) (by rw [hp2]; exact dvd_refl 2)
      obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
      let s := a (k+2)
      have ps : s.Prime := (properties k).2.2.2.2.1
      have ds : s ∣ A (k+2) := Nat.gcd_dvd_left ..
      have dt : s ∣ A (k+4) := Nat.gcd_dvd_right ..
      have dis : q ≠ s := fun eq => ih (k+2) (by omega) (by omega) (by omega) (eq ▸ ds)
      have both := ((Nat.coprime_primes hq ps).mpr dis).mul_dvd_of_dvd_of_dvd hit dt
      have pos : 2 ≤ A (k+4) := (properties (k+2)).1
      have lower := Nat.le_of_dvd (by omega : 0 < A (k+4)) both
      have member : p*s ∈ ({m : ℕ | m ∉ L (k+3) ∧ (Nat.gcd (A (k+2)) m).Prime ∧ Nat.Coprime (A (k+3)) m} : Set ℕ) := by
        refine ⟨?_,?_,?_⟩
        · intro mem
          obtain ⟨t,ht,ht',he⟩ := in_hist.mp mem
          exact noP ht (by omega) (he ▸ dvd_mul_right p s)
        · rw [Nat.gcd_comm, Nat.gcd_mul_of_coprime_of_dvd
            (hp.coprime_iff_not_dvd.mpr (noP (by omega) (by omega))) ds]
          exact ps
        · exact (hp.coprime_iff_not_dvd.mpr (noP (by omega) (by omega))).symm.mul_right
            ((properties k).2.2.1.of_dvd_left ds).symm
      have upper : A (k+4) ≤ p*s := by rw [greedy]; exact Nat.sInf_le member
      exact (Nat.mul_lt_mul_of_pos_right lt ps.pos).not_ge (lower.trans upper)
  exact noQ n lo le_rfl dq

/-- Any counterexample to first-gcd ordering must involve a smaller prime
whose very first multiple fails to transmit it across the next two slots. -/
theorem delayed_of_inversion {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hk : 2 ≤ k) (eq : a k = q)
    (miss : ∀ j, 2 ≤ j → j < k → a j ≠ p) :
    ∃ t, 2 ≤ t ∧ t < k ∧ p ∣ A t ∧
      (∀ j, 2 ≤ j → j < t → ¬p ∣ A j) ∧ a t ≠ p ∧ A (t+2) < p := by
  classical
  have dq : q ∣ A k := eq ▸ Nat.gcd_dvd_left (A k) (A (k+2))
  let F (t : ℕ) := 2 ≤ t ∧ t < k ∧ p ∣ A t
  have ex : ∃ t, F t := earlier_divisor hp hq hlt hk dq
  let t := Nat.find ex
  obtain ⟨ht,htk,dt⟩ := Nat.find_spec ex
  change 2 ≤ t at ht
  change t < k at htk
  change p ∣ A t at dt
  have first (j : ℕ) (j2 : 2 ≤ j) (jt : j < t) : ¬p ∣ A j :=
    fun d => (Nat.find_min ex jt) ⟨j2,by omega,d⟩
  have differing := miss t ht htk
  refine ⟨t, ht, htk, dt, first, differing, ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, t=i+2 := ⟨t-2,by omega⟩
  rw [hi] at first differing dt ⊢
  have unused : p ∉ L (i+3) := by
    intro mem
    obtain ⟨j,hj,hj',ej⟩ := in_hist.mp mem
    have divj : p ∣ A j := ej ▸ dvd_refl _
    by_cases old : j < i+2
    · rcases eq_or_lt_of_le hj with e | e
      · subst j; exact hp.not_dvd_one divj
      · exact first j (by omega) old divj
    rcases (by omega : j = i+2 ∨ j = i+3) with e | e
    · subst j
      have prime := (properties i).2.2.2.2.1
      apply differing
      apply (Nat.prime_dvd_prime_iff_eq prime hp).mp
      exact ej ▸ Nat.gcd_dvd_left (A (i+2)) (A (i+4))
    · subst j
      have c := ((properties i).2.2.1.of_dvd_left dt).of_dvd_right divj
      exact hp.ne_one (by simpa [Nat.Coprime] using c)
  have le : A (i+4) ≤ p := by
    rw [greedy]; apply Nat.sInf_le (s := ({m : ℕ | m ∉ L (i+3) ∧ (Nat.gcd (A (i+2)) m).Prime ∧ Nat.Coprime (A (i+3)) m} : Set ℕ))
    exact ⟨unused,by rwa [Nat.gcd_eq_right dt],((properties i).2.2.1.of_dvd_left dt).symm⟩
  apply lt_of_le_of_ne le
  intro e
  apply differing
  change Nat.gcd (A (i+2)) (A (i+4)) = p
  rw [e, Nat.gcd_eq_right dt]

private theorem certified_step (x y z : ℕ) (l : List ℕ)
    (len : 3 ≤ (x :: y :: l).length)
    (ok : z ∉ x :: y :: l ∧ (Nat.gcd y z).Prime ∧ Nat.gcd x z = 1)
    (minimal : ∀ w : Fin z, ¬(w.val ∉ x :: y :: l ∧
      (Nat.gcd y w.val).Prime ∧ Nat.gcd x w.val = 1)) :
    step (x :: y :: l) = z :: x :: y :: l := by
  let S := {v : ℕ | v ∉ x :: y :: l ∧ (Nat.gcd y v).Prime ∧ Nat.gcd x v = 1}
  have present : sInf S ∈ S := Nat.sInf_mem ⟨z,ok⟩
  have e : sInf S = z := le_antisymm (Nat.sInf_le ok) (Nat.le_of_not_gt
    (fun small => minimal ⟨_,small⟩ present))
  simp only [step,not_lt.mpr len,if_false]
  exact congrArg (fun v => v :: x :: y :: l) e

private theorem prefix3 : L 3 = [3,2,1] := rfl
private theorem prefix4 : L 4 = [4, 3, 2, 1] := by
  change step (L 3) = _
  rw [prefix3]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix5 : L 5 = [9, 4, 3, 2, 1] := by
  change step (L 4) = _
  rw [prefix4]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix6 : L 6 = [10, 9, 4, 3, 2, 1] := by
  change step (L 5) = _
  rw [prefix5]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix7 : L 7 = [21, 10, 9, 4, 3, 2, 1] := by
  change step (L 6) = _
  rw [prefix6]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix8 : L 8 = [5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 7) = _
  rw [prefix7]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix9 : L 9 = [6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 8) = _
  rw [prefix8]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix10 : L 10 = [25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 9) = _
  rw [prefix9]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix11 : L 11 = [8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 10) = _
  rw [prefix10]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix12 : L 12 = [15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 11) = _
  rw [prefix11]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix13 : L 13 = [14, 15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 12) = _
  rw [prefix12]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix14 : L 14 = [27, 14, 15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 13) = _
  rw [prefix13]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix15 : L 15 = [7, 27, 14, 15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 14) = _
  rw [prefix14]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)

private theorem small_order {p q k : ℕ} (hp : p.Prime) (small : p ≤ 7)
    (lt : p < q) (hk : 2 ≤ k) (eq : a k = q) : ∃ j, 2 ≤ j ∧ j < k ∧ a j = p := by
  have g2 : a 2 = 2 := by
    change Nat.gcd (L 2).headI (L 4).headI = _
    rw [show L 2 = [2,1] by rfl, prefix4]
    decide
  have g3 : a 3 = 3 := by
    change Nat.gcd (L 3).headI (L 5).headI = _
    rw [prefix3, prefix5]
    decide
  have g4 : a 4 = 2 := by
    change Nat.gcd (L 4).headI (L 6).headI = _
    rw [prefix4, prefix6]
    decide
  have g5 : a 5 = 3 := by
    change Nat.gcd (L 5).headI (L 7).headI = _
    rw [prefix5, prefix7]
    decide
  have g6 : a 6 = 5 := by
    change Nat.gcd (L 6).headI (L 8).headI = _
    rw [prefix6, prefix8]
    decide
  have g7 : a 7 = 3 := by
    change Nat.gcd (L 7).headI (L 9).headI = _
    rw [prefix7, prefix9]
    decide
  have g8 : a 8 = 5 := by
    change Nat.gcd (L 8).headI (L 10).headI = _
    rw [prefix8, prefix10]
    decide
  have g9 : a 9 = 2 := by
    change Nat.gcd (L 9).headI (L 11).headI = _
    rw [prefix9, prefix11]
    decide
  have g10 : a 10 = 5 := by
    change Nat.gcd (L 10).headI (L 12).headI = _
    rw [prefix10, prefix12]
    decide
  have g11 : a 11 = 2 := by
    change Nat.gcd (L 11).headI (L 13).headI = _
    rw [prefix11, prefix13]
    decide
  have g12 : a 12 = 3 := by
    change Nat.gcd (L 12).headI (L 14).headI = _
    rw [prefix12, prefix14]
    decide
  have g13 : a 13 = 7 := by
    change Nat.gcd (L 13).headI (L 15).headI = _
    rw [prefix13, prefix15]
    decide
  have possibilities : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | decide | contradiction
  rcases possibilities with rfl | rfl | rfl | rfl
  · refine ⟨2,by decide,?_,g2⟩
    by_contra! h
    interval_cases k <;> omega
  · refine ⟨3,by decide,?_,g3⟩
    by_contra! h
    interval_cases k <;> omega
  · refine ⟨6,by decide,?_,g6⟩
    by_contra! h
    interval_cases k <;> omega
  · refine ⟨13,by decide,?_,g13⟩
    by_contra! h
    interval_cases k <;> omega

/-- At its first multiple, a prime above seven prevents a drop below itself two
terms later. This is a local sufficient condition for the ordering conjecture.
The exception at seven is real: A(7)=21 and A(9)=6. -/
def H2 : Prop := ∀ p t : ℕ, p.Prime → 7 < p → 2 ≤ t → p ∣ A t →
    (∀ j, 2 ≤ j → j < t → ¬p ∣ A j) → p ≤ A (t+2)


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256366.main := by
  intro recurrence local_bound
  refine ⟨fun _ hp => every_prime_occurs recurrence hp, ?_⟩
  intro p q hp hq lt k hk eq
  by_cases small : p ≤ 7
  · exact small_order hp small lt hk eq
  by_contra! miss
  obtain ⟨t,ht,_,dv,first,_,drop⟩ := delayed_of_inversion hp hq lt hk eq miss
  exact drop.not_ge (local_bound p t hp (by omega) ht dv first)

end OMA.R_oeis_a256366_R1
