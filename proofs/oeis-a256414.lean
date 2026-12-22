import OMAStatements.S_oeis_a256414

/-! The first multiple of a new prime in the two-back greedy sequence
is its product with a prime from the earlier term. This leaves at most
two steps before the prime itself must occur. -/

namespace KoaOkano.GreedyPrimeOrder

open OMA.S_oeis_a256414

noncomputable def v : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => OMA.S_oeis_a256414.next (terms k)

private theorem history (k : ℕ) : (terms k).reverse = (List.range (k+3)).map v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih, show k+1+3=k+3+1 by omega, @List.range_succ (k+3), List.map_append]
    rfl

private theorem history_mem {k x : ℕ} : x ∈ terms k ↔ ∃ i < k+3, v i = x := by
  rw [← List.mem_reverse, history]
  simp

private theorem original (i : ℕ) : A121217 (i+1) = v i := by
  simp [A121217, history, List.getD_eq_getElem?_getD, show i < i+3 by omega]

private theorem feeder (k : ℕ) : (terms k).getD 1 0 = v (k+1) := by
  rcases k with _ | k
  · rfl
  rcases k with _ | k <;> rfl

private theorem le_list_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | h
    · omega
    · have := ih h
      omega

private theorem admissible (k : ℕ) (hf : 1 < v (k+1)) :
    0 < v (k+3) ∧ v (k+3) ∉ terms k ∧ 1 < Nat.gcd (v (k+3)) (v (k+1)) := by
  let M := ((terms k).sum+1)*v (k+1)
  have hb : (terms k).sum < M := by
    dsimp [M]
    nlinarith [Nat.mul_le_mul_left ((terms k).sum+1) (show 1 ≤ v (k+1) by omega)]
  have hnot : M ∉ terms k := fun h => (Nat.not_le.mpr hb) (le_list_sum h)
  have hg : Nat.gcd M (v (k+1)) = v (k+1) := by simp [M]
  have hex : {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m ((terms k).getD 1 0)}.Nonempty :=
    ⟨M, by omega, hnot, by rw [feeder,hg]; exact hf⟩
  have hs := Nat.sInf_mem hex
  change 0 < v (k+3) ∧ v (k+3) ∉ terms k ∧ 1 < Nat.gcd (v (k+3)) ((terms k).getD 1 0) at hs
  rwa [feeder] at hs

private theorem large (i : ℕ) (hi : 1 ≤ i) : 1 < v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < 3
    · interval_cases i <;> simp_all [v]
    obtain ⟨k, rfl⟩ : ∃ k, i=k+3 := ⟨i-3, by omega⟩
    have a := admissible k (ih (k+1) (by omega) (by omega))
    have d := Nat.le_of_dvd a.1 (Nat.gcd_dvd_left (v (k+3)) (v (k+1)))
    omega

private theorem positive (i : ℕ) : 0 < v i := by
  cases i with
  | zero => decide
  | succ i => exact (large (i+1) (by omega)).trans' (by decide)

private theorem unused {k i : ℕ} (hi : i < k+3) : v i ≠ v (k+3) := by
  intro h
  exact (admissible k (large (k+1) (by omega))).2.1 (history_mem.mpr ⟨i, hi, h⟩)

private theorem unique {i j : ℕ} (h : v i = v j) : i=j := by
  suffices aux : ∀ a b : ℕ, a < b → v a ≠ v b by
    rcases lt_trichotomy i j with l | e | g
    · exact False.elim (aux i j l h)
    · exact e
    · exact False.elim (aux j i g h.symm)
  intro a b hab
  by_cases small : b < 3
  · interval_cases b <;> interval_cases a <;> decide
  obtain ⟨k,rfl⟩ : ∃ k, b=k+3 := ⟨b-3,by omega⟩
  exact unused hab

private theorem minimal {k m : ℕ} (hm : 0 < m) (fresh : ∀ i < k+3, v i ≠ m)
    (hg : 1 < Nat.gcd m (v (k+1))) : v (k+3) ≤ m := by
  apply Nat.sInf_le (s := {t : ℕ | 0 < t ∧ t ∉ terms k ∧ 1 < Nat.gcd t ((terms k).getD 1 0)})
  exact ⟨hm, fun h => by obtain ⟨i,hi,e⟩ := history_mem.mp h; exact fresh i hi e,
    by rwa [feeder]⟩

private theorem prior {k m : ℕ} (hm : 0 < m) (hlt : m < v (k+3))
    (hg : 1 < Nat.gcd m (v (k+1))) : ∃ i < k+3, v i = m := by
  by_contra! bad
  exact (Nat.not_le.mpr hlt) (minimal hm bad hg)

private theorem gcd_gt {q a b : ℕ} (hq : q.Prime) (ha : 0 < a)
    (qa : q ∣ a) (qb : q ∣ b) : 1 < Nat.gcd a b :=
  hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha) (Nat.dvd_gcd qa qb))

/-- The first multiple of a prime greater than three is its product with
a prime already present two positions earlier. -/
private theorem first_shape {p t : ℕ} (hp : p.Prime) (big : 3 < p) (div : p ∣ v t)
    (first : ∀ i < t, ¬p ∣ v i) :
    ∃ k q, t=k+3 ∧ q.Prime ∧ q ∣ v (k+1) ∧ v t=q*p := by
  have ht : 3≤t := by
    by_contra! small
    have vl : v t ≤ 3 := by interval_cases t <;> decide
    have := Nat.le_of_dvd (positive t) div
    omega
  obtain ⟨k,rfl⟩ : ∃ k, t=k+3 := ⟨t-3,by omega⟩
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (v (k+3)) (v (k+1)) ≠ 1 from
    (admissible k (large (k+1) (by omega))).2.2.ne')
  have qt := qd.trans (Nat.gcd_dvd_left _ _)
  have qf := qd.trans (Nat.gcd_dvd_right _ _)
  have ne : q ≠ p := by rintro rfl; exact first (k+1) (by omega) qf
  have cp := hq.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have lower := Nat.le_of_dvd (positive (k+3)) (cp.mul_dvd_of_dvd_of_dvd qt div)
  have pos := Nat.mul_pos hq.pos hp.pos
  have upper : v (k+3) ≤ q*p := by
    apply minimal pos
    · intro i hi eq
      apply first i hi
      rw [eq]; simp
    · exact gcd_gt hq pos (by simp) qf
  exact ⟨k,q,rfl,hq,qf,le_antisymm upper lower⟩

/-- Once the first multiple of a prime occurs, the prime itself occurs
within two more places. -/
private theorem soon {p t : ℕ} (hp : p.Prime) (div : p ∣ v t) (first : ∀ i < t, ¬p ∣ v i) :
    ∃ i ≤ t+2, v i=p := by
  by_cases big : 3 < p
  · obtain ⟨k,q,rfl,hq,qf,shape⟩ := first_shape hp big div first
    by_cases earlier : ∃ i < k+3+2, v i=p
    · obtain ⟨i,hi,e⟩ := earlier
      exact ⟨i,hi.le,e⟩
    have bound : v (k+2+3) ≤ p := by
      apply minimal hp.pos
      · intro i hi e
        exact earlier ⟨i,by omega,e⟩
      · exact gcd_gt hp hp.pos (dvd_refl p) div
    obtain ⟨l,hl,ld⟩ := Nat.exists_prime_and_dvd
      (admissible (k+2) (large (k+2+1) (by omega))).2.2.ne'
    have lw := ld.trans (Nat.gcd_dvd_left _ _)
    have lm : l ∣ v (k+3) := ld.trans (Nat.gcd_dvd_right _ _)
    rw [shape] at lm
    rcases hl.dvd_mul.mp lm with lq | lp
    · have leq := (Nat.prime_dvd_prime_iff_eq hl hq).mp lq
      subst l
      have small : v (k+2+3)<v (k+3) := by
        rw [shape]
        exact bound.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hp.pos)
      obtain ⟨i,hi,e⟩ := prior (positive (k+2+3)) small (gcd_gt hq (positive _) lw qf)
      exact False.elim (unused (k:=k+2) (by omega : i < k+2+3) e)
    · have leq := (Nat.prime_dvd_prime_iff_eq hl hp).mp lp
      subst l
      exact ⟨k+2+3,by omega,le_antisymm bound (Nat.le_of_dvd (positive _) lw)⟩
  · have small : p=2 ∨ p=3 := by have := hp.two_le; omega
    rcases small with rfl | rfl
    · exact ⟨1,by omega,rfl⟩
    · exact ⟨2,by omega,rfl⟩

private theorem ordered {i j : ℕ} (hp : (v i).Prime) (hr : (v j).Prime)
    (lt : v i < v j) : i < j := by
  classical
  let p := v i
  let r := v j
  have pdef : v i=p := rfl
  have rdef : v j=r := rfl
  change p.Prime at hp
  change r.Prime at hr
  change p < r at lt
  by_cases big : 3 < r
  · have existsR : ∃ t, r ∣ v t := ⟨j,dvd_refl _⟩
    let t := Nat.find existsR
    have rt : r ∣ v t := Nat.find_spec existsR
    have first : ∀ k < t, ¬r ∣ v k := fun _ h => Nat.find_min existsR h
    obtain ⟨k,q,tk,hq,qf,shape⟩ := first_shape hr big rt first
    have tj : t < j := by
      have tle : t≤j := Nat.find_min' existsR (dvd_refl _)
      have not_eq : t≠j := by
        intro h
        rw [h,rdef] at shape
        have bigger : r < q*r := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hr.pos
        omega
      omega
    have small : q*p < v (k+3) := by
      rw [←tk,shape]
      exact Nat.mul_lt_mul_of_pos_left lt hq.pos
    have qp := Nat.mul_pos hq.pos hp.pos
    obtain ⟨a,ha,divisor⟩ := prior qp small (gcd_gt hq qp (by simp) qf)
    have pa : p ∣ v a := by rw [divisor]; simp
    have existsP : ∃ u, p ∣ v u := ⟨a,pa⟩
    let u := Nat.find existsP
    have ua : u≤a := Nat.find_min' existsP pa
    obtain ⟨h,hh,he⟩ := soon hp (Nat.find_spec existsP) (fun _ hx => Nat.find_min existsP hx)
    have eq := unique (he.trans pdef.symm)
    have ij : i≠j := by rintro rfl; exact lt_irrefl _ lt
    change h≤u+2 at hh
    omega
  · have pp := hp.two_le
    have pairs : p=2 ∧ r=3 := by omega
    have ie := unique (j:=1) (pdef.trans pairs.1)
    have je := unique (j:=2) (rdef.trans pairs.2)
    omega

end KoaOkano.GreedyPrimeOrder

open OMA.S_oeis_a256414 KoaOkano.GreedyPrimeOrder in
theorem OMA.solution : type_of% @OMA.S_oeis_a256414.main := by
  intro i j hi hj hp hr lt
  obtain ⟨a,rfl⟩ : ∃ a, i=a+1 := ⟨i-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, j=b+1 := ⟨j-1,by omega⟩
  rw [original] at hp hr
  rw [original,original] at lt
  exact Nat.succ_lt_succ (ordered hp hr lt)
