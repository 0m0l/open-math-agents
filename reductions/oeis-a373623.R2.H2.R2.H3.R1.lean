import OMAReductions.R_oeis_a373623_R2_H2_R2

/-!
# An adjacent odd competitor at doubled prime powers in A373623

Write e = 2 p^j and y = e+1. Consider exponents with q dividing y, no
other prime up to L dividing y, and predecessor y-2q or y+2q at e.
These are the two nearest other odd multiples of q to y. Take q = 3
except for p = 3, when q = 7. Before testing the predecessor, both
choices give an infinite arithmetic progression (see supply).

The first proposed estimate counts the lower predecessor. The second
counts earlier choices of y by distant targets without distinguishing
which predecessor occurs. An earlier choice in the lower case could
not use q, so must be one of those distant choices. The two estimates
leave a fresh y, which beats every even candidate. The factor q-1 is
a proposed separating threshold. Neither frequency estimate is proved.

Source: https://oeis.org/A373623
-/

namespace OMA.R_oeis_a373623_R2_H2_R2_H3_R1

open OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2
open scoped Classical

/-- In arbitrarily late nonempty samples, at least 1/(q-1) of the
two possible predecessor occurrences are on the lower side. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    let q := if p=3 then 7 else 3
    ∀ L : ℕ, 3 ≤ L → ∀ B : ℕ, ∃ N ≥ B,
    let M := (Finset.Ioc N (2*N)).filter fun j =>
      let e := 2*p^j
      let y := e+1
      q ∣ y ∧ (∀ r : ℕ, r.Prime → r ≤ L → r ∣ y → r=q) ∧
      ∃ k : ℕ, (terms (k+1)).headD 0 = e ∧
        ((terms k).headD 0 + 2*q = y ∨ (terms k).headD 0 = y + 2*q)
    0 < M.card ∧ M.card ≤ (q-1) * (M.filter (fun j : ℕ =>
      ∃ k : ℕ, (terms (k+1)).headD 0 = 2*p^j ∧ (terms k).headD 0 + 2*q = 2*p^j+1)).card

/-- For some cutoff, less than 1/(q-1) of each sufficiently late
nonempty sample has an early choice through a distant odd target
coprime to q with a large common divisor. The sign is unrestricted. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    let q := if p=3 then 7 else 3
    ∃ L : ℕ, 3 ≤ L ∧ ∃ B : ℕ, ∀ N ≥ B,
    let M := (Finset.Ioc N (2*N)).filter fun j =>
      let e := 2*p^j
      let y := e+1
      q ∣ y ∧ (∀ r : ℕ, r.Prime → r ≤ L → r ∣ y → r=q) ∧
      ∃ k : ℕ, (terms (k+1)).headD 0 = e ∧
        ((terms k).headD 0 + 2*q = y ∨ (terms k).headD 0 = y + 2*q)
    0 < M.card → (q-1) * (M.filter (fun j : ℕ =>
      let e := 2*p^j
      let y := e+1
      ∃ i : ℕ, (terms (i+1)).headD 0 = y ∧ e ∉ terms i ∧
        let T := target (terms i)
        Odd T ∧ ¬ q ∣ T ∧ L < y.gcd T ∧ (T+2*L < y ∨ y+2*L < T))).card < M.card

variable {p r q L j t e u k : ℕ}

/-- Powers in a single progression are 1 modulo every small
prime other than the base. -/
lemma period (hp : p.Prime) (hr : r.Prime) (ne : p ≠ r) (le : r ≤ L) (t : ℕ) :
    p ^ ((L-1).factorial*t) ≡ 1 [MOD r] := by
  have h := Nat.ModEq.pow_card_sub_one_eq_one hr ((Nat.coprime_primes hp hr).mpr ne)
  have dr : r-1 ∣ (L-1).factorial :=
    Nat.dvd_factorial (by have := hr.two_le; omega) (by omega)
  obtain ⟨d,hd⟩ := dvd_mul_of_dvd_left dr t
  rw [hd,pow_mul]
  simpa using h.pow d

lemma tag_prime (p : ℕ) : Nat.Prime (if p=3 then 7 else 3) := by
  split <;> decide

/-- On these exponents the only possible small prime factor of e+1
is 3 for p ≠ 3 and 7 for p = 3. It always occurs. -/
lemma factors (hp : p.Prime) (hj : 0 < j)
    (hj' : j = (L-1).factorial*t + (if p=3 then 1 else 0))
    (hr : r.Prime) (le : r ≤ L) :
    r ∣ 2*p^j+1 ↔ r = (if p=3 then 7 else 3) := by
  let d := if p=3 then 7 else 3
  have pd : d.Prime := tag_prime p
  by_cases same : p=r
  · subst r
    have notdvd : ¬ p ∣ 2*p^j+1 := fun h => hp.not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_pow_self p hj.ne') 2)).mpr h)
    simp only [notdvd, false_iff]
    split <;> omega
  have h := period hp hr same le t
  have mod : 2*p^j+1 ≡ d [MOD r] := by
    rw [hj',pow_add]
    have z := ((Nat.ModEq.refl 2).mul (h.mul (Nat.ModEq.refl
      (p ^ (if p=3 then 1 else 0 : ℕ))))).add (Nat.ModEq.refl 1)
    by_cases h3 : p=3
    · subst p
      simpa [d] using z
    · simpa [d,h3] using z
  exact (mod.dvd_iff dvd_rfl).trans ((Nat.prime_dvd_prime_iff_eq hr pd))

lemma gap (ht : Odd t) (hy : Odd e) (ne : t ≠ e)
    (hr : r.Prime) (tr : r ∣ t) (er : r ∣ e) (lt : L < r) :
    t+2*L < e ∨ e+2*L < t := by
  have even_dist {a b : ℕ} (ha : Odd a) (hb : Odd b) (da : r ∣ a) (db : r ∣ b)
      (ab : a < b) : a+2*L < b := by
    have ep : Even (b-a) := by
      have := Nat.odd_iff.mp ha
      have := Nat.odd_iff.mp hb
      exact Nat.even_iff.mpr (by omega)
    have rn : r ≠ 2 := by intro h; subst r; exact ha.not_two_dvd_nat da
    have dv := ((Nat.coprime_primes Nat.prime_two hr).mpr rn.symm).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp ep) (Nat.dvd_sub db da)
    have := Nat.le_of_dvd (by omega : 0 < b-a) dv
    omega
  exact (lt_or_gt_of_ne ne).imp (even_dist ht hy tr er) (even_dist hy ht er tr)

/-- The arithmetic filter alone contains a full progression. It is the
incidence of the two predecessors on that filter that is unresolved. -/
lemma supply (hp : p.Prime) (L : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ t : ℕ, 0 < t →
      let j := M*t + (if p=3 then 1 else 0)
      let q := if p=3 then 7 else 3
      q ∣ 2*p^j+1 ∧ ∀ r : ℕ, r.Prime → r ≤ L → r ∣ 2*p^j+1 → r=q := by
  let K := max L 7
  refine ⟨(K-1).factorial,Nat.factorial_pos _,?_⟩
  intro t ht j q
  have hj : 0 < j := by unfold j; positivity
  have eq : j = (K-1).factorial*t + (if p=3 then 1 else 0) := rfl
  have lq : q ≤ K := by unfold q K; split <;> omega
  refine ⟨(factors hp hj eq (tag_prime p) lq).mpr rfl,?_⟩
  exact fun _ pr le d => (factors hp hj eq pr (le.trans (le_max_left L 7))).mp d

lemma grows {i k : ℕ} (hi : i ≤ k) : terms i ⊆ terms k := by
  intro x h
  rcases mem_terms.mp h with rfl|rfl|⟨j,hj,rfl⟩
  · exact mem_terms.mpr (.inl rfl)
  · exact mem_terms.mpr (.inr (.inl rfl))
  · exact past (hj.trans hi)

lemma target_seen (i : ℕ) : target (terms i) ∈ terms i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tstep]
    split
    · exact grows (Nat.le_succ i) ih
    · exact past (Nat.le_succ i)

lemma head_new {i : ℕ} (hi : i < k) (hk : (terms k).headD 0 = u) :
    u ∉ terms i := by
  cases k with
  | zero => omega
  | succ n =>
    intro h
    exact (selected n).1.2.1 (hk.symm ▸ grows (by omega : i ≤ n) h)

/-- If the right neighbor was already used, it was taken using
a large prime and an odd target more than 2L away. The smaller odd
predecessor u was available then and excludes a choice through q. -/
lemma earlier (he : 4 ≤ e) (ee : Even e)
    (pr : q.Prime) (small : ∀ r : ℕ, r.Prime → r ≤ L → r ∣ e+1 → r=q)
    (ku : (terms k).headD 0 = u) (ke : (terms (k+1)).headD 0 = e)
    (lt : u < e) (qu : q ∣ u) (old : e+1 ∈ terms k) :
    ∃ i : ℕ, (terms (i+1)).headD 0 = e+1 ∧ e ∉ terms i ∧
      let T := target (terms i)
      Odd T ∧ ¬ q ∣ T ∧ L < (e+1).gcd T ∧ (T+2*L < e+1 ∨ e+1+2*L < T) := by
  obtain ⟨i,ik,atY⟩ : ∃ i : ℕ, i < k ∧ (terms (i+1)).headD 0 = e+1 := by
    rcases mem_terms.mp old with bad|bad|⟨h,hh,eq⟩
    · omega
    · omega
    cases h with
    | zero =>
      change 3 = e+1 at eq
      omega
    | succ i => exact ⟨i,hh,eq⟩
  have miss : e ∉ terms i := by
    intro seen
    exact (selected k).1.2.1 (ke.symm ▸ grows ik.le seen)
  have choose := selected i
  rw [atY] at choose
  let T := target (terms i)
  have pu : 0 < u := by have := head_gt_two k; omega
  have notq : ¬ q ∣ T := by
    intro h
    have d : 1 < u.gcd T := pr.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pu) (Nat.dvd_gcd qu h))
    have := choose.2 ⟨pu,head_new ik ku,d⟩
    omega
  have oddT : Odd T := by
    by_contra no
    have d := Nat.dvd_gcd (even_iff_two_dvd.mp ee)
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no))
    have h : 1 < e.gcd T := lt_of_lt_of_le (by decide : 1 < 2)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < e)) d)
    have := choose.2 ⟨by omega,miss,h⟩
    omega
  have prime : 1 < (e+1).gcd T := choose.1.2.2
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt prime)
  have de := d.trans (Nat.gcd_dvd_left _ _)
  have dt := d.trans (Nat.gcd_dvd_right _ _)
  have big : L < r := by
    by_contra! le
    exact notq ((small r hr le de) ▸ dt)
  have gl := big.trans_le (Nat.le_of_dvd (by omega : 0 < (e+1).gcd T) d)
  have ne : T ≠ e+1 := by
    intro eq
    exact choose.1.2.1 (eq ▸ (show T ∈ terms i from target_seen i))
  exact ⟨i,atY,miss,oddT,notq,gl,gap oddT (ee.add_one) ne hr dt de big⟩

/-- Every unused even candidate exceeds e+1. The previous term was
odd, so the choice of e compared it against every smaller even. -/
lemma adjacent {z : ℕ} (ee : Even e) (hu : Odd ((terms k).headD 0))
    (ke : (terms (k+1)).headD 0 = e)
    (pz : 0 < z) (ez : Even z) (nz : z ∉ e :: terms k) :
    e+1 < z := by
  have et : Even (target (terms k)) := by
    have := (invariant k).2.2
    have := Nat.odd_iff.mp hu
    exact Nat.even_iff.mpr (by omega)
  have gd := Nat.dvd_gcd (even_iff_two_dvd.mp ez) (even_iff_two_dvd.mp et)
  have h : 1 < z.gcd (target (terms k)) := lt_of_lt_of_le (by decide : 1 < 2)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pz) gd)
  rw [List.mem_cons,not_or] at nz
  have := (selected k).2 ⟨pz,nz.2,h⟩
  have := Nat.even_iff.mp ee
  have := Nat.even_iff.mp ez
  omega

/-- A left occurrence outside the exceptional set has a fresh right
neighbor. This statement needs no bound on the candidate z. -/
lemma fresh_competitor (hp : p.Prime) (hj : 0 < j)
    (pr : q.Prime) (dq : q ∣ 2*p^j+1)
    (small : ∀ r : ℕ, r.Prime → r ≤ L → r ∣ 2*p^j+1 → r=q)
    (left : ∃ k : ℕ, (terms (k+1)).headD 0 = 2*p^j ∧
      (terms k).headD 0 + 2*q = 2*p^j+1)
    (no : ¬ (let e := 2*p^j
             let y := e+1
             ∃ i : ℕ, (terms (i+1)).headD 0 = y ∧ e ∉ terms i ∧
               let T := target (terms i)
               Odd T ∧ ¬ q ∣ T ∧ L < y.gcd T ∧ (T+2*L < y ∨ y+2*L < T)))
    (k : ℕ) (hu : Odd ((terms k).headD 0)) (ke : (terms (k+1)).headD 0 = 2*p^j)
    (z : ℕ) (pz : 0 < z) (ez : Even z) (nz : z ∉ 2*p^j :: terms k) :
    ∃ y : ℕ, 0 < y ∧ y < z ∧ Odd y ∧ y ∉ 2*p^j :: terms k ∧
      1 < y.gcd ((terms k).headD 0) := by
  obtain ⟨m,me,mq⟩ := left
  have eq := v_inj (me.trans ke.symm)
  have mk : m=k := by omega
  subst m
  have eq' : Even (2*p^j) := even_two_mul _
  have h4 : 4 ≤ 2*p^j := by
    have := hp.two_le.trans (Nat.le_self_pow hj.ne' p)
    omega
  have low : (terms k).headD 0 < 2*p^j := by have := pr.two_le; omega
  have du : q ∣ (terms k).headD 0 :=
    (Nat.dvd_add_iff_left (dvd_mul_left q 2)).mpr (by rwa [mq])
  have fresh : 2*p^j+1 ∉ terms k := fun old =>
    no (earlier h4 eq' pr small rfl ke low du old)
  refine ⟨2*p^j+1,by omega,adjacent eq' hu ke pz ez nz,eq'.add_one,?_,?_⟩
  · simpa using fresh
  · exact pr.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)) (Nat.dvd_gcd dq du))

theorem main : H1 → H2 → OMA.R_oeis_a373623_R2_H2_R2.H3 := by
  intro lower upper _ _ _ _ p hp op B
  let q := if p=3 then 7 else 3
  obtain ⟨L,hL,K,hK⟩ := upper p hp op
  obtain ⟨N,bn,size,lo⟩ := lower p hp op L hL (max B K)
  let M := (Finset.Ioc N (2*N)).filter fun j =>
      let e := 2*p^j
      let y := e+1
      q ∣ y ∧ (∀ r : ℕ, r.Prime → r ≤ L → r ∣ y → r=q) ∧
      ∃ k : ℕ, (terms (k+1)).headD 0 = e ∧
        ((terms k).headD 0 + 2*q = y ∨ (terms k).headD 0 = y + 2*q)
  let A := M.filter (fun j : ℕ =>
      ∃ k : ℕ, (terms (k+1)).headD 0 = 2*p^j ∧ (terms k).headD 0 + 2*q = 2*p^j+1)
  let R := M.filter (fun j : ℕ =>
      let e := 2*p^j
      let y := e+1
      ∃ i : ℕ, (terms (i+1)).headD 0 = y ∧ e ∉ terms i ∧
        let T := target (terms i)
        Odd T ∧ ¬ q ∣ T ∧ L < y.gcd T ∧ (T+2*L < y ∨ y+2*L < T))
  have small : (q-1) * R.card < M.card := hK N (le_of_max_le_right bn) size
  have large : M.card ≤ (q-1) * A.card := lo
  have lt : R.card < A.card := by
    by_contra! ge
    exact small.not_ge (large.trans (Nat.mul_le_mul_left _ ge))
  obtain ⟨j,hj,notR⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hM,left⟩ := Finset.mem_filter.mp hj
  obtain ⟨window,dq,cut,_⟩ := Finset.mem_filter.mp hM
  have low := (Finset.mem_Ioc.mp window).1
  have high : B < 2*p^j := by
    have := Nat.lt_pow_self (n := j) hp.one_lt
    have := le_of_max_le_left bn
    omega
  refine ⟨j,by omega,high,?_⟩
  intro e logE k u n odd val _ _ z pz ez nz _ _
  exact fresh_competitor hp (by omega) (tag_prime p) dq cut left
    (fun early => notR (Finset.mem_filter.mpr ⟨hM,early⟩)) k odd val z pz ez nz

end OMA.R_oeis_a373623_R2_H2_R2_H3_R1

