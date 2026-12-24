import OMAStatements.S_oeis_a249943

-- Reduction oeis-a249943.R2 of A249943: a(n) = smallest k such that the numbers 1..n appear among A098550(1), ..., A098550(k), or a(n) = 0 if there is no such k.
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a249943_R2

open OMA.S_oeis_a249943

private lemma legal (j : ℕ) :
    let l := terms j
    0 < OMA.S_oeis_a249943.next l ∧ OMA.S_oeis_a249943.next l ∉ l ∧
      Nat.gcd (OMA.S_oeis_a249943.next l) (l.getD 0 0) = 1 ∧
      1 < Nat.gcd (OMA.S_oeis_a249943.next l) (l.getD 1 0) := by
  suffices aux : ∀ i : ℕ,
      1 < (terms i).getD 0 0 ∧ 1 < (terms i).getD 1 0 ∧
      Nat.Coprime ((terms i).getD 0 0) ((terms i).getD 1 0) ∧
      (0 < OMA.S_oeis_a249943.next (terms i) ∧ OMA.S_oeis_a249943.next (terms i) ∉ terms i ∧
      Nat.gcd (OMA.S_oeis_a249943.next (terms i)) ((terms i).getD 0 0) = 1 ∧
      1 < Nat.gcd (OMA.S_oeis_a249943.next (terms i)) ((terms i).getD 1 0)) from (aux j).2.2.2
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ht : 1 < (terms i).getD 0 0 ∧ 1 < (terms i).getD 1 0 ∧
        Nat.Coprime ((terms i).getD 0 0) ((terms i).getD 1 0) := by
      cases i with
      | zero => decide
      | succ k =>
        obtain ⟨ha,_,_,hp,_,hc,hg⟩ := ih k (by omega)
        have hle := Nat.le_of_dvd hp (Nat.gcd_dvd_left _ ((terms k).getD 1 0))
        rw [terms]
        exact ⟨hg.trans_le hle,ha,hc⟩
    refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
    let l := terms i
    let a := l.getD 0 0
    let d := l.getD 1 0
    have ha : 1 < a := ht.1
    have hd : 1 < d := ht.2.1
    let r := a * (l.sum+1) + 1
    have hr : l.sum < r := by
      have hmul := Nat.le_mul_of_pos_left (l.sum+1) (by omega : 0 < a)
      unfold r
      omega
    have hbig : l.sum < d*r := hr.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have hc : Nat.Coprime a r := (Nat.coprime_mul_left_add_right _ _ _).mpr (by simp)
    unfold OMA.S_oeis_a249943.next
    refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ m.gcd a = 1 ∧ 1 < m.gcd d}) ?_
    refine ⟨d*r,by omega,fun h => hbig.not_ge (List.le_sum_of_mem h),?_,?_⟩
    · exact (Nat.coprime_mul_iff_left.mpr ⟨ht.2.2.symm,hc.symm⟩).gcd_eq_one
    · change 1 < Nat.gcd (d*r) d
      rwa [Nat.gcd_eq_right (dvd_mul_right _ _)]

private lemma in_list (j : ℕ) : (terms j).getD 1 0 ∈ terms j := by
  cases j with
  | zero => decide
  | succ j =>
    rw [terms]
    apply List.mem_cons_of_mem
    cases j with
    | zero => decide
    | succ j => rw [terms]; exact List.mem_cons_self

-- A prime cannot be introduced before a smaller prime. Replace its
-- factor in the newly selected number by the still untouched prime.
private lemma earlier {p r j : ℕ} (hp : p.Prime) (hr : r.Prime) (hlt : p < r)
    (hd : r ∣ OMA.S_oeis_a249943.next (terms j))
    (fresh : ∀ z ∈ terms j, ¬ p ∣ z) (fr : ∀ z ∈ terms j, ¬ r ∣ z) : False := by
  obtain ⟨d,he⟩ := hd
  obtain ⟨hz,_,hc,hg⟩ := legal j
  rw [he] at hz hc hg
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [e] at hz)
  have head : (terms j).getD 0 0 ∈ terms j := by
    cases j with
    | zero => decide
    | succ j => rw [terms]; exact List.mem_cons_self
  have pc : p.Coprime ((terms j).getD 0 0) :=
    of_not_not (fun h => fresh _ head (hp.dvd_iff_not_coprime.mpr h))
  have dc := Nat.Coprime.of_dvd_left (dvd_mul_left d r) (show (r*d).Coprime _ from hc)
  obtain ⟨q,hq,hqd,hql⟩ := Nat.Prime.not_coprime_iff_dvd.mp
    (show ¬ (r*d).Coprime ((terms j).getD 1 0) from ne_of_gt hg)
  have qd : q ∣ d := (hq.dvd_mul.mp hqd).resolve_left (fun h =>
    fr _ (in_list j) ((Nat.prime_dvd_prime_iff_eq hq hr).mp h ▸ hql))
  have small : OMA.S_oeis_a249943.next (terms j) ≤ p*d := by
    unfold OMA.S_oeis_a249943.next
    apply Nat.sInf_le
    refine ⟨Nat.mul_pos hp.pos hd0,fun h => fresh _ h (dvd_mul_right _ _),
      (Nat.coprime_mul_iff_left.mpr ⟨pc,dc⟩).gcd_eq_one,?_⟩
    exact hq.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hd0))
      (Nat.dvd_gcd (dvd_mul_of_dvd_right qd p) hql))
  rw [he] at small
  exact (Nat.mul_lt_mul_of_pos_right hlt hd0).not_ge small

private lemma first {p j : ℕ} (hp : p.Prime) (hb : 7 < p)
    (touch : ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ ∃ z ∈ terms (j+1), r ∣ z) :
    ∃ k ≤ j, p ∣ OMA.S_oeis_a249943.next (terms k) ∧ ∀ z ∈ terms k, ¬ p ∣ z := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases old : ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ ∃ z ∈ terms j, r ∣ z
    · cases j with
      | zero =>
        obtain ⟨r,hr,hle,z,hz,hd⟩ := old
        simp [terms] at hz
        have := Nat.le_of_dvd (by omega : 0 < z) hd
        omega
      | succ j =>
        obtain ⟨k,hk,h⟩ := ih j (by omega) old
        exact ⟨k,by omega,h⟩
    obtain ⟨r,hr,hle,z,hz,hd⟩ := touch
    rw [terms,List.mem_cons] at hz
    have fp : ∀ z ∈ terms j, ¬ p ∣ z := fun x hx h => old ⟨p,hp,le_rfl,x,hx,h⟩
    have fr : ∀ z ∈ terms j, ¬ r ∣ z := fun x hx h => old ⟨r,hr,hle,x,hx,h⟩
    rcases hz with rfl | h
    · rcases hle.eq_or_lt with e | h
      · exact ⟨j,le_rfl,e.symm ▸ hd,fp⟩
      · exact (earlier hp hr h hd fp fr).elim
    · exact (fr z h hd).elim

private lemma value (j : ℕ) : y (j+4) = OMA.S_oeis_a249943.next (terms j) := by
  have len (n : ℕ) : (terms n).length = n+3 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [terms,ih]
  have eq (n : ℕ) (h : j ≤ n) :
      (terms (n+1)).reverse.getD (j+3) 0 = OMA.S_oeis_a249943.next (terms j) := by
    induction n, h using Nat.le_induction with
    | base =>
      rw [terms,List.reverse_cons,List.getD_append_right _ _ _ _ (by simp [len])]
      simp [len,List.getD]
    | succ n hn ih =>
      rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by simp [len];omega)]
      exact ih
  unfold y
  rw [if_neg (by omega)]
  exact eq (j+3) (by omega)

-- The largest prime factor reached by the indicated time is at least p.
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p → ∃ j : ℕ, 19*(j+6) ≤ 43*p ∧
  ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ ∃ z ∈ terms (j+1), r ∣ z

-- At a first appearance of p as a factor, every smaller positive number
-- sharing a factor with that term has already been used.
def H2 : Prop := ∀ j p : ℕ, p.Prime → 7 < p →
  p ∣ OMA.S_oeis_a249943.next (terms j) → (∀ z ∈ terms j, ¬ p ∣ z) →
  ∀ m : ℕ, 0 < m → m < p → 1 < Nat.gcd m (OMA.S_oeis_a249943.next (terms j)) →
    m ∈ terms j

-- Composite deadlines and the initial values.
def H3 : Prop := ∀ m : ℕ, 1 ≤ m → (m ≤ 7 ∨ ¬ m.Prime) →
  ∃ i : ℕ, 1 ≤ i ∧ 19*i ≤ 43*m ∧ y i = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a249943.main := by
  intro h1 h2 h3
  have hit (p : ℕ) (h : 1 ≤ p) : ∃ i : ℕ, 1 ≤ i ∧ 19*i ≤ 43*p ∧ y i = p := by
    by_cases small : p ≤ 7 ∨ ¬ p.Prime
    · exact h3 p h small
    push Not at small
    obtain ⟨hb,hp⟩ := small
    obtain ⟨j,hj,ht⟩ := h1 p hp hb
    obtain ⟨k,hk,hd,hf⟩ := first hp hb ht
    let z := OMA.S_oeis_a249943.next (terms k)
    let w := OMA.S_oeis_a249943.next (terms (k+1))
    have hc : w.Coprime z := by
      have hw := (legal (k+1)).2.2.1
      rw [show terms (k+1) = z :: terms k from rfl] at hw
      exact hw
    have hpc : p.Coprime w := Nat.Coprime.of_dvd_left hd hc.symm
    have he : terms (k+2) = w :: z :: terms k := rfl
    by_cases hz : z = p
    · exact ⟨k+4,by omega,by omega,(value k).trans hz⟩
    have hle : OMA.S_oeis_a249943.next (terms (k+2)) ≤ p := by
      unfold OMA.S_oeis_a249943.next
      apply Nat.sInf_le
      rw [he]
      refine ⟨h,?_,hpc.gcd_eq_one,?_⟩
      · simp only [List.mem_cons]
        rintro (e|e|e)
        · exact hp.not_dvd_one (hpc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_of_eq e))
        · exact hz e.symm
        · exact hf p e dvd_rfl
      · change 1 < Nat.gcd p z
        rw [Nat.gcd_eq_left hd]; exact hp.one_lt
    refine ⟨k+6,by omega,by omega,?_⟩
    rw [show k+6 = k+2+4 by omega,value]
    apply hle.antisymm
    by_contra! lt
    obtain ⟨ha,hn,_,hg⟩ := legal (k+2)
    have hin := h2 k p hp hb hd hf _ ha lt hg
    exact hn (by rw [he]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
  have both (n : ℕ) (hn : 1 ≤ n) : 0 < b n ∧ 19*b n ≤ 43*n := by
    let S : Set ℕ := {k | ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y j = i}
    have hx : 43*n/19 ∈ S := by
      intro i hi hin
      obtain ⟨j,hj,hl,he⟩ := hit i hi
      exact ⟨j,hj,by omega,he⟩
    have hu : b n ≤ 43*n/19 := Nat.sInf_le hx
    have hv : b n ∈ S := Nat.sInf_mem ⟨_,hx⟩
    obtain ⟨j,hj,hb,_⟩ := hv 1 le_rfl hn
    omega
  exact ⟨fun n hn => (both n hn).1,fun n hn => (both n hn).2⟩

end OMA.R_oeis_a249943_R2 
