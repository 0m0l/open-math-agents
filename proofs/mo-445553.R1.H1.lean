import OMAReductions.R_mo_445553_R1

open OMA.S_mo_445553 Finset

private theorem asProduct (n : ℕ) (s : Finset ℕ) (sub : n.factorization.support ⊆ s) :
    F n = ∏ p ∈ s, (if n.factorization p = 0 then 1 else n.factorization p*p) := by
  let w := fun p e : ℕ => if e=0 then 1 else e*p
  have eq : F n = n.factorization.prod w := by
    unfold F Finsupp.prod
    apply prod_congr rfl
    intro p hp
    exact (if_neg (Finsupp.mem_support_iff.mp hp)).symm
  exact eq.trans (Finsupp.prod_of_support_subset _ sub w (by intros;simp [w]))

private theorem primePower (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    F (p^e) = e*p := by
  have sub : (p^e).factorization.support ⊆ {p} := by
    rw [hp.factorization_pow,Finsupp.support_single _ he.ne']
  rw [asProduct _ _ sub,prod_singleton,hp.factorization_pow,Finsupp.single_eq_same,
    if_neg he.ne']

private theorem submul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : F (a*b) ≤ F a * F b := by
  let S := a.factorization.support ∪ b.factorization.support
  have sub : (a*b).factorization.support ⊆ S := by
    rw [Nat.factorization_mul ha.ne' hb.ne']
    exact Finsupp.support_add
  rw [asProduct _ S sub,asProduct a S subset_union_left,asProduct b S subset_union_right,
    ← prod_mul_distrib,Nat.factorization_mul ha.ne' hb.ne']
  apply prod_le_prod'
  intro p hp
  rw [Finsupp.add_apply]
  by_cases x : a.factorization p = 0
  · simp [x]
  by_cases y : b.factorization p = 0
  · simp [y]
  have prime : p.Prime := by
    by_contra no
    exact x (Nat.factorization_eq_zero_of_not_prime _ no)
  rw [if_neg x,if_neg y,if_neg (by omega : a.factorization p + b.factorization p ≠ 0)]
  have l : a.factorization p + b.factorization p ≤ a.factorization p * b.factorization p * p := by
    have i : 1 ≤ a.factorization p := by omega
    have j : 1 ≤ b.factorization p := by omega
    apply le_trans _ (Nat.mul_le_mul_left _ prime.two_le)
    nlinarith
  exact (Nat.mul_le_mul_right p l).trans_eq (by ring)

private theorem power (p e : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) : e*p ≤ p^e := by
  induction e, he using Nat.le_induction with
  | base => simp
  | succ e he ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right p ih)
    exact Nat.mul_le_mul_right p (by nlinarith)

private theorem upper (n : ℕ) (hn : 0 < n) : F n ≤ n := by
  apply le_trans _ (Nat.prod_factorization_pow_eq_self hn.ne').le
  unfold F Finsupp.prod
  apply prod_le_prod'
  intro p hp
  have ne := Finsupp.mem_support_iff.mp hp
  have prime : p.Prime := by
    by_contra no
    exact ne (Nat.factorization_eq_zero_of_not_prime n no)
  exact power p _ prime.two_le (by omega)

theorem OMA.solution : OMA.R_mo_445553_R1.H1 := by
  exact ⟨primePower,submul,upper⟩
