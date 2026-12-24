import OMAStatements.S_oeis_a214018

-- Reduction oeis-a214018.R1 of A214018: Least k >= 1, such that prime(n) + k has the form 2^m * q, m >= 0, where q >= 2 is prime.
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a214018_R1

open Filter OMA.S_oeis_a214018
open scoped Classical

-- In a prime gap [p_i,p_{i+1}), the most recent eligible number is
-- prime precisely on the initial interval of length distance i.
private lemma block (i : ℕ) :
    let p := Nat.nth Nat.Prime
    let P := fun x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
      ∀ m q : ℕ, q.Prime → 2^m * q ≤ x → 2^m * q ≤ b
    ((Finset.range (p (i+1))).filter P) =
      ((Finset.range (p i)).filter P) ∪ Finset.Ico (p i) (p i + distance i) := by
  let p := Nat.nth Nat.Prime
  let S : Set ℕ := {k | 0 < k ∧ ∃ m q : ℕ, q.Prime ∧ p i + k = 2^m*q}
  have inc : p i < p (i+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  have gap : p (i+1) - p i ∈ S :=
    ⟨by omega, 0, p (i+1), Nat.prime_nth_prime _, by simp [Nat.add_sub_of_le inc.le]⟩
  have le : distance i ≤ p (i+1) - p i := Nat.sInf_le gap
  have mem : distance i ∈ S := Nat.sInf_mem ⟨_,gap⟩
  obtain ⟨hd,m,q,hq,eq⟩ := mem
  dsimp only
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  constructor
  · rintro ⟨hx,b,hb,hbx,hmax⟩
    by_cases h : x < p i
    · exact Or.inl ⟨h,b,hb,hbx,hmax⟩
    refine Or.inr ⟨le_of_not_gt h, ?_⟩
    have hb' : b ≤ p i := Nat.le_nth_of_lt_nth_succ (hbx.trans_lt hx) hb
    change x < p i + distance i
    by_contra! hx'
    have hle := hmax m q hq (eq ▸ hx')
    omega
  · rintro (⟨hx,h⟩ | ⟨hx,hu⟩)
    · exact ⟨lt_trans hx inc,h⟩
    change p i ≤ x at hx
    change x < p i + distance i at hu
    refine ⟨show x < p (i+1) by omega, p i, Nat.prime_nth_prime _, hx, ?_⟩
    intro r s hs hsmall
    by_contra! hgt
    have hv : 2^r*s - p i ∈ S :=
      ⟨by omega,r,s,hs,Nat.add_sub_of_le hgt.le⟩
    have : distance i ≤ 2^r*s - p i := Nat.sInf_le hv
    omega

private lemma count_prefix (n : ℕ) :
    let P := fun x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
      ∀ m q : ℕ, q.Prime → 2^m*q ≤ x → 2^m*q ≤ b
    (∑ i ∈ Finset.range n, (distance i : ℝ)) =
      (((Finset.range (Nat.nth Nat.Prime n)).filter P).card : ℝ) := by
  let P := fun x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
    ∀ m q : ℕ, q.Prime → 2^m*q ≤ x → 2^m*q ≤ b
  let p := Nat.nth Nat.Prime
  change (∑ i ∈ Finset.range n, (distance i : ℝ)) =
    (((Finset.range (p n)).filter P).card : ℝ)
  induction n with
  | zero =>
    have hem : (Finset.range (p 0)).filter P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hr,b,hb,hle,_⟩ := Finset.mem_filter.mp hx
      have h := Finset.mem_range.mp hr
      have h2 : p 0 = 2 := Nat.nth_prime_zero_eq_two
      have := hb.two_le
      omega
    simp [hem]
  | succ n ih =>
    have bd : (Finset.range (p (n+1))).filter P =
        ((Finset.range (p n)).filter P) ∪ Finset.Ico (p n) (p n + distance n) := block n
    have dis : Disjoint ((Finset.range (p n)).filter P)
        (Finset.Ico (p n) (p n + distance n)) := by
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      exact (Finset.mem_range.mp (Finset.mem_filter.mp hx).1).not_ge (Finset.mem_Ico.mp hy).1
    rw [Finset.sum_range_succ, ih, bd, Finset.card_union_of_disjoint dis,
      Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_add]

-- The prime number theorem at zero-based indices.
def H1 : Prop := Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / (n * Real.log n))
  atTop (nhds 1)

-- Natural density of integers whose last power-of-two times a prime is prime.
def H2 : Prop :=
  let P := fun x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
    ∀ m q : ℕ, q.Prime → 2^m*q ≤ x → 2^m*q ≤ b
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ Tendsto
    (fun X : ℕ => (((Finset.range X).filter P).card : ℝ) / X) atTop (nhds c)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214018.main := by
  intro h1 h2
  let P := fun x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
    ∀ m q : ℕ, q.Prime → 2^m*q ≤ x → 2^m*q ≤ b
  obtain ⟨c,hc,hc1,hd⟩ := h2
  refine ⟨c,hc,hc1,?_⟩
  have hp : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have ht := (hd.comp hp).mul h1
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  have hne : (Nat.nth Nat.Prime n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_nth_prime n).ne_zero
  have eq : (∑ i ∈ Finset.range n, (distance i : ℝ)) =
      (((Finset.range (Nat.nth Nat.Prime n)).filter P).card : ℝ) := count_prefix n
  rw [eq]
  change _ / (Nat.nth Nat.Prime n : ℝ) * ((Nat.nth Nat.Prime n : ℝ) / _) = _
  rw [div_mul_div_comm, mul_comm (Nat.nth Nat.Prime n : ℝ), mul_div_mul_right _ _ hne]

end OMA.R_oeis_a214018_R1 
