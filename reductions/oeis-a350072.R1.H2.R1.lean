import OMAReductions.R_oeis_a350072_R1
import Mathlib

/-!
In a closed squarefree set the largest successor Q divides at most
one quadratic factor. Two roots below Q would sum to Q-1, impossible
modulo six. A single factor is too small to contain Q^2.

If no valuation exceeds two, the quotient of the shifted squares by
the quadratic product is therefore a multiple of Q. Separate the case
of equality from a further prime in the quotient. In the latter case
that extra prime exceeds the smallest base m.
-/
namespace OMA.R_oeis_a350072_R1_H2_R1

open Finset OMA.S_oeis_a350072

/-- Only the largest prime is missing a copy. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (m M : ℕ), m ∈ S → M ∈ S → 17 ≤ m → 5 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → nextPrime M ≤ 4^S.card →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * nextPrime M

/-- An additional deficit forces a second large factor in the quotient. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (m M c : ℕ), m ∈ S → M ∈ S → 17 ≤ m → 7 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → m < c → nextPrime M*c ≤ 4^S.card →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * (nextPrime M*c)

open OMA.R_oeis_a350072_R1 (next_spec next_le successor_injective shift_exponent next_value least_cubic)

theorem separate {a b q : Nat}
    (ab : a < b) (bq : b < q)
    (ra : a%6 = 5) (rb : b%6 = 5) (rq : q%6 = 1)
    (cancel : ∀ x y : Nat, q ∣ x*y → q ∣ x ∨ q ∣ y)
    (da : q ∣ a^2+a+1) (db : q ∣ b^2+b+1) : False := by
  have id : (b-a)*(b+a+1)+(a^2+a+1)=b^2+b+1 := by
    have h : b-a+a=b := by omega
    generalize b-a=d at h ⊢
    rw [← h]
    grind
  have diff : q ∣ (b-a)*(b+a+1) := by
    apply (Nat.dvd_add_iff_left da).mpr
    rw [id]
    exact db
  rcases cancel _ _ diff with w|w
  · have := Nat.le_of_dvd (by omega : 0 < b-a) w
    omega
  obtain ⟨k,e⟩ := w
  rcases Nat.lt_or_ge k 2 with h|h
  · rcases (by omega : k=0 ∨ k=1) with z|z
    · rw [z,Nat.mul_zero] at e; omega
    · rw [z,Nat.mul_one] at e; omega
  have := Nat.mul_le_mul_left q h
  omega

theorem short_factor {p q : Nat} (lo : p%6=5) (lt : p<q) :
    p^2+p+1 < q^2 := by
  have h := Nat.mul_le_mul (show p+1 ≤ q from lt) (show p+1 ≤ q from lt)
  rw [Nat.succ_mul,Nat.mul_succ] at h
  rw [Nat.pow_two,Nat.pow_two]
  omega


/-- At most one copy of the largest successor can occur anywhere in
the product, even without the closure or connectivity assumptions. -/
theorem top_once (S : Finset ℕ) {q : ℕ} (hq : q.Prime) (rq : q%6=1)
    (bases : ∀ p ∈ S, p < q ∧ p%6=5) :
    ¬ q^2 ∣ ∏ p ∈ S, (p^2+p+1) := by
  intro d
  have dq := (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans d
  obtain ⟨p,hp,dp⟩ := (hq.prime.dvd_finsetProd_iff _).mp dq
  have cancel : ∀ x y : ℕ, q ∣ x*y → q ∣ x ∨ q ∣ y :=
    fun _ _ e => hq.dvd_mul.mp e
  obtain ⟨pq,rp⟩ := bases p hp
  have rest : Nat.Coprime q (∏ v ∈ S.erase p, (v^2+v+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro v hv
    obtain ⟨vp,mem⟩ := mem_erase.mp hv
    obtain ⟨vq,rv⟩ := bases v mem
    apply hq.coprime_iff_not_dvd.mpr
    intro dv
    rcases lt_or_gt_of_ne vp with lt|gt
    · exact separate lt pq rv rp rq cancel dv dp
    · exact separate gt vq rp rv rq cancel dp dv
  have h : q^2 ∣ p^2+p+1 := by
    apply (rest.pow_left 2).dvd_of_dvd_mul_right
    rw [Finset.mul_prod_erase _ (fun v : ℕ => v^2+v+1) hp]
    exact d
  exact (not_le_of_gt (short_factor rp pq)) (Nat.le_of_dvd (Nat.succ_pos _) h)

-- Adapted from the related valuation comparison for two bases.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a350072.R2.H2.R1.lean#L245-L254 (via LTS Wiki)
theorem capacity (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q)
    (small : ∀ u ∈ S, (∑ p ∈ S, (p^2+p+1).factorization (nextPrime u)) ≤ 2) :
    (∏ p ∈ S, (p^2+p+1)) ∣ ∏ u ∈ S, nextPrime u ^ 2 := by
  have hg (p : ℕ) (_ : p ∈ S) : p^2+p+1 ≠ 0 := Nat.succ_ne_zero _
  have hs (p : ℕ) (_ : p ∈ S) : nextPrime p ^ 2 ≠ 0 :=
    pow_ne_zero _ (next_spec p).2.ne_zero
  refine (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hg)
    (prod_ne_zero_iff.mpr hs)).mp (Finsupp.le_def.mpr fun q => ?_)
  by_cases hq : q.Prime
  · by_cases d : q ∣ ∏ p ∈ S, (p^2+p+1)
    · obtain ⟨p,hp,dp⟩ := (hq.prime.dvd_finsetProd_iff _).mp d
      obtain ⟨u,hu,rfl⟩ := closed p hp q hq dp
      rw [Nat.factorization_prod_apply hg, shift_exponent S (fun _ => 2) pr hu]
      exact small u hu
    · rw [Nat.factorization_eq_zero_of_not_dvd d]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

theorem growth (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, nextPrime p ^ 2) ≤ 4^S.card * ∏ p ∈ S, (p^2+p+1) := by
  calc
    _ ≤ ∏ p ∈ S, 4*(p^2+p+1) := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨v,hv,pv,vp⟩ := Nat.exists_prime_lt_and_le_two_mul p (pr p hp).ne_zero
      have h := (next_le pv hv).trans vp
      nlinarith only [Nat.pow_le_pow_left h 2, Nat.zero_le p]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- The chain 5, 29, 61 contradicts the residue restriction.
Eleven would force five as well. -/
theorem lower_base (S : Finset ℕ)
    (facts : ∀ p ∈ S, p.Prime ∧ p%6=5 ∧ nextPrime p%6=1)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) :
    ∀ p ∈ S, 17 ≤ p := by
  have force {p u q : ℕ} (hp : p ∈ S) (hu : u.Prime)
      (hq : q.Prime) (huq : nextPrime u = q) (d : q ∣ p^2+p+1) : u ∈ S := by
    obtain ⟨v,hv,eq⟩ := closed p hp q hq d
    have h := successor_injective hu (facts v hv).1 (huq.trans eq.symm)
    exact h.symm ▸ hv
  have no5 (h5 : 5 ∈ S) : False := by
    have h29 : 29 ∈ S := force (q := 31) h5 (by decide) (by decide)
      (next_value (by decide) (by decide) (by decide)) (by decide)
    have h61 : 61 ∈ S := force (q := 67) h29 (by decide) (by decide)
      (next_value (by decide) (by decide) (by decide)) (by decide)
    have := (facts 61 h61).2.1
    omega
  intro p hp
  have := (facts p hp).2.1
  have opts : 17 ≤ p ∨ p=5 ∨ p=11 := by omega
  rcases opts with ok|rfl|rfl
  · exact ok
  · exact False.elim (no5 hp)
  · have h5 : 5 ∈ S := force (q := 7) hp (by decide) (by decide)
      (next_value (by decide) (by decide) (by decide)) (by decide)
    exact False.elim (no5 h5)

/-- Split off the compulsory factor Q in the quotient. -/
theorem quotient (S : Finset ℕ) {M : ℕ} (hM : M ∈ S)
    (greatest : ∀ p ∈ S, p ≤ M)
    (facts : ∀ p ∈ S, p.Prime ∧ p%6=5 ∧ nextPrime p%6=1)
    (div : (∏ p ∈ S, (p^2+p+1)) ∣ ∏ p ∈ S, nextPrime p ^ 2) :
    ∃ c : ℕ, 0 < c ∧ nextPrime M * c ≤ 4^S.card ∧
      (∏ p ∈ S, nextPrime p ^ 2) = (∏ p ∈ S, (p^2+p+1)) * (nextPrime M*c) := by
  let q := nextPrime M
  let g := fun p : ℕ => p^2+p+1
  let f := fun p : ℕ => nextPrime p ^ 2
  have gpos : 0 < ∏ p ∈ S, g p := by
    apply Finset.prod_pos
    intro p _
    exact Nat.succ_pos _
  have fpos : 0 < ∏ p ∈ S, f p :=
    Finset.prod_pos (fun p _ => pow_pos (next_spec p).2.pos 2)
  have qp : q.Prime := (next_spec M).2
  have once : ¬q^2 ∣ ∏ p ∈ S, g p :=
    top_once S qp (facts M hM).2.2 fun p hp =>
      ⟨lt_of_le_of_lt (greatest p hp) (next_spec M).1, (facts p hp).2.1⟩
  obtain ⟨r,hr⟩ := div
  change (∏ p ∈ S, f p) = (∏ p ∈ S, g p) * r at hr
  have dq : q ∣ r := by
    by_contra h
    have co := (qp.coprime_iff_not_dvd.mpr h).pow_left 2
    have d : q^2 ∣ ∏ p ∈ S, f p := dvd_prod_of_mem f hM
    rw [hr] at d
    exact once (co.dvd_of_dvd_mul_right d)
  obtain ⟨c,rfl⟩ := dq
  refine ⟨c,?_,?_,hr⟩
  · by_contra! h
    have : c=0 := by omega
    rw [this,mul_zero,mul_zero] at hr
    omega
  · apply Nat.le_of_mul_le_mul_left _ gpos
    rw [← hr, mul_comm _ (4^S.card)]
    exact growth S (fun p hp => (facts p hp).1)

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1.H2 := by
  intro one more S card facts closed conn
  by_contra! small
  have pr : ∀ p ∈ S, p.Prime := fun p hp => (facts p hp).1
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.min' ne
  let M := S.max' ne
  have hm : m ∈ S := min'_mem _ _
  have hM : M ∈ S := max'_mem _ _
  have least : ∀ p ∈ S, m ≤ p := fun p hp => min'_le _ _ hp
  have greatest : ∀ p ∈ S, p ≤ M := fun p hp => le_max' _ _ hp
  have base := lower_base S facts closed m hm
  have labels (p : ℕ) (hp : p ∈ S) :
      m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p%6=5 ∧ nextPrime p%6=1 :=
    ⟨least p hp,greatest p hp,facts p hp⟩
  have reach := least_cubic (pr m hm) least (closed m hm)
  obtain ⟨u,hu,lt,eu⟩ := reach
  have mM := lt_of_lt_of_le lt (greatest u hu)
  have bound : m^2+m+1 ≤ nextPrime M := by
    rw [← eu]
    exact next_le (lt_of_le_of_lt (greatest u hu) (next_spec M).1) (next_spec M).2
  have incoming : ∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1 := by
    have there : (S.erase M).Nonempty := ⟨m,mem_erase.mpr ⟨mM.ne,hm⟩⟩
    obtain ⟨a,ha,v,hv,out,d⟩ := conn _ (erase_ssubset hM) there
    have vM : v = M := by
      by_contra h
      exact out (mem_erase.mpr ⟨h,hv⟩)
    obtain ⟨ane,mem⟩ := mem_erase.mp ha
    rw [vM] at d
    exact ⟨a,mem,lt_of_le_of_ne (greatest a mem) ane,d⟩
  obtain ⟨c,pos,limit,eq⟩ := quotient S hM greatest facts (capacity S pr closed small)
  have big : 307 ≤ nextPrime M := by
    have w := Nat.mul_le_mul base base
    rw [Nat.pow_two] at bound
    omega
  by_cases unit : c=1
  · rw [unit,mul_one] at limit eq
    have many : 5 ≤ S.card := by
      by_contra! h
      have : 4^S.card ≤ (256 : ℕ) :=
        Nat.pow_le_pow_right (by decide : 0<4) (by omega : S.card ≤ 4)
      omega
    exact one S m M hm hM base many labels ⟨u,hu,lt,eu⟩ incoming bound limit eq
  have mc : m < c := by
    have cp := Nat.minFac_prime unit
    have dc := Nat.minFac_dvd c
    have d : c.minFac ∣ ∏ p ∈ S, nextPrime p ^ 2 := by
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dc _) _
    obtain ⟨v,hv,dv⟩ := (cp.prime.dvd_finsetProd_iff _).mp d
    have ev := (Nat.prime_dvd_prime_iff_eq cp (next_spec v).2).mp (cp.dvd_of_dvd_pow dv)
    have w := Nat.le_of_dvd pos dc
    have := least v hv
    have := (next_spec v).1
    omega
  have many : 7 ≤ S.card := by
    by_contra! h
    have : 4^S.card ≤ (4096 : ℕ) :=
      Nat.pow_le_pow_right (by decide : 0<4) (by omega : S.card ≤ 6)
    have := Nat.mul_le_mul big (show 18 ≤ c by omega)
    omega
  exact more S m M c hm hM base many labels ⟨u,hu,lt,eu⟩ incoming bound mc limit eq

end OMA.R_oeis_a350072_R1_H2_R1
