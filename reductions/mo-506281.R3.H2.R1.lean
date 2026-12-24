import OMAReductions.R_mo_506281_R3

/-!
## A one-core search for the odd-cube radix certificate

For Hiphex's R3.H2 certificate, peel the entire power of the least tail
prime q after removing p-factors. What remains is B, not the cofactor
obtained by deleting the cube prime itself as in the R1 approach.

H1 reconstructs q from the deficiency window, then its exponent and
the exact excess from integer division and a logarithm. H2 converts
an arbitrary prime-power gap into a finite digit test. H3 asks for a
core B alone: the remaining choice p is a prime factor of B and the
small part c is the largest divisor below q after removing p.

The proof also shows that the required one-prime quotient is
automatically nonabundant. No test of semiperfectness is needed here.
-/
namespace OMA.R_mo_506281_R3_H2_R1

private theorem divisor_sup {C q : ℕ} (hC : C ≠ 0) (hq : 1 < q) :
    let c := (C.divisors.filter (fun i => i < q)).sup id
    0 < c ∧ c ∣ C := by
  let s := C.divisors.filter (fun i => i < q)
  have hs : s.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hC⟩, hq⟩⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup s hs id
  have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hi).1).1
  change 0 < s.sup id ∧ s.sup id ∣ C
  rw [he]
  exact ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hC), hd⟩

private theorem automatic_parent {p A e h : ℕ} (hp : p.Prime) (hn : ¬p ∣ A)
    (he : 3 ≤ e) (ha : h < A)
    (hx : (∑ d ∈ (A*p^e).divisors, d) = 2*(A*p^e)+h) :
    ¬(A*p^(e-1)).Abundant := by
  have cp := (hp.coprime_iff_not_dvd.mpr hn).symm
  have hA : A ≤ ∑ d ∈ A.divisors, d :=
    Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl A, by omega⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  rw [(cp.pow_right _).sum_divisors_mul, Nat.sum_divisors_prime_pow (f := fun i => i) hp,
      Nat.succ_eq_add_one, geom_sum_succ, pow_succ] at hx
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.abundant_iff_sum_divisors,
    (cp.pow_right _).sum_divisors_mul, Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  intro hn'
  nlinarith only [hx, ha, hA, Nat.mul_lt_mul_of_pos_right hn' hp.pos]

/-- Strict deficiency window and integer reconstruction. -/
def H1 : Prop :=
  ∀ B q f h : ℕ, q.Prime → Odd q → ¬q ∣ B → q^2 < B →
    let s := ∑ d ∈ B.divisors, d
    let D := 2*B-s
    let u := 2*B-D*q
    (0 < f ∧ 0 < h ∧ h < q ∧ (∑ d ∈ (B*q^f).divisors, d) = 2*(B*q^f)+h) ↔
    (q < D ∧ 0 < u ∧ q = 2*(s/(2*D))+1 ∧ f = Nat.log q (s/u)+1 ∧
     h = (u*q^f-s)/(q-1) ∧ h < q)

/-- A residue gap at some level iff a base-p digit exceeds σ(c). -/
def H2 : Prop :=
  ∀ p c h : ℕ, p.Prime → 0 < c →
    ((∃ j : ℕ, 0 < j ∧ (∑ d ∈ (c*p^(j-1)).divisors, d) < h%p^j) ↔
      ∃ d ∈ Nat.digits p h, (∑ r ∈ c.divisors, r) < d)

/-- Search over B; each test at fixed B is finite. -/
def H3 : Prop :=
  ∃ B : ℕ,
    let s := ∑ d ∈ B.divisors, d
    let D := 2*B-s
    let q := 2*(s/(2*D))+1
    let u := 2*B-D*q
    let f := Nat.log q (s/u)+1
    let h := (u*q^f-s)/(q-1)
    q.Prime ∧ ¬q ∣ B ∧ q^2 < B ∧ q < D ∧ 0 < u ∧ h < q ∧
    ∃ p ∈ B.primeFactors, Odd p ∧
      let e := B.factorization p
      let C := B/p^e
      let c := (C.divisors.filter (fun i => i < q)).sup id
      let R := C/c
      3 ≤ e ∧ 1 < R ∧ q < R.minFac ∧
      ∃ d ∈ Nat.digits p h, (∑ r ∈ c.divisors, r) < d

theorem main : H1 → H2 → H3 → OMA.R_mo_506281_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  let s := ∑ d ∈ B.divisors, d
  let D := 2*B-s
  let q := 2*(s/(2*D))+1
  let u := 2*B-D*q
  let f := Nat.log q (s/u)+1
  let h := (u*q^f-s)/(q-1)
  obtain ⟨hq, hnd, hsq, hd, hu, hh, p, hpb, ho, he, hr, hm, hg⟩ := hB
  let e := B.factorization p
  let C := B/p^e
  let c := (C.divisors.filter (fun i => i < q)).sup id
  let R := C/c
  change q.Prime at hq
  change 3 ≤ e at he
  change 1 < R at hr
  change q < R.minFac at hm
  change h < q at hh
  obtain ⟨hp, hdiv, hbn⟩ := Nat.mem_primeFactors.mp hpb
  have ep : p^e*C = B := Nat.ordProj_mul_ordCompl_eq_self B p
  have np : ¬p ∣ C := Nat.not_dvd_ordCompl hp hbn
  have nz : C ≠ 0 := by intro e; rw [e, mul_zero] at ep; exact hbn ep.symm
  obtain ⟨hc, hcd⟩ := divisor_sup nz hq.one_lt
  change 0 < c at hc
  have ec : c*R = C := Nat.mul_div_cancel' hcd
  obtain ⟨hf, _, _, hx⟩ := (h1 B q f h hq ⟨s/(2*D), rfl⟩ hnd hsq).mpr
    ⟨hd, hu, rfl, rfl, rfl, hh⟩
  obtain ⟨j, hj, gap⟩ := (h2 p c h hp hc).mpr hg
  let M := q^f*R
  have mm : 0 < M := Nat.mul_pos (pow_pos hq.pos _) (by omega)
  have hl : ∀ w : ℕ, w.Prime → w ∣ M → h < w := by
    intro w hw hd
    rcases hw.dvd_mul.mp hd with hq'|hr'
    · rw [(Nat.prime_dvd_prime_iff_eq hw hq).mp (hw.dvd_of_dvd_pow hq')]; exact hh
    · exact hh.trans (hm.trans_le (Nat.minFac_le_of_dvd hw.two_le hr'))
  have eB : c*p^e*M = B*q^f := by
    calc
      _ = (p^e*(c*R))*q^f := by unfold M; ring
      _ = _ := by rw [ec, ep]
  rw [← eB] at hx
  refine ⟨p, c, M, e, j, h, hp, ho, hc, mm, he, hj, hl, hx, gap, ?_⟩
  rw [show c*p^(e-1)*M = (c*M)*p^(e-1) by ring]
  apply automatic_parent hp _ he
  · have hqM : q ∣ M := dvd_mul_of_dvd_left (dvd_pow_self _ hf.ne') _
    exact hh.trans_le (Nat.le_of_dvd (Nat.mul_pos hc mm) (dvd_mul_of_dvd_right hqM _))
  · rwa [show c*M*p^e = c*p^e*M by ring]
  · rw [show c*M = q^f*C by rw [← ec]; unfold M; ring]
    intro h'
    rcases hp.dvd_mul.mp h' with hq'|hc'
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hq')
      rw [heq] at hdiv
      exact hnd hdiv
    · exact np hc'

end OMA.R_mo_506281_R3_H2_R1
