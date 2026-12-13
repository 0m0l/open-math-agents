import OMAStatements.S_mo_506281

/-!
# Prime-power residue gaps for a weird number containing an odd cube

A semiperfect representation of an abundant number leaves a complementary
subset of proper divisors summing to its abundance excess. For
`n = c * p^e * M`, if every prime factor of `M` exceeds that excess, any
divisor in this complementary subset divides `c * p^e`. Modulo `p^j`,
only its divisors dividing `c * p^(j-1)` can contribute a nonzero residue.
This gives a modular exclusion test even when the excess exceeds `p`.

The small-divisor observation is adapted from YizhiJiao's R2. The
least-weird-divisor descent preserving `p^3` is adapted from DevinWatson's
R1 (PR #111683). Neither of those reductions is required as an import.
-/
open Finset
namespace OMA.R_mo_506281_R3

private lemma cutoff_dvd {b m h d : ℕ}
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ m → h < q)
    (hd : d ∣ b*m) (hpos : 0 < d) (hh : d ≤ h) : d ∣ b := by
  have co : d.Coprime m := by
    by_contra fail
    obtain ⟨q, hq, hqd, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    exact (not_lt_of_ge ((Nat.le_of_dvd hpos hqd).trans hh)) (hlarge q hq hqm)
  exact co.dvd_of_dvd_mul_right hd

private lemma dvd_lower_power {p c e j d : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hd : 0 < d) (hdvd : d ∣ c * p^e) (hnot : ¬ p^j ∣ d) :
    d ∣ c * p^(j-1) := by
  obtain ⟨v,u,hu,hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
  have hvl : v < j := by
    by_contra! h
    exact hnot (hdu ▸ dvd_mul_of_dvd_left (pow_dvd_pow p h) u)
  have huc : u ∣ c := by
    apply ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right e).dvd_of_dvd_mul_right
    exact (show u ∣ d by rw [hdu]; exact dvd_mul_left u _).trans hdvd
  rw [hdu, mul_comm]
  exact mul_dvd_mul huc (pow_dvd_pow p (by omega))

theorem residue_bound {p c M e j h : ℕ} (hp : p.Prime) (hj : 0 < j) (hc : 0 < c)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ M → h < q)
    {s : Finset ℕ} (hs : s ⊆ (c*p^e*M).properDivisors)
    (ht : ∑ d ∈ s, d = h) :
    h % p^j ≤ ∑ d ∈ (c*p^(j-1)).divisors, d := by
  classical
  let good := s.filter fun d => p^j ∣ d
  let bad := s.filter fun d => ¬ p^j ∣ d
  have hsplit : (∑ d ∈ good,d) + ∑ d ∈ bad,d = h := by
    rw [← ht]
    exact sum_filter_add_sum_filter_not s (fun d => p^j ∣ d) id
  have hzero : p^j ∣ ∑ d ∈ good,d :=
    dvd_sum fun d hd => (mem_filter.mp hd).2
  have hsub : bad ⊆ (c*p^(j-1)).divisors := by
    intro d hd
    obtain ⟨hds,hdnot⟩ := mem_filter.mp hd
    have hmem := hs hds
    have hpos := Nat.pos_of_mem_properDivisors hmem
    have hsmall : d ≤ h := ht ▸ single_le_sum (f := fun k : ℕ => k)
      (fun _ _ => Nat.zero_le _) hds
    have hdvd := cutoff_dvd hlarge (Nat.mem_properDivisors.mp hmem).1 hpos hsmall
    exact Nat.mem_divisors.mpr ⟨dvd_lower_power hp hj hpos hdvd hdnot,
      (Nat.mul_pos hc (pow_pos hp.pos _)).ne'⟩
  have hmod : h % p^j = (∑ d ∈ bad,d) % p^j := by
    rw [← hsplit, Nat.add_mod, Nat.mod_eq_zero_of_dvd hzero, zero_add, Nat.mod_mod]
  rw [hmod]
  exact (Nat.mod_le _ _).trans (sum_le_sum_of_subset hsub)



/-- The gap can apply when the excess exceeds the smallest odd prime.
Here the odd factors of 9272 are 19 and 61, and 56 % 19 = 18 > 15. -/
theorem example_excess_fifty_six {s : Finset ℕ} (hs : s ⊆ (9272 : ℕ).properDivisors) :
    ∑ d ∈ s, d ≠ 56 := by
  intro ht
  have hp : Nat.Prime 19 := by decide
  have hq : Nat.Prime 61 := by decide
  have hl : ∀ q : ℕ, q.Prime → q ∣ 61 → 56 < q := by
    intro q hqp hqd
    rcases hq.eq_one_or_self_of_dvd q hqd with h | h
    · exact False.elim (hqp.ne_one h)
    · rw [h]; decide
  exact (by decide : ¬ 56 % 19^1 ≤ ∑ d ∈ (8*19^(1-1) : ℕ).divisors,d)
    (residue_bound (e := 1) hp (j := 1) (by decide) (by decide) hl hs ht)

/-- The modulus 25 succeeds even though the modulus 5 gives no strict gap
for this test value: 11 % 5 = 1, whereas 11 % 25 = 11 > 1+5. -/
theorem example_higher_power {s : Finset ℕ} (hs : s ⊆ (12625 : ℕ).properDivisors) :
    ∑ d ∈ s, d ≠ 11 := by
  intro ht
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 101 := by decide
  have hl : ∀ q : ℕ, q.Prime → q ∣ 101 → 11 < q := by
    intro q hqp hqd
    rcases hq.eq_one_or_self_of_dvd q hqd with h | h
    · exact False.elim (hqp.ne_one h)
    · rw [h]; decide
  exact (by decide : ¬ 11 % 5^2 ≤ ∑ d ∈ (1*5^(2-1) : ℕ).divisors,d)
    (residue_bound (e := 3) hp (j := 2) (by decide) (by decide) hl hs ht)

/-- The residue bound for every would-be complementary subset. -/
def H1 : Prop :=
  ∀ p c M e j h : ℕ, p.Prime → 0 < j → 0 < c →
    (∀ q : ℕ, q.Prime → q ∣ M → h < q) →
    ∀ s ⊆ (c*p^e*M).properDivisors, (∑ d ∈ s, d) = h →
      h % p^j ≤ ∑ d ∈ (c*p^(j-1)).divisors, d

/-- Find arithmetic parameters violating the residue bound, with the
one-prime quotient nonabundant so that the cube survives descent. -/
def H2 : Prop :=
  ∃ p c M e j h : ℕ,
    p.Prime ∧ Odd p ∧ 0 < c ∧ 0 < M ∧ 3 ≤ e ∧ 0 < j ∧
    (∀ q : ℕ, q.Prime → q ∣ M → h < q) ∧
    (∑ d ∈ (c*p^e*M).divisors, d) = 2*(c*p^e*M)+h ∧
    (∑ d ∈ (c*p^(j-1)).divisors, d) < h % p^j ∧
    ¬ (c*p^(e-1)*M).Abundant

theorem radix_certificate : H1 := by
  intro p c M e j h hp hj hc hl s hs hsum
  exact residue_bound hp hj hc hl hs hsum

private theorem retain_cube {n p : ℕ} (hp : p.Prime) (hcube : p^3 ∣ n)
    (hw : n.Weird) (hparent : ¬ (n/p).Abundant) :
    ∃ d : ℕ, p^3 ∣ d ∧ d.Weird ∧ ∀ t ∈ d.properDivisors, ¬ t.Weird := by
  classical
  have hex : ∃ d : ℕ, d ∣ n ∧ d.Weird := ⟨n, dvd_rfl, hw⟩
  let d := Nat.find hex
  obtain ⟨hdn, hdw⟩ : d ∣ n ∧ d.Weird := Nat.find_spec hex
  refine ⟨d, ?_, hdw, ?_⟩
  · obtain ⟨u, hu⟩ := hdn
    have hpu : ¬ p ∣ u := by
      rintro ⟨v, rfl⟩
      have hv : v ≠ 0 := by rintro rfl; simp_all [Nat.not_weird_zero]
      have hn : n / p = v * d := by
        rw [hu, show d * (p*v) = v*d*p by ring, Nat.mul_div_cancel _ hp.pos]
      exact hparent (hn ▸ hdw.1.mul_left hv)
    exact ((hp.coprime_iff_not_dvd.mpr hpu).pow_left 3).dvd_of_dvd_mul_right
      (hu ▸ hcube)
  · intro t ht htw
    obtain ⟨htd, hlt⟩ := Nat.mem_properDivisors.mp ht
    exact (Nat.find_min hex hlt) ⟨htd.trans hdn, htw⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_506281.main := by
  classical
  rintro cert ⟨p,c,M,e,j,h,hp,hodd,hc,_,he,hj,hlarge,hs,hgap,hparent⟩
  let n := c*p^e*M
  have hcut : ¬ (n/p).Abundant := by
    dsimp only [n]
    rw [show e=(e-1)+1 by omega, pow_succ]
    have heq : c*(p^(e-1)*p)*M = (c*p^(e-1)*M)*p := by ring
    rw [heq,Nat.mul_div_cancel _ hp.pos]
    exact hparent
  have hn : (∑ d ∈ n.properDivisors,d) = n+h := by
    change (∑ d ∈ n.divisors,d) = 2*n+h at hs
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
    omega
  have hh : 0 < h := (Nat.zero_le _).trans_lt (hgap.trans_le (Nat.mod_le _ _))
  have hw : n.Weird := by
    refine ⟨show n < ∑ d ∈ n.properDivisors,d by omega, ?_⟩
    rintro ⟨_,s,hs,sval⟩
    let t := n.properDivisors \ s
    have ht : ∑ d ∈ t,d = h := by
      have split : (∑ d ∈ t,d) + ∑ d ∈ s,d = ∑ d ∈ n.properDivisors,d :=
        sum_sdiff hs
      omega
    exact (not_le_of_gt hgap) (cert p c M e j h hp hj hc hlarge t sdiff_subset ht)
  have hcub : p^3 ∣ n := by
    dsimp only [n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p he) c) M
  obtain ⟨d,hdc,hdw,hdprim⟩ := retain_cube hp hcub hw hcut
  exact ⟨p,d,hp,hodd,hdw.pos,hdc,hdw,hdprim⟩

end OMA.R_mo_506281_R3
