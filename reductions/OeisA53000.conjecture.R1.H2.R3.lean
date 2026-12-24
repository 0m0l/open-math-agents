import OMAReductions.R_OeisA53000_conjecture_R1

-- Reduction OeisA53000.conjecture.R1.H2.R3 of step OeisA53000.conjecture.R1.H2
-- Credit: @Zihanbubu
/-!
A cube-root sieve for A053000. Parent reduction by @eltociear.
The lower estimate concerns all survivors, with no primality requirement.
The upper estimate concerns a bilinear sum over primes in two smaller ranges.
The exact decomposition below uses the least prime factor as a canonical
coordinate, in the spirit of Buchstab's identity. Neither estimate is claimed.
-/
namespace OMA.R_OeisA53000_conjecture_R1_H2_R3
open Finset

/-- Lower bound for numbers with no prime factor at most the cube root of B. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let h := 1 + n.totient
    let B := n^2 + h
    4 * h < 5 * Nat.log 2 n * ((Ioc (n^2) B).filter fun a => B < a.minFac^3).card

/-- Upper bound for the short hyperbolic sum of prime counts. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let h := 1 + n.totient
    let B := n^2 + h
    5 * Nat.log 2 n *
      (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ B < p^3),
        ((Ioc (n^2 / p) (B / p)).filter Nat.Prime).card) ≤ 4 * h

lemma small_factor {n B a : ℕ} (hn : 2 ≤ n) (hB : B < (n+1)^2)
    (ha : n^2 < a) (hb : a ≤ B) (hs : B < a.minFac^3) (hc : ¬a.Prime) :
    a.minFac ≤ n ∧ (a / a.minFac).Prime := by
  have ha2 : 2 ≤ a := by nlinarith
  have hp := Nat.minFac_prime (n := a) (by omega)
  have hd := Nat.minFac_dvd a
  have he := Nat.mul_div_cancel' hd
  have hsquare := Nat.minFac_sq_le_self (show 0 < a by omega) hc
  have hpn : a.minFac ≤ n := by
    by_contra! h
    have := Nat.pow_le_pow_left (show n+1 ≤ a.minFac from h) 2
    omega
  refine ⟨hpn, ?_⟩
  have hq : 2 ≤ a / a.minFac :=
    hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  by_contra hbad
  have hf : (a / a.minFac).minFac ∣ a :=
    (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hd)
  have hmin := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (n := a / a.minFac) (by omega)).two_le hf
  have hsq : a.minFac^2 ≤ a / a.minFac :=
    (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hbad)
  have : a.minFac^3 ≤ a := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ hsq).trans_eq he
  omega

lemma factor_recovery {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpn : p ≤ n)
    (hx : n^2 < p*q) : (p*q).minFac = p := by
  have hlt : p < q := by
    by_contra! h
    have := Nat.mul_le_mul hpn (h.trans hpn)
    rw [sq] at hx
    omega
  have ht : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  have hm := Nat.minFac_prime (n := p*q) (by omega)
  have h := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h1 | h2
  · exact (hp.eq_one_or_self_of_dvd _ h1).resolve_left hm.ne_one
  · have := (hq.eq_one_or_self_of_dvd _ h2).resolve_left hm.ne_one
    omega

lemma decompose {n B : ℕ} (hn : 2 ≤ n) (hB : B < (n+1)^2) :
    ((Ioc (n^2) B).filter fun a => B < a.minFac^3).card =
    ((Ioc (n^2) B).filter Nat.Prime).card +
    ∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ B < p^3),
        ((Ioc (n^2 / p) (B / p)).filter Nat.Prime).card := by
  classical
  let R := (Ioc (n^2) B).filter fun a => B < a.minFac^3
  let P := (Icc 2 n).filter (fun p => p.Prime ∧ B < p^3)
  let Q := fun p => (Ioc (n^2 / p) (B / p)).filter Nat.Prime
  have primes : R.filter Nat.Prime = (Ioc (n^2) B).filter Nat.Prime := by
    ext a
    simp only [R, mem_filter, mem_Ioc]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,hp⟩
      refine ⟨⟨h,?_⟩,hp⟩
      rw [hp.minFac_eq]
      have ha : n+1 ≤ a := by nlinarith [h.1]
      exact hB.trans_le ((Nat.pow_le_pow_left ha 2).trans
        (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)))
  have pair : (P.sigma (α := fun _ => ℕ) (fun p => Q p)).card = (R.filter fun a => ¬a.Prime).card := by
    apply card_bij (fun x _ => x.1 * x.2)
    · rintro ⟨p,q⟩ h
      simp only [P,Q,mem_sigma,mem_filter,mem_Ioc,mem_Icc] at h
      obtain ⟨⟨⟨_,hpn⟩,hp,hc⟩,⟨hl,hu⟩,hq⟩ := h
      have hx : n^2 < p*q := by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hp.pos).mp hl
      have hy : p*q ≤ B := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hu
      simp only [R,mem_filter,mem_Ioc]
      refine ⟨⟨⟨hx,hy⟩,?_⟩,?_⟩
      · rwa [factor_recovery hp hq hpn hx]
      · intro hh
        have := hh.minFac_eq
        rw [factor_recovery hp hq hpn hx] at this
        nlinarith
    · rintro ⟨p,q⟩ h ⟨u,v⟩ h' e
      simp only [P,Q,mem_sigma,mem_filter,mem_Ioc,mem_Icc] at h h'
      change p*q = u*v at e
      obtain ⟨⟨⟨_,hpn⟩,hp,_⟩,⟨hl,_⟩,hq⟩ := h
      obtain ⟨⟨⟨_,hun⟩,hu,_⟩,⟨hl',_⟩,hv⟩ := h'
      have hx : n^2 < p*q := by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hp.pos).mp hl
      have hy : n^2 < u*v := by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hu.pos).mp hl'
      have eu : p = u := by rw [← factor_recovery hp hq hpn hx,e,factor_recovery hu hv hun hy]
      subst u
      have := Nat.eq_of_mul_eq_mul_left hp.pos e
      subst v
      rfl
    · intro a ha
      simp only [R,mem_filter,mem_Ioc] at ha
      obtain ⟨⟨⟨hl,hu⟩,hs⟩,hc⟩ := ha
      have hp := Nat.minFac_prime (n := a) (by nlinarith)
      obtain ⟨hpn,hq⟩ := small_factor hn hB hl hu hs hc
      have eq := Nat.mul_div_cancel' (Nat.minFac_dvd a)
      refine ⟨⟨a.minFac,a/a.minFac⟩,?_,eq⟩
      simp only [P,Q,mem_sigma,mem_filter,mem_Ioc,mem_Icc]
      refine ⟨⟨⟨hp.two_le,hpn⟩,hp,hs⟩,⟨?_,?_⟩,hq⟩
      · rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, eq]
        exact hl
      · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm, eq]
        exact hu
  rw [card_sigma] at pair
  exact (card_filter_add_card_filter_not (s := R) Nat.Prime).symm.trans
    (congrArg₂ Nat.add (congrArg Finset.card primes) pair.symm)

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1.H2 := by
  intro low high n hn
  have hl := low n hn
  have hu := high n hn
  dsimp only at hl hu
  have hB : n^2 + (1 + n.totient) < (n+1)^2 := by nlinarith [Nat.totient_le n]
  rw [decompose (by omega : 2 ≤ n) hB] at hl
  have hpos : 0 < ((Ioc (n^2) (n^2 + (1 + n.totient))).filter Nat.Prime).card := by
    by_contra! h
    rw [show ((Ioc (n^2) (n^2 + (1 + n.totient))).filter Nat.Prime).card = 0 by omega,
      zero_add] at hl
    exact (not_lt_of_ge hu) hl
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨⟨h1,h2⟩,h3⟩ := (mem_filter.mp hp).imp_left mem_Ioc.mp
  have hm : p ∈ {q : ℕ | q.Prime ∧ n^2 < q} := ⟨h3,h1⟩
  unfold OeisA53000.a
  exact Nat.sub_le_iff_le_add.mpr ((Nat.sInf_le hm).trans (by simpa [Nat.add_comm] using h2))

end OMA.R_OeisA53000_conjecture_R1_H2_R3
