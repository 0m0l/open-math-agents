import OMAReductions.R_oeis_a237819_R1_H2_R1

/-!
Sun's A237819 forces arbitrarily large Sophie Germain primes. At a translate
of a factorial, every small offset gives a composite number, so its witness
must have a large square root. Conversely, consider successive Sophie Germain
primes q < r. Above q²+2 we can use q until r²+2, provided ordinary primes
in this block of offsets have backward gaps of at most 2q.
-/

namespace OMA.R_oeis_a237819_R1_H2_R1_H2_R1

/-- Sophie Germain primes are unbounded. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ q : ℕ, K < q ∧ q.Prime ∧ (2*q+1).Prime

/-- Only ordinary prime gaps up to the next difference of squares matter. -/
def H2 : Prop :=
  ∀ q r : ℕ, 53 ≤ q → q.Prime → (2*q+1).Prime → q < r →
    r.Prime → (2*r+1).Prime →
    (∀ t : ℕ, q < t → t < r → t.Prime → ¬(2*t+1).Prime) →
    ∀ m : ℕ, 2 ≤ m → m+q^2 < r^2+2 →
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ m ≤ p+2*q

theorem necessary (h : OMA.R_oeis_a237819_R1_H2_R1.H2) : H1 := by
  intro K
  obtain ⟨B,hdef⟩ : ∃ B : ℕ, B = (K+1)^2+5002 := ⟨_,rfl⟩
  let n := B.factorial+B
  have hB : 5000 < B := by omega
  have hn : 5000 < n := by dsimp [n]; omega
  obtain ⟨p,hp,hpn,hq,hsg⟩ := h n (by omega) hn
  refine ⟨Nat.sqrt (n-p), ?_, hq, hsg⟩
  by_contra! hsmall
  have hs := (Nat.eq_sqrt'.mp (rfl : Nat.sqrt (n-p) = Nat.sqrt (n-p))).2
  have hx : n-p < (K+1)^2 :=
    hs.trans_le (Nat.pow_le_pow_left (by omega) 2)
  let d := B-(n-p)
  have hd : 1 < d := by dsimp [d]; omega
  have hdB : d ≤ B := Nat.sub_le _ _
  have hf := Nat.dvd_factorial (by omega : 0 < d) hdB
  have heq : p = B.factorial+d := by dsimp only [d,n] at *; omega
  have hdiv : d ∣ p := heq ▸ dvd_add hf (dvd_refl d)
  have hpos := Nat.factorial_pos B
  rcases hp.eq_one_or_self_of_dvd d hdiv with hh | hh <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R1.H2 := by
  classical
  intro hu hg n _ hn
  let P := fun t : ℕ => t.Prime ∧ (2*t+1).Prime ∧ t^2+2 ≤ n
  have h53 : P 53 := ⟨by decide, by decide, by norm_num; omega⟩
  let q := Nat.findGreatest P n
  have hq : P q := Nat.findGreatest_spec (by omega : 53 ≤ n) h53
  have hq53 : 53 ≤ q := Nat.le_findGreatest (by omega : 53 ≤ n) h53
  have hex := hu q
  let r := Nat.find hex
  obtain ⟨hqr,hr,hr'⟩ := Nat.find_spec hex
  have hadj : ∀ t : ℕ, q < t → t < r → t.Prime → ¬(2*t+1).Prime := by
    intro t hqt htr ht ht'
    exact (Nat.find_min hex htr) ⟨hqt,ht,ht'⟩
  have hnr : n < r^2+2 := by
    by_contra! hh
    have hrn : r ≤ n := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) r]
    have hrq : r ≤ q := Nat.le_findGreatest hrn (show P r from ⟨hr,hr',hh⟩)
    omega
  obtain ⟨hqp,hqs,hqn⟩ := hq
  obtain ⟨p,hp,hpu,hpl⟩ := hg q r hq53 hqp hqs hqr hr hr' hadj
    (n-q^2) (by omega) (by omega)
  have hpos : 0 < q^2 := by positivity
  have he : q = Nat.sqrt (n-p) := Nat.eq_sqrt'.mpr
    ⟨by omega, by rw [show (q+1)^2 = q^2+2*q+1 by ring]; omega⟩
  exact ⟨p,hp,by omega,he ▸ hqp,he ▸ hqs⟩

end OMA.R_oeis_a237819_R1_H2_R1_H2_R1
