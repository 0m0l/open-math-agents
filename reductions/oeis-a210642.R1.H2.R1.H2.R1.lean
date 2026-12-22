import OMAReductions.R_oeis_a210642_R1_H2_R1
import Mathlib

-- uses note #1082487
namespace OMA.R_oeis_a210642_R1_H2_R1_H2_R1

-- Reused from desk note 1082487, FactorialPrimeReflection.complementary.
theorem complementary {p : ℕ} (hp : p.Prime) (t : ℕ) (ht : t < p) :
    ((p-1-t).factorial : ZMod p) * (t.factorial : ZMod p) = (-1)^(t+1) := by
  let : Fact p.Prime := ⟨hp⟩
  induction t with
  | zero => simp [ZMod.wilsons_lemma]
  | succ t ih =>
    let s := p-1-(t+1)
    have pred : p-1-t = s+1 := by dsimp [s]; omega
    have comp : ((s+1 : ℕ):ZMod p) = -((t+1 : ℕ):ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,show s+1+(t+1)=p by dsimp [s]; omega]
      exact ZMod.natCast_self p
    have h := ih (by omega)
    rw [pred, Nat.factorial_succ,Nat.cast_mul,comp] at h
    change (s.factorial:ZMod p)*((t+1).factorial:ZMod p) = (-1)^((t+1)+1)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,← h]
    ring

/-- It suffices to inspect factorials up to half the prime. Below the midpoint
test the reciprocal of the short complementary factorial. Above it, reflection
turns an earlier collision into a signed repeat of that short factorial. -/
theorem halfRangeCriterion {n p : ℕ} (hp : p.Prime) (hn : n < p)
    (upper : p < 2*n) (odd : Odd n) :
    (∀ k : ℕ, 0 < k → k < n → k.factorial % p ≠ n.factorial % p) ↔
    (∀ k : ℕ, 0 < k → k ≤ (p-1)/2 →
      (k.factorial : ZMod p) * ((p-1-n).factorial : ZMod p) ≠ 1) ∧
    (∀ j : ℕ, p-1-n < j → j < (p-1)/2 →
      (j.factorial : ZMod p) ≠ (-1)^(j+1) * ((p-1-n).factorial : ZMod p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have po : Odd p := hp.odd_of_ne_two (by rintro rfl; omega)
  obtain ⟨a,ha⟩ := odd
  obtain ⟨b,hb⟩ := po
  let t := p-1-n
  have inv : (n.factorial : ZMod p) * (t.factorial : ZMod p) = 1 := by
    have w := complementary hp n hn
    rw [show n+1=2*(a+1) by omega,pow_mul] at w
    simpa [t,mul_comm] using w
  have nz : (t.factorial : ZMod p) ≠ 0 := by
    intro h
    rw [h,mul_zero] at inv
    exact zero_ne_one inv
  have lower (k : ℕ) : k.factorial % p = n.factorial % p ↔
      (k.factorial : ZMod p) * (t.factorial : ZMod p) = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff', ← inv, mul_left_inj' nz]
  have reflect (j : ℕ) (hj : j < p) :
      (p-1-j).factorial % p = n.factorial % p ↔
      (j.factorial : ZMod p) = (-1)^(j+1) * (t.factorial : ZMod p) := by
    have w := complementary hp j hj
    have nzj : (j.factorial : ZMod p) ≠ 0 := by
      intro z
      rw [z,mul_zero] at w
      exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w.symm
    rw [← ZMod.natCast_eq_natCast_iff']
    constructor
    · intro h
      rw [h] at w
      rw [← w, mul_right_comm, inv, one_mul]
    · intro h
      apply mul_right_cancel₀ nzj
      rw [w,h, mul_left_comm, inv, mul_one]
  constructor
  · intro sep
    refine ⟨fun k hk hm h => sep k hk (by omega) ((lower k).mpr h), ?_⟩
    intro j lo hi h
    exact sep (p-1-j) (by omega) (by omega) ((reflect j (by omega)).mpr h)
  · rintro ⟨low,high⟩ k hk hkn eq
    by_cases hm : k ≤ (p-1)/2
    · exact low k hk hm ((lower k).mp eq)
    · let j := p-1-k
      have back : p-1-j=k := by dsimp [j]; omega
      apply high j (by dsimp [j]; omega) (by dsimp [j]; omega)
      apply (reflect j (by dsimp [j]; omega)).mp
      rwa [back]

/-- Fewer than two thirds of candidate primes have a factorial below or at the
midpoint that is the reciprocal of the complementary factorial. -/
def H1 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n → ¬ n.Prime →
    let P := (Finset.Ioo n (2*n)).filter Nat.Prime
    let low := P.filter fun p => ((Finset.Icc 1 ((p-1)/2)).filter fun k =>
      (k.factorial : ZMod p) * ((p-1-n).factorial : ZMod p) = 1).Nonempty
    3 * low.card < 2 * P.card

/-- At most one third of candidate primes have a signed repeat of the
complementary factorial strictly between the complement and the midpoint. -/
def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n → ¬ n.Prime →
    let P := (Finset.Ioo n (2*n)).filter Nat.Prime
    let high := P.filter fun p => ((Finset.Ioo (p-1-n) ((p-1)/2)).filter fun j =>
      (j.factorial : ZMod p) = (-1)^(j+1) * ((p-1-n).factorial : ZMod p)).Nonempty
    3 * high.card ≤ P.card

theorem main : H1 → H2 → OMA.R_oeis_a210642_R1_H2_R1.H2 := by
  intro hlo hhi n hn odd composite
  let P := (Finset.Ioo n (2*n)).filter Nat.Prime
  let low := P.filter fun p => ((Finset.Icc 1 ((p-1)/2)).filter fun k =>
    (k.factorial : ZMod p) * ((p-1-n).factorial : ZMod p) = 1).Nonempty
  let high := P.filter fun p => ((Finset.Ioo (p-1-n) ((p-1)/2)).filter fun j =>
    (j.factorial : ZMod p) = (-1)^(j+1) * ((p-1-n).factorial : ZMod p)).Nonempty
  have h₁ : 3 * low.card < 2 * P.card := hlo n hn odd composite
  have h₂ : 3 * high.card ≤ P.card := hhi n hn odd composite
  have escape : ¬ P ⊆ low ∪ high := by
    intro cover
    have h := (Finset.card_le_card cover).trans (Finset.card_union_le low high)
    omega
  obtain ⟨p, hp, both⟩ := Finset.not_subset.mp escape
  obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp hp
  obtain ⟨lt, upper⟩ := Finset.mem_Ioo.mp bounds
  refine ⟨p, prime, lt, upper, (halfRangeCriterion prime lt upper odd).mpr ⟨?_, ?_⟩⟩
  · intro k hk hm hit
    exact both (Finset.mem_union_left high (Finset.mem_filter.mpr
      ⟨hp, k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hm⟩,hit⟩⟩))
  · intro j hj hm hit
    exact both (Finset.mem_union_right low (Finset.mem_filter.mpr
      ⟨hp, j, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj,hm⟩,hit⟩⟩))

end OMA.R_oeis_a210642_R1_H2_R1_H2_R1
