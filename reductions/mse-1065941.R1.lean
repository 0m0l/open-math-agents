import OMAStatements.S_mse_1065941

/-!
# The shifted-totient conjectures reduce to Lehmer's problem

Source: https://math.stackexchange.com/questions/1065941
For Lehmer's problem and its squarefree restriction, see
https://math.dartmouth.edu/~carlp/Lehmer0.5.pdf.

If an odd n satisfies φ(n) + 1 ∣ n, set d = φ(n) + 1. Then
φ(d) ∣ φ(n) = d - 1. Under the odd Lehmer conjecture this forces d
to be prime, so φ(d) = φ(n). Since d ∣ n and n is odd, equality of
these two totients forces d = n. The converse implication from the
two conjectures to the odd Lehmer statement is also checked below.
-/

namespace OMA.R_mse_1065941_R1

private def LehmerOdd : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n.totient ∣ n - 1 → n.Prime

private theorem odd_dvd_of_odd {d n : ℕ} (hn : Odd n) (hd : d ∣ n) :
    Odd d := by
  rcases Nat.even_or_odd d with he | ho
  · exact (hn.not_two_dvd_nat ((even_iff_two_dvd.mp he).trans hd)).elim
  · exact ho

private theorem shifted_of_lehmer (h : LehmerOdd) {n : ℕ} (hn : Odd n)
    (hdiv : n.totient + 1 ∣ n) : n.Prime := by
  let d := n.totient + 1
  have hnd : d ∣ n := hdiv
  have hdodd : Odd d := odd_dvd_of_odd hn hnd
  have hdgt : 1 < d := by
    have ht := Nat.totient_pos.mpr (by rcases hn with ⟨k, hk⟩; omega : 0 < n)
    exact Nat.succ_lt_succ ht
  have hsub : d - 1 = n.totient := by simp [d]
  have hdprime : d.Prime := h d hdodd hdgt (hsub ▸ Nat.totient_dvd_of_dvd hnd)
  have heq : d.totient = n.totient := (Nat.totient_prime hdprime).trans hsub
  rcases Nat.eq_or_eq_of_totient_eq_totient hnd heq with e | e
  · exact e ▸ hdprime
  · exact (hn.not_two_dvd_nat ⟨d, e.symm⟩).elim

private theorem source_iff_lehmer :
    (type_of% @OMA.S_mse_1065941.main) ↔ LehmerOdd := by
  constructor
  · intro h n hn hn1 hd
    exact h.1 n hn ((h.2 n hn hn1).mpr hd)
  · intro h
    refine ⟨fun n hn hn' => shifted_of_lehmer h hn hn', ?_⟩
    intro n hn hn1
    constructor
    · intro hd
      rw [Nat.totient_prime (shifted_of_lehmer h hn hd)]
    · intro hd
      rw [Nat.totient_prime (h n hn hn1 hd), Nat.sub_add_cancel (by omega : 1 ≤ n)]

private theorem squarefree_of_lehmer {n : ℕ} (hn : 1 < n)
    (h : n.totient ∣ n - 1) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hpt : p ∣ (p * p).totient := by
    rw [← pow_two, Nat.totient_prime_pow_succ hp 1, pow_one]
    exact dvd_mul_right _ _
  have hpn := (dvd_mul_right p p).trans hpp
  have hpn' := hpt.trans ((Nat.totient_dvd_of_dvd hpp).trans h)
  have hco : n.Coprime (n - 1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr (Nat.coprime_one_right _)
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn hpn') hco

/-- Odd squarefree Lehmer candidates divisible by 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → Squarefree n → 3 ∣ n →
    n.totient ∣ n - 1 → n.Prime

/-- Odd squarefree Lehmer candidates coprime to 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → Squarefree n → ¬ 3 ∣ n →
    n.totient ∣ n - 1 → n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_1065941.main := by
  intro h1 h2
  apply source_iff_lehmer.mpr
  intro n hn hn1 hd
  have hs := squarefree_of_lehmer hn1 hd
  by_cases h3 : 3 ∣ n
  · exact h1 n hn hn1 hs h3 hd
  · exact h2 n hn hn1 hs h3 hd

end OMA.R_mse_1065941_R1