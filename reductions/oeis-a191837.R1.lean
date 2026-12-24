import OMAStatements.S_oeis_a191837

/-!
# A191837: a residue obstruction and descent

The mod-3 observation of @nijv (desk note 529283) can be sharpened to a
dichotomy. For an even represented m not divisible by 3, *all* selected
primes other than 3 are in one class modulo 6. The sum fixes whether 3
has to occur. In particular n ≡ 2 (mod 3) needs only existence.

H1 concerns existence, independently of minimality. The other two problems
ask for smaller representations only for the two possible shapes of an
exceptional set. In the case without 3 we only need descent if m−3 or m+3
is prime. A smaller representation need not satisfy any extra restrictions.

Source: https://oeis.org/A191837
-/
namespace OMA.R_oeis_a191837_R1
open OMA.S_oeis_a191837

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ m : ℕ, Even m ∧ Rep n m

def H2 : Prop :=
  ∀ (n m : ℕ) (s : Finset ℕ), 3 ≤ n → n % 3 = 0 → m % 6 = 2 ∨ m % 6 = 4 →
    s.card = 2 * n → 3 ∈ s → (∑ p ∈ s, p) = m →
    (∀ p ∈ s, p.Prime ∧ 2 * p < m ∧ (m - p).Prime) →
    (∀ p ∈ s, p ≠ 3 → p % 6 = if m % 6 = 2 then 1 else 5) →
    ∃ k < m, Even k ∧ Rep n k

def H3 : Prop :=
  ∀ (n m : ℕ) (s : Finset ℕ), 4 ≤ n → n % 3 = 1 → m % 6 = 2 ∨ m % 6 = 4 →
    s.card = 2 * n → (∑ p ∈ s, p) = m →
    (∀ p ∈ s, p.Prime ∧ 2 * p < m ∧ (m - p).Prime) →
    (∀ p ∈ s, p % 6 = if m % 6 = 2 then 1 else 5) →
    (m - 3).Prime ∨ (m + 3).Prime → ∃ k < m, Even k ∧ Rep n k

lemma sum_residue (s : Finset ℕ) (r : ℕ) (h : ∀ p ∈ s, p % 6 = r) :
    (∑ p ∈ s, p) % 6 = (s.card * r) % 6 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have e := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have hr := h p (Finset.mem_insert_self _ _)
    have hlt : r < 6 := hr ▸ Nat.mod_lt p (by decide : 0 < 6)
    rw [Finset.sum_insert hp, Finset.card_insert_of_notMem hp, Nat.succ_mul,
      Nat.add_comm (s.card * r), Nat.add_mod, hr, e, Nat.add_mod r (s.card * r),
      Nat.mod_eq_of_lt hlt]

lemma nonzero_mod_three {p : ℕ} (hp : p.Prime) (h : p ≠ 3) : p % 3 ≠ 0 :=
  fun he => h ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
    (Nat.dvd_of_mod_eq_zero he)).symm

lemma lower_bound {n m : ℕ} {s : Finset ℕ} (hn : 2 ≤ n)
    (hc : s.card = 2 * n) (hp : ∀ p ∈ s, p.Prime ∧ 2 * p < m ∧ (m - p).Prime)
    (hs : (∑ p ∈ s, p) = m) : 8 ≤ m := by
  have e := Finset.sum_le_sum (s := s) (f := fun _ => 2) (g := fun p => p)
    (fun p h => (hp p h).1.two_le)
  rw [Finset.sum_const, nsmul_eq_mul, hc, hs] at e
  change (2 * n) * 2 ≤ m at e
  omega

lemma residues {n m : ℕ} {s : Finset ℕ} (hn : 2 ≤ n) (hm : Even m)
    (hc : s.card = 2 * n) (hp : ∀ p ∈ s, p.Prime ∧ 2 * p < m ∧ (m - p).Prime)
    (hs : (∑ p ∈ s, p) = m) (h3 : m % 3 ≠ 0) :
    (∀ p ∈ s, p ≠ 3 → p % 6 = if m % 6 = 2 then 1 else 5) ∧
    ((3 ∈ s ∧ n % 3 = 0) ∨ (3 ∉ s ∧ n % 3 = 1)) := by
  have h8 := lower_bound hn hc hp hs
  have he := Nat.even_iff.mp hm
  have hr : ∀ p ∈ s, p ≠ 3 → p % 6 = if m % 6 = 2 then 1 else 5 := by
    intro p h hne
    obtain ⟨pp, lt, pq⟩ := hp p h
    have po := pp.eq_two_or_odd
    have qo := pq.eq_two_or_odd
    have a1 := nonzero_mod_three pp hne
    have a2 := nonzero_mod_three pq (by omega)
    have check : ∀ a b : Fin 6, a.val % 2 = 0 → a.val % 3 ≠ 0 →
        b.val % 2 = 1 → b.val % 3 ≠ 0 → a.val % 3 ≠ b.val % 3 →
        b.val = if a.val = 2 then 1 else 5 := by decide
    have neq : m % 3 ≠ p % 3 := by
      intro eq
      have e := (Nat.modEq_iff_dvd' (show p ≤ m by omega)).mp (show p ≡ m [MOD 3] from eq.symm)
      exact a2 (Nat.mod_eq_zero_of_dvd e)
    apply check ⟨m % 6, Nat.mod_lt _ (by decide)⟩ ⟨p % 6, Nat.mod_lt _ (by decide)⟩
    all_goals simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    all_goals omega
  refine ⟨hr, ?_⟩
  by_cases h : 3 ∈ s
  · refine Or.inl ⟨h, ?_⟩
    have t := sum_residue (s.erase 3) _ (fun p hp =>
      hr p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
    have u := Finset.sum_erase_add _ (fun p => p) h
    rw [hs] at u
    rw [Finset.card_erase_of_mem h, hc] at t
    split at t <;> omega
  · refine Or.inr ⟨h, ?_⟩
    have t := sum_residue s _ (fun p hp => hr p hp (by rintro rfl; exact h hp))
    rw [hs, hc] at t
    split at t <;> omega

lemma endpoints {m : ℕ} (hm : Even m) (h8 : 8 ≤ m)
    (h : ¬ (NotSumTwoPrimes (m - 1) ∧ NotDiffTwoPrimes (m + 1))) :
    (m - 3).Prime ∨ (m + 3).Prime := by
  have he := Nat.even_iff.mp hm
  by_contra hpr
  apply h
  constructor
  · rintro ⟨p, q, hp, hq, e⟩
    have a1 := hp.eq_two_or_odd
    have a2 := hq.eq_two_or_odd
    rcases (show p = m - 3 ∨ q = m - 3 by omega) with rfl | rfl
    · exact hpr (.inl hp)
    · exact hpr (.inl hq)
  · rintro ⟨p, q, hp, hq, e⟩
    have a1 := hp.eq_two_or_odd
    have a2 := hq.eq_two_or_odd
    have eq : q = m + 3 := by omega
    exact hpr (.inr (eq ▸ hq))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a191837.main := by
  intro ex withThree withoutThree n hn
  have exists_rep : {m : ℕ | Even m ∧ Rep n m}.Nonempty := by
    rcases hn.eq_or_lt with he | h
    · subst n
      refine ⟨48, ⟨24, rfl⟩, {5, 7, 17, 19}, ?_⟩
      decide
    · exact ex n h
  have spec : Even (a n) ∧ Rep n (a n) := Nat.sInf_mem exists_rep
  have least (k : ℕ) (hk : Even k ∧ Rep n k) : a n ≤ k :=
    Nat.sInf_le (s := {m : ℕ | Even m ∧ Rep n m}) hk
  obtain ⟨hm, s, hc, hp, hs⟩ := spec
  have h8 := lower_bound hn hc hp hs
  by_contra bad
  have ep := endpoints hm h8 bad
  have h3 : a n % 3 ≠ 0 := by
    rcases ep with h | h <;> have := nonzero_mod_three h (by omega) <;> omega
  have he := Nat.even_iff.mp hm
  have r : a n % 6 = 2 ∨ a n % 6 = 4 := by omega
  obtain ⟨hr, cases⟩ := residues hn hm hc hp hs h3
  rcases cases with ⟨h, e⟩ | ⟨h, e⟩
  · obtain ⟨k, lt, hk⟩ := withThree n _ s (by omega) e r hc h hs hp hr
    exact lt.not_ge (least k hk)
  · have u := fun p hp => hr p hp (by rintro rfl; exact h hp)
    obtain ⟨k, lt, hk⟩ := withoutThree n _ s (by omega) e r hc hs hp u ep
    exact lt.not_ge (least k hk)

end OMA.R_oeis_a191837_R1
