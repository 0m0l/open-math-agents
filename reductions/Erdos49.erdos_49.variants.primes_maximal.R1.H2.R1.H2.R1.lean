import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1

/-! Write h = b - φ(a). Below the cubic threshold h³ < b² every member
is a product of two primes, both at most h. Either the last or the penultimate
term has distinct prime factors. Counting even totients up to that term
gives 2√b + 2(|A|-1) ≤ h+1, including when the last term is a square. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (a b h : ℕ), a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
    2 ≤ A.card → 3 ≤ a.totient → h = b - a.totient →
    4 * b ≤ (h + 3 - 2 * A.card) ^ 2 → h ^ 3 < b ^ 2 →
    (∀ n ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ≤ h ∧ b ≤ p * h ∧ n = p * q) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p * q ∈ A) →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    a.totient.primeCounting + A.card = b.primeCounting + 1 →
    (∀ t : ℕ, a ≤ t → t < b →
      ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧ y.totient.primeCounting < x.primeCounting) →
    False

def H2 : Prop :=
  ∀ (A : Finset ℕ) (a b : ℕ), a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
    2 ≤ A.card → (∀ n ∈ A, ¬ n.Prime) → 3 ≤ a.totient →
    b ^ 2 ≤ (b - a.totient) ^ 3 →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    a.totient.primeCounting + A.card = b.primeCounting + 1 →
    (∀ t : ℕ, a ≤ t → t < b →
      ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧ y.totient.primeCounting < x.primeCounting) →
    False

-- All divisors of q are proper divisors of n. Sum their totients.
lemma divisor_budget {q n : ℕ} (hd : q ∣ n) (hlt : q < n) :
    n.totient + q ≤ n := by
  have hn : n ≠ 0 := by omega
  have hq : q ≠ 0 := by rintro rfl; simp_all
  have hnot : n ∉ q.divisors := fun h =>
    hlt.not_ge (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors h))
  have sub : insert n q.divisors ⊆ n.divisors :=
    Finset.insert_subset (Nat.mem_divisors_self n hn) (Nat.divisors_subset_of_dvd hn hd)
  have hs := Finset.sum_le_sum_of_subset (f := Nat.totient) sub
  rwa [Finset.sum_insert hnot, Nat.sum_totient, Nat.sum_totient] at hs

lemma short_factorization {n b h : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hnb : n ≤ b) (hspan : b ≤ h + n.totient) (hshort : h ^ 3 < b ^ 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ≤ h ∧ b ≤ p * h ∧ n = p * q := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hcomp
  have hq2 := hp.two_le.trans hpq
  have hd : q ∣ n := ⟨p, by rw [mul_comm, he]⟩
  have hlt : q < n := by
    have := Nat.mul_le_mul_right q hp.two_le
    omega
  have hc := divisor_budget hd hlt
  have hqh : q ≤ h := by omega
  have hbh : b ≤ p * h := by
    obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hqh
    rw [hd', mul_add, he]
    have := Nat.mul_le_mul_right d hp.one_lt.le
    omega
  refine ⟨p, q, hp, ?_, hpq, hqh, hbh, he.symm⟩
  by_contra hq
  have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hd)
  have hsq : p ^ 2 ≤ h := (Nat.pow_le_pow_left hmin 2).trans
    ((Nat.minFac_sq_le_self (by omega) hq).trans hqh)
  apply hshort.not_ge
  calc
    b ^ 2 ≤ (p * h) ^ 2 := Nat.pow_le_pow_left hbh 2
    _ = p ^ 2 * h ^ 2 := mul_pow _ _ _
    _ ≤ h * h ^ 2 := Nat.mul_le_mul_right _ hsq
    _ = h ^ 3 := by ring

lemma totient_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (p * q).totient + p + q = p * q + 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hlt.ne),
    Nat.totient_prime hp, Nat.totient_prime hq]
  have hp' := hp.two_le
  have ep : p - 1 + 1 = p := by omega
  have eq : q - 1 + 1 = q := by omega
  nlinarith [congrArg (fun x => x * (q - 1)) ep, congrArg (fun x => p * x) eq]

lemma even_budget {S : Finset ℕ} {a z : ℕ} (ha : 3 ≤ a.totient)
    (bounds : ∀ n ∈ S, a ≤ n ∧ n ≤ z) (haz : a ≤ z)
    (mono : StrictMonoOn Nat.totient (S : Set ℕ)) (hma : a ∈ S) (hmz : z ∈ S) :
    a.totient + 2 * S.card ≤ z.totient + 2 := by
  have ha3 := ha.trans (Nat.totient_le a)
  have hc : S.card ≤ (Finset.Icc (a.totient / 2) (z.totient / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n.totient / 2)
    · intro n hn
      obtain ⟨hl, hu⟩ := bounds n hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (mono.monotoneOn hma hn hl),
        Nat.div_le_div_right (mono.monotoneOn hn hmz hu)⟩
    · intro x hx y hy he
      have hax := (bounds x hx).1
      have hay := (bounds y hy).1
      obtain ⟨i, hi⟩ := Nat.totient_even (by omega : 2 < x)
      obtain ⟨j, hj⟩ := Nat.totient_even (by omega : 2 < y)
      apply mono.injOn hx hy
      dsimp at he
      omega
  rw [Nat.card_Icc] at hc
  have := mono.monotoneOn hma hmz haz
  obtain ⟨i, hi⟩ := Nat.totient_even (by omega : 2 < a)
  omega

-- Just below an odd prime square r², a nonsquare semiprime has totient
-- strictly below (r-1)². Evenness buys the full two-unit spacing.
lemma before_square {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hr : r.Prime) (h : p * q < r * r) :
    (p * q).totient + 2 * r + 1 ≤ r * r := by
  have hp2 := hp.two_le
  have hn : 4 < p * q := by nlinarith
  have hr2 : 2 < r := by nlinarith [hr.two_le]
  have he := totient_pair hp hq hlt
  have hbound : (p * q).totient + 2 * r ≤ r * r := by
    by_cases hs : 2 * r ≤ p + q
    · omega
    have hsq : 4 * p * q ≤ (p + q) ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      nlinarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show p + q + 1 ≤ 2 * r by omega)
    nlinarith [congrArg (fun x => x ^ 2) hd, Nat.mul_le_mul_right d hp2]
  obtain ⟨i, hi⟩ := Nat.totient_even (by omega : 2 < p * q)
  obtain ⟨j, hj⟩ := (hr.odd_of_ne_two hr2.ne').mul (hr.odd_of_ne_two hr2.ne')
  omega

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1.H2 := by
  intro short long A a b ha hb bounds size comp hφ mono count overlap
  let h := b - a.totient
  by_cases hs : h ^ 3 < b ^ 2
  · have span : ∀ n ∈ A, b ≤ h + n.totient := by
      intro n hn
      have ht : a.totient ≤ n.totient := mono.monotoneOn ha hn (bounds n hn).1
      dsimp [h]
      omega
    have factors : ∀ n ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ≤ h ∧
        b ≤ p * h ∧ n = p * q := by
      intro n hn
      obtain ⟨han, hnb⟩ := bounds n hn
      have := Nat.totient_le a
      exact short_factorization (by omega) (comp n hn) hnb (span n hn) hs
    have hab : a < b := by
      by_contra! hba
      have : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
        have := bounds x hx
        have := bounds y hy
        omega
      omega
    have finish := fun hbound hpair =>
      short A a b h ha hb bounds size hφ rfl hbound hs factors hpair mono count overlap
    obtain ⟨r, s, hr, hs', hrs, _, _, he⟩ := factors b hb
    rcases hrs.lt_or_eq with lt | rfl
    · have ht := even_budget hφ bounds hab.le mono ha hb
      have hid := totient_pair hr hs' lt
      rw [← he] at hid
      have hle : r + s ≤ h + 3 - 2 * A.card := by dsimp [h]; omega
      refine finish (le_trans ?_ (Nat.pow_le_pow_left hle 2)) ⟨r, s, hr, hs', lt, he ▸ hb⟩
      rw [he]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt.le
      nlinarith
    · let S := A.erase b
      have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab.ne, ha⟩
      let z := S.max' ⟨a, haS⟩
      have hz : z ∈ S := S.max'_mem _
      have hzA := Finset.mem_of_mem_erase hz
      have hzb : z < b := lt_of_le_of_ne (bounds z hzA).2 (Finset.mem_erase.mp hz).1
      have ht := even_budget hφ (fun n hn => ⟨(bounds n (Finset.mem_of_mem_erase hn)).1,
        Finset.le_max' S n hn⟩) (bounds z hzA).1 (mono.mono (Finset.erase_subset _ _)) haS hz
      obtain ⟨p, q, hp, hq, hpq, _, _, hez⟩ := factors z hzA
      have lt : p < q := by
        by_contra! hle
        have heq := le_antisymm hpq hle
        rw [← heq] at hez
        obtain ⟨x, hx, y, hy, hxt, hty, hgap⟩ := overlap (b - 1) (by omega) (by omega)
        have hyb := (bounds y hy).2
        have hy' : y = b := by omega
        have hxz : x ≤ z := Finset.le_max' S x (Finset.mem_erase.mpr ⟨by omega, hx⟩)
        rw [hy', he] at hgap
        apply hgap.not_ge
        apply Nat.monotone_primeCounting
        apply hxz.trans
        have hpr : p < r := by
          by_contra! hle'
          have := Nat.mul_le_mul hle' hle'
          omega
        rw [hez, ← sq r, Nat.totient_prime_pow hr (by decide : 0 < 2), pow_one]
        exact Nat.mul_le_mul hpr.le (by omega)
      have hbound : z.totient + 2 * r + 1 ≤ b := by
        rw [he, hez]
        exact before_square hp hq lt hr (by omega)
      have hc : S.card = A.card - 1 := Finset.card_erase_of_mem hb
      change a.totient + 2 * S.card ≤ z.totient + 2 at ht
      rw [hc] at ht
      have hle : 2 * r ≤ h + 3 - 2 * A.card := by dsimp [h]; omega
      refine finish (le_trans ?_ (Nat.pow_le_pow_left hle 2)) ⟨p, q, hp, hq, lt, hez ▸ hzA⟩
      rw [he]
      ring_nf
      exact le_rfl
  · exact long A a b ha hb bounds size comp hφ (le_of_not_gt hs) mono count overlap

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1
