import OMAReductions.R_oeis_a258076_R1

-- Reduction oeis-a258076.R1.H2.R1 of step oeis-a258076.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a258076_R1_H2_R1
open OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

/- If r² is absent, probe the sequence at rq for every sufficiently large
prime q. The prime-support lemma forces rq to occur. Its two neighbors
must be repeat sources, and the preceding term must be a multiple uq of q.
Moreover rq sets a record in the sense that every smaller multiple of q
has already occurred, and r ≤ 2u. This isolates a growth question and a
finite set of forbidden consecutive ratios for each fixed cutoff. -/

/-- Linear bound for the predecessor of a prime multiple at a record insertion.
Only drops with a common prime and a repeat on either side are relevant. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA258076 a → ∀ r : ℕ, 4 ≤ r → 2 ∣ r →
    ∃ C N : ℕ, ∀ q : ℕ, q.Prime → N ≤ q → ∀ n : ℕ,
    a (n+1) = q*r → q ∣ a n → (a n).Coprime r →
    thueMorse n = thueMorse (n+1) → thueMorse (n+2) = thueMorse (n+3) →
    (∀ d : ℕ, 0 < d → d < r → ∃ i < n+1, a i = q*d) → a n ≤ q*C

/-- For a fixed finite list of multipliers, arbitrarily large primes avoid
all these adjacent pairs with prescribed second multiplier. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA258076 a → ∀ r : ℕ, 4 ≤ r → 2 ∣ r →
    ∀ C N : ℕ, ∃ q : ℕ, q.Prime ∧ N ≤ q ∧
      ∀ u : ℕ, u ≤ C → r ≤ 2*u → u.Coprime r →
        ∀ n : ℕ, a n = q*u → a (n+1) ≠ q*r

lemma twice_unused {a : ℕ → ℕ} (h : IsA258076 a) {B n : ℕ}
    (large : (Finset.range (B+2)).sup a < a n)
    (odd : ∀ j ≥ B, thueMorse j = thueMorse (j+1) → Nat.Coprime 2 (a j)) :
    ∀ i < n+1, a i ≠ 2*a n := by
  intro i hi e
  have pos := positive_terms h n
  have late : B+2 ≤ i := by
    by_contra! lt
    have := Finset.le_sup (f := a) (Finset.mem_range.mpr lt)
    omega
  have ilt : i < n := by
    by_contra! ge
    have : i = n := by omega
    subst i
    omega
  have step := h.2.2 i (by omega)
  have co : ¬ Nat.Coprime (a n) (a (i-1)) := by
    intro c
    by_cases b : thueMorse (i-1) = thueMorse i
    · have o := odd (i-1) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using b)
      apply step.1.2.2.1 b
      rw [e]
      exact o.mul_left c
    · have sm := step.2 (show a n ∈ _ from ⟨pos,fun j hj => earlier_ne h (by omega : j<n),
        fun he => (b he).elim, fun _ => c⟩)
      omega
  have rep : thueMorse (i-1) = thueMorse i := by
    by_contra ne
    exact co ((step.1.2.2.2 ne).coprime_dvd_left (e ▸ dvd_mul_left (a n) 2))
  have sm := step.2 (show a n ∈ _ from ⟨pos,fun j hj => earlier_ne h (by omega : j<n),
    fun _ => co, fun he => (he rep).elim⟩)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a258076_R1.H2 := by
  intro growth avoid a h i even
  let r := a i
  change ∃ j, a j = r^2
  have hr : 0 < r := positive_terms h i
  have er : 2 ∣ r := even
  by_cases small : r < 4
  · rw [show r=2 by omega]
    exact prime_power_occurs h Nat.prime_two 2
  by_contra! miss
  obtain ⟨B,hB⟩ := missing_switch h (pow_pos hr 2) miss
  have dr : r ∣ r^2 := dvd_pow_self r (by decide)
  have odd (j : ℕ) (hj : B ≤ j) (rep : thueMorse j = thueMorse (j+1)) :
      Nat.Coprime 2 (a j) := ((hB j hj).mpr rep).coprime_dvd_left (er.trans dr)
  obtain ⟨C,N,bound⟩ := growth a h r (by omega) er
  let M := (Finset.range (B+3)).sup a
  obtain ⟨q,hq,big,ban⟩ := avoid a h r (by omega) er C (N+r^2+M+1)
  obtain ⟨j,eq⟩ : ∃ j, a j = q*r := by
    by_contra! no
    have d := (missing_prime_divisors h (pow_pos hr 2) (Nat.mul_pos hq.pos hr)
      miss no hq).mpr (dvd_mul_right _ _)
    have := Nat.le_of_dvd (pow_pos hr 2) d
    omega
  have late : B+3 ≤ j := by
    by_contra! lt
    have le : a j ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr lt)
    have := Nat.le_mul_of_pos_right q hr
    omega
  obtain _|n := j
  · omega
  have st := h.2.2 (n+1) (by omega)
  simp only [Nat.add_sub_cancel] at st
  have rep : thueMorse n = thueMorse (n+1) := by
    by_contra ne
    have bad := (hB n (by omega)).mp
      (((st.1.2.2.2 ne).coprime_dvd_left
        (show r ∣ a (n+1) by rw [eq]; exact dvd_mul_left _ _)).pow_left 2)
    exact ne bad
  have c := (hB n (by omega)).mpr rep
  have cr := (c.coprime_dvd_left dr).symm
  have dq : q ∣ a n := by
    by_contra nd
    apply st.1.2.2.1 rep
    rw [eq]
    exact (hq.coprime_iff_not_dvd.mpr nd).mul_left cr.symm
  have rep' : thueMorse (n+2) = thueMorse (n+3) := by
    have next := (h.2.2 (n+2) (by omega)).1.2.2.2 (isolated_repeat n rep)
    rw [show n+2-1=n+1 by omega,eq] at next
    exact (hB _ (by omega : B ≤ n+2)).mp
      ((next.symm.coprime_dvd_left (dvd_mul_left r q)).pow_left 2)
  have record (d : ℕ) (hd : 0 < d) (lt : d < r) : ∃ i < n+1, a i = q*d := by
    by_contra! no
    have le := st.2 (show q*d ∈ _ from ⟨Nat.mul_pos hq.pos hd,no,
      fun _ => Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,dvd_mul_right _ _,dq⟩,
      fun ne => (ne rep).elim⟩)
    exact (Nat.mul_lt_mul_of_pos_left lt hq.pos).not_ge (eq ▸ le)
  have upper := bound q hq (by omega) n eq dq cr rep rep' record
  have lower : a (n+1) ≤ 2*a n := by
    have big' : (Finset.range (B+2)).sup a < a n := by
      have le := Nat.le_of_dvd (positive_terms h n) dq
      have mono : (Finset.range (B+2)).sup a ≤ M :=
        Finset.sup_mono (Finset.range_mono (by omega))
      omega
    exact st.2 (show 2*a n ∈ _ from ⟨by have := positive_terms h n; omega,
      twice_unused h big' odd,fun _ =>
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,dq.trans (dvd_mul_left _ _),dq⟩,
      fun ne => (ne rep).elim⟩)
  obtain ⟨u,eu⟩ := dq
  rw [eq,eu,mul_left_comm] at lower
  rw [eu] at upper
  exact ban u (Nat.le_of_mul_le_mul_left upper hq.pos)
    (Nat.le_of_mul_le_mul_left lower hq.pos)
    (cr.coprime_dvd_left (by rw [eu]; exact dvd_mul_left _ _)) n eu eq

end OMA.R_oeis_a258076_R1_H2_R1
