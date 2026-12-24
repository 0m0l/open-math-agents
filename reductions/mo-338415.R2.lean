import OMAStatements.S_mo_338415

/-!
# A two-channel weighted sieve for the forest-fire sequence (MO 338415)
Credit: @WahajAB

A blocker for the value 1 at site n uses the two earlier sites n-2k,n-k.
Ignore blockers whose midpoint already has value 1, and put the other
blockers in two channels by parity of a(n-k) - 1. This is a height split;
both channels keep all lags. On block [2^s,2^(s+1)) give the site with
channel count c weight (4(s+1))^(-c) in that channel.

The first two steps bound a one-channel weighted mean count. The last
asks for simultaneous control of the inflation of each mean under the
other channel's reweighting, on arbitrarily late blocks. These are open
estimates, not numerical claims. No independence of the channels is assumed.

The finite lemma below proves that at least one quarter of the joint mass
then lies on sites with both counts zero. If there were only finitely many
1s, the ignored blockers could affect only a bounded initial segment.
-/

namespace OMA.R_mo_338415_R2

open OMA.S_mo_338415 Finset

/-- Deterministic, finite form of the weighted sieve. The weights need
not factor across sites, and each channel may depend on all the others. -/
theorem joint_mass (I : Finset ℕ) (hI : I.Nonempty)
    (c : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℚ) (hw : ∀ i n, 0 < w i n)
    (marginal : ∀ i : ℕ, i ≤ 1 →
      8 * (∑ n ∈ I, (c i n : ℚ) * w i n) ≤ ∑ n ∈ I, w i n)
    (cross : ∀ i : ℕ, i ≤ 1 →
      (∑ n ∈ I, (c i n : ℚ) * (w 0 n * w 1 n)) * (∑ n ∈ I, w i n) ≤
        3 * (∑ n ∈ I, (c i n : ℚ) * w i n) * (∑ n ∈ I, w 0 n * w 1 n)) :
    (∑ n ∈ I, w 0 n * w 1 n) ≤
      4 * (∑ n ∈ I.filter (fun n => c 0 n = 0 ∧ c 1 n = 0), w 0 n * w 1 n) := by
  let p := fun n => w 0 n * w 1 n
  have hp : ∀ n, 0 < p n := fun n => mul_pos (hw 0 n) (hw 1 n)
  have hpI : 0 < ∑ n ∈ I, p n := sum_pos (fun n _ => hp n) hI
  have channel (i : ℕ) (hi : i ≤ 1) :
      8 * (∑ n ∈ I, (c i n : ℚ) * p n) ≤ 3 * (∑ n ∈ I, p n) := by
    have hwi : 0 < ∑ n ∈ I, w i n := sum_pos (fun n _ => hw i n) hI
    apply le_of_mul_le_mul_right _ hwi
    have hi' := mul_le_mul_of_nonneg_right (marginal i hi) hpI.le
    have hcross : (∑ n ∈ I, (c i n : ℚ) * p n) * (∑ n ∈ I, w i n) ≤
        3 * (∑ n ∈ I, (c i n : ℚ) * w i n) * (∑ n ∈ I, p n) := cross i hi
    linarith only [hi', hcross]
  have cover : (∑ n ∈ I, p n) ≤ (∑ n ∈ I, (c 0 n : ℚ) * p n) +
      (∑ n ∈ I, (c 1 n : ℚ) * p n) +
      ∑ n ∈ I.filter (fun n => c 0 n = 0 ∧ c 1 n = 0), p n := by
    rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    by_cases h : c 0 n = 0 ∧ c 1 n = 0
    · simp [h.1, h.2]
    · rw [if_neg h, add_zero, ← add_mul]
      have hc : (1 : ℚ) ≤ (c 0 n : ℚ) + (c 1 n : ℚ) := by
        exact_mod_cast (show 1 ≤ c 0 n + c 1 n by omega)
      simpa using mul_le_mul_of_nonneg_right hc (hp n).le
  change (∑ n ∈ I, p n) ≤ 4 * ∑ n ∈ I.filter (fun n => c 0 n = 0 ∧ c 1 n = 0), p n
  linarith only [cover, channel 0 (by decide), channel 1 le_rfl]

/-- The ignored equal-height pairs can reach at most twice the last index
of a 1. No assumption about the frequency of higher values is needed. -/
private theorem positive_blocker (B : ℕ)
    (hb : ∀ n, a n = 1 → n ≤ B) (n : ℕ) (hn : 2*B < n) :
    ∃ k : ℕ, k < n ∧ 0 < k ∧ 2*k ≤ n ∧ 1 < a (n-k) ∧
      a (n-2*k) + 1 = 2 * a (n-k) := by
  by_contra h
  have hm : IsLeast {m : ℕ | 0 < m ∧ ∀ k : Fin (n / 2),
      (m : ℤ) - a (n - (k + 1)) ≠
        (a (n - (k + 1)) : ℤ) - a (n - 2 * (k + 1))} 1 := by
    refine ⟨⟨by decide, ?_⟩, fun m hm => hm.1⟩
    intro k hk
    have hkn := k.isLt
    have hmid := hb (n - (k.val + 1))
    apply h
    exact ⟨k.val+1, by omega, by omega, by omega, by omega, by omega⟩
  have ha : a n = 1 := by
    rw [a]
    exact hm.csInf_eq
  exact (show B < n by omega).not_ge (hb n ha)

/-- The one-channel estimate for odd midpoint heights greater than one. -/
def H1 : Prop :=
  ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
    let I := Ico (2^s : ℕ) (2^(s+1))
    let c := fun (i n : ℕ) =>
      ((range n).filter fun k => 0 < k ∧ 2*k ≤ n ∧
        1 < a (n-k) ∧ a (n-2*k) + 1 = 2 * a (n-k) ∧
        (a (n-k) - 1) % 2 = i).card
    let w := fun (i n : ℕ) => (1 / (4 * ((s : ℚ) + 1))) ^ c i n
    8 * (∑ n ∈ I, (c 0 n : ℚ) * w 0 n) ≤ ∑ n ∈ I, w 0 n

/-- The one-channel estimate for even midpoint heights greater than one. -/
def H2 : Prop :=
  ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
    let I := Ico (2^s : ℕ) (2^(s+1))
    let c := fun (i n : ℕ) =>
      ((range n).filter fun k => 0 < k ∧ 2*k ≤ n ∧
        1 < a (n-k) ∧ a (n-2*k) + 1 = 2 * a (n-k) ∧
        (a (n-k) - 1) % 2 = i).card
    let w := fun (i n : ℕ) => (1 / (4 * ((s : ℚ) + 1))) ^ c i n
    8 * (∑ n ∈ I, (c 1 n : ℚ) * w 1 n) ≤ ∑ n ∈ I, w 1 n

/-- A bound on both cross-channel inflation factors on cofinally many blocks. -/
def H3 : Prop :=
  ∀ S : ℕ, ∃ s : ℕ, S ≤ s ∧
    let I := Ico (2^s : ℕ) (2^(s+1))
    let c := fun (i n : ℕ) =>
      ((range n).filter fun k => 0 < k ∧ 2*k ≤ n ∧
        1 < a (n-k) ∧ a (n-2*k) + 1 = 2 * a (n-k) ∧
        (a (n-k) - 1) % 2 = i).card
    let w := fun (i n : ℕ) => (1 / (4 * ((s : ℚ) + 1))) ^ c i n
    let p := fun n => w 0 n * w 1 n
    ∀ i : ℕ, i ≤ 1 →
      (∑ n ∈ I, (c i n : ℚ) * p n) * (∑ n ∈ I, w i n) ≤
        3 * (∑ n ∈ I, (c i n : ℚ) * w i n) * (∑ n ∈ I, p n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338415.main := by
  rintro ⟨s₀, h₀⟩ ⟨s₁, h₁⟩ h₂
  change {n : ℕ | a n = 1}.Infinite
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hb : ∀ n, a n = 1 → n ≤ B := fun _ hn => hB hn
  obtain ⟨s, hs, hcross⟩ := h₂ (s₀ + s₁ + 2*B)
  let I := Ico (2^s : ℕ) (2^(s+1))
  let c := fun (i n : ℕ) =>
    ((range n).filter fun k => 0 < k ∧ 2*k ≤ n ∧
      1 < a (n-k) ∧ a (n-2*k) + 1 = 2 * a (n-k) ∧
      (a (n-k) - 1) % 2 = i).card
  let w := fun (i n : ℕ) => (1 / (4 * ((s : ℚ) + 1))) ^ c i n
  have hI : I.Nonempty := by
    refine ⟨2^s, mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
    rw [pow_succ]
    have : 0 < (2:ℕ)^s := by positivity
    omega
  have hw : ∀ i n, 0 < w i n := by
    intro i n
    dsimp [w]
    positivity
  have marginal : ∀ i : ℕ, i ≤ 1 →
      8 * (∑ n ∈ I, (c i n : ℚ) * w i n) ≤ ∑ n ∈ I, w i n := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h₀ s (by omega)
    · exact h₁ s (by omega)
  have mass := joint_mass I hI c w hw marginal hcross
  have hpos : 0 < ∑ n ∈ I, w 0 n * w 1 n :=
    sum_pos (fun n _ => mul_pos (hw 0 n) (hw 1 n)) hI
  have hempty : I.filter (fun n => c 0 n = 0 ∧ c 1 n = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hnI, hc₀, hc₁⟩ := mem_filter.mp hn
    have hlo : 2^s ≤ n := (mem_Ico.mp hnI).1
    have hlarge := s.lt_two_pow_self
    obtain ⟨k, hkn, hk, hk', hmid, heq⟩ := positive_blocker B hb n (by omega)
    let i := (a (n-k) - 1) % 2
    have hc : 0 < c i n :=
      card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr hkn, hk, hk', hmid, heq, rfl⟩⟩
    have hi : i = 0 ∨ i = 1 := by dsimp [i]; omega
    rcases hi with hi | hi <;> rw [hi] at hc <;> omega
  rw [hempty, sum_empty, mul_zero] at mass
  exact hpos.not_ge mass

end OMA.R_mo_338415_R2
