import OMAStatements.S_oeis_a215174

/-!
Choose W with a prescribed number of split prime factors.
For m = 2 W l with l a fresh prime, compare total representations with
ordered pairs of different representations. The fourth power of the
binary logarithm separates the expected inverse third and fifth powers.
The remaining minimum comparison only requires competitors built out of
split primes and at most one factor of 2.
-/

namespace OMA.R_oeis_a215174_R2

open Finset OMA.S_oeis_a215174

private theorem chooseW (k : ℕ) :
    ∃ w : ℕ, w ≠ 0 ∧ w.primeFactors.card = k ∧ ∀ p ∈ w.primeFactors, p % 4 = 1 := by
  induction k with
  | zero => exact ⟨1, by decide, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, hc, hp⟩ := ih
    obtain ⟨p, h, hlt, he⟩ := Nat.exists_prime_gt_modEq_one w (by decide : 4 ≠ 0)
    have hnew : p ∉ w.primeFactors :=
      fun ha => hlt.not_ge (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp ha).2.1)
    refine ⟨p*w, mul_ne_zero h.ne_zero hw, ?_, ?_⟩
    · rw [Nat.primeFactors_mul h.ne_zero hw, h.primeFactors, singleton_union,
        card_insert_of_notMem hnew, hc]
    · rw [Nat.primeFactors_mul h.ne_zero hw, h.primeFactors, singleton_union]
      intro q hq
      rcases mem_insert.mp hq with rfl|u
      · exact he
      · exact hp q u

private theorem fresh {w l : ℕ} (hw : w ≠ 0)
    (hp : ∀ p ∈ w.primeFactors, p % 4 = 1)
    (hl : Nat.Prime l) (h : ¬ l ∣ 2*w) :
    (2*w*l).primeFactors.card = w.primeFactors.card + 2 := by
  have hw' : 2*w ≠ 0 := by positivity
  have h2 : 2 ∉ w.primeFactors := fun a => by have := hp 2 a; omega
  have hn : l ∉ (2*w).primeFactors := fun a => h (Nat.mem_primeFactors.mp a).2.1
  rw [Nat.primeFactors_mul hw' hl.ne_zero, hl.primeFactors, union_comm, singleton_union,
    card_insert_of_notMem hn, Nat.primeFactors_mul (by decide) hw, Nat.prime_two.primeFactors,
    singleton_union, card_insert_of_notMem h2]

private theorem splitFactors {m : ℕ} (h : IsA214723 m) (hc : 3 ≤ m.primeFactors.card) :
    (¬ 4 ∣ m) ∧ ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1 := by
  unfold IsA214723 at h
  obtain ⟨⟨a,b⟩, hab⟩ := card_pos.mp (Nat.zero_lt_one.trans_eq h.symm)
  obtain ⟨_,_,ha,hb,e⟩ := mem_filter.mp hab
  change Nat.Prime a at ha
  change Nat.Prime b at hb
  change a^2+b^2=m at e
  have ne : a ≠ b := by
    intro he
    rw [he, ← two_mul] at e
    rw [← e, Nat.primeFactors_mul (by decide) (pow_ne_zero _ hb.ne_zero),
      Nat.prime_two.primeFactors, Nat.primeFactors_prime_pow (by decide) hb] at hc
    have := card_union_le ({2} : Finset ℕ) {b}
    simp only [card_singleton] at this
    omega
  have sq := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime e.symm
    ((Nat.coprime_primes ha hb).mpr ne)
  constructor
  · intro h4
    have bad : IsSquare (-1 : ZMod 4) := by
      simpa only [map_neg, map_one] using sq.map (ZMod.castHom h4 (ZMod 4))
    obtain ⟨r, hr⟩ := bad
    exact (by decide : ∀ x : ZMod 4, (-1 : ZMod 4) ≠ x*x) r hr
  intro p hmem
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  have : Fact p.Prime := ⟨pr⟩
  have sqp : IsSquare (-1 : ZMod p) := by
    simpa only [map_neg, map_one] using sq.map (ZMod.castHom hd (ZMod p))
  have := ZMod.exists_sq_eq_neg_one_iff.mp sqp
  rcases pr.eq_two_or_odd with he|he <;> omega

private theorem witness (lo :
  ∀ (R : ℕ → ℕ),
    (∀ m : ℕ, R m = (((range (m + 1)) ×ˢ (range (m + 1))).filter
      (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 ^ 2 + pq.2 ^ 2 = m)).card) →
    ∀ w : ℕ, w ≠ 0 → (∀ p ∈ w.primeFactors, p % 4 = 1) →
    ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
      X < (∑ l ∈ (range X).filter (fun l => Nat.Prime l ∧ ¬ l ∣ 2*w),
        R (2*w*l)) * (Nat.log 2 X)^4) (hi :
  ∀ (R : ℕ → ℕ),
    (∀ m : ℕ, R m = (((range (m + 1)) ×ˢ (range (m + 1))).filter
      (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 ^ 2 + pq.2 ^ 2 = m)).card) →
    ∀ w : ℕ, w ≠ 0 → (∀ p ∈ w.primeFactors, p % 4 = 1) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
      (∑ l ∈ (range X).filter (fun l => Nat.Prime l ∧ ¬ l ∣ 2*w),
        R (2*w*l) * (R (2*w*l)-1)) * (Nat.log 2 X)^4 ≤ X) {n : ℕ} (h : 1 ≤ n) :
    {m : ℕ | IsA214723 m ∧ m.primeFactors.card = n}.Nonempty := by
  rcases eq_or_lt_of_le h with hn|hn
  · subst n
    exact ⟨8, by unfold IsA214723; decide, by
      rw [show 8 = 2^3 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
        card_singleton]⟩
  let k := n-2
  rw [show n = k+2 by omega]
  obtain ⟨w, hw, hc, hp⟩ := chooseW k
  let R (m : ℕ) := (((range (m + 1)) ×ˢ (range (m + 1))).filter
    (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
      pq.1 ^ 2 + pq.2 ^ 2 = m)).card
  obtain ⟨B,hB⟩ := hi R (fun _ => rfl) w hw hp
  obtain ⟨X,hX,hbig⟩ := lo R (fun _ => rfl) w hw hp B
  by_contra hn
  apply hbig.not_ge
  refine le_trans (Nat.mul_le_mul_right _ (sum_le_sum ?_)) (hB X hX)
  intro l hl
  obtain ⟨pr,hd⟩ := (mem_filter.mp hl).2
  have bad : R (2*w*l) ≠ 1 := fun e => hn ⟨2*w*l,e,(fresh hw hp pr hd).trans (by rw [hc])⟩
  change R (2*w*l) ≤ R (2*w*l) * (R (2*w*l)-1)
  rcases Nat.eq_zero_or_pos (R (2*w*l)) with e|e
  · simp [e]
  · exact Nat.le_mul_of_pos_right _ (by omega)

/-- Small witnesses and the gap to competitors missing 2 or 5. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m.primeFactors.card → m.primeFactors.card ≤ 8 →
    (¬ 4 ∣ m) → (∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) →
    IsA214723 m → m % 10 ≠ 0 →
    ∃ t : ℕ, t < m ∧ t.primeFactors.card = m.primeFactors.card ∧ IsA214723 t ∧ t % 10 = 0

/-- A first moment lower bound on prime multiples. -/
def H2 : Prop :=
  ∀ (R : ℕ → ℕ),
    (∀ m : ℕ, R m = (((range (m + 1)) ×ˢ (range (m + 1))).filter
      (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 ^ 2 + pq.2 ^ 2 = m)).card) →
    ∀ w : ℕ, w ≠ 0 → (∀ p ∈ w.primeFactors, p % 4 = 1) →
    ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
      X < (∑ l ∈ (range X).filter (fun l => Nat.Prime l ∧ ¬ l ∣ 2*w),
        R (2*w*l)) * (Nat.log 2 X)^4

/-- Upper bound on ordered collisions at a prime multiple. -/
def H3 : Prop :=
  ∀ (R : ℕ → ℕ),
    (∀ m : ℕ, R m = (((range (m + 1)) ×ˢ (range (m + 1))).filter
      (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 ^ 2 + pq.2 ^ 2 = m)).card) →
    ∀ w : ℕ, w ≠ 0 → (∀ p ∈ w.primeFactors, p % 4 = 1) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
      (∑ l ∈ (range X).filter (fun l => Nat.Prime l ∧ ¬ l ∣ 2*w),
        R (2*w*l) * (R (2*w*l)-1)) * (Nat.log 2 X)^4 ≤ X

/-- Comparison restricted to the remaining split-prime products. -/
def H4 : Prop :=
  ∀ m : ℕ, 9 ≤ m.primeFactors.card →
    (¬ 4 ∣ m) → (∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) →
    IsA214723 m → m % 10 ≠ 0 →
    ∃ t : ℕ, t < m ∧ t.primeFactors.card = m.primeFactors.card ∧ IsA214723 t ∧ t % 10 = 0


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a215174.main := by
  intro small lo hi big
  constructor
  · intro n hn
    obtain ⟨_, hc⟩ := Nat.sInf_mem (witness lo hi hn)
    change (a n).primeFactors.card = n at hc
    by_contra! h
    rw [show a n = 0 by omega] at hc
    simp at hc
    omega
  · intro n hn
    obtain ⟨hm, hc⟩ := Nat.sInf_mem (witness lo hi (by omega : 1 ≤ n))
    change IsA214723 (a n) at hm
    change (a n).primeFactors.card = n at hc
    have hu : 3 ≤ (a n).primeFactors.card := by omega
    obtain ⟨h4,hp⟩ := splitFactors hm hu
    by_contra bad
    have he := if h : (a n).primeFactors.card ≤ 8 then small _ hu h h4 hp hm bad
      else big _ (by omega) h4 hp hm bad
    obtain ⟨t, hlt, ht, ht', _⟩ := he
    exact hlt.not_ge (Nat.sInf_le (s := {m : ℕ | IsA214723 m ∧ m.primeFactors.card = n})
      (m := t) ⟨ht', ht.trans hc⟩)

end OMA.R_oeis_a215174_R2
