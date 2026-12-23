import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R2

-- Reduction TwinPrimes.twin_primes.R2.H1.R2.H2.R1 of step TwinPrimes.twin_primes.R2.H1.R2.H2
-- Credit: @Falcury

/-
Upper linear sieve for the divisor penalty. We prove the combinatorial inequality
for *any* constraints at odd indices of a decreasing tuple. We then specialize
to the Rosser cube cut at level X^(3/5) including q in the modulus budget.
The two inputs concern different sums: a deterministic sieve mass and signed
progression discrepancies. No level of distribution is asserted here.
-/

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R2_H2_R1

open Filter Finset Real
open scoped Classical

/-- Inject the negative terms into the positive terms by toggling one point. -/
lemma sign_nonneg (F : Finset (Finset ℕ)) (m : ℕ)
    (ht : ∀ s ∈ F, ¬Even s.card →
      (if m ∈ s then s.erase m else insert m s) ∈ F) :
    0 ≤ ∑ s ∈ F, (-1 : ℝ)^s.card := by
  let T (s : Finset ℕ) := if m ∈ s then s.erase m else insert m s
  have inv : Function.Involutive T := by
    intro s
    by_cases h : m ∈ s
    · simp [T, h, insert_erase h]
    · simp [T, h]
  have hc : (F.filter fun s => ¬Even s.card).card ≤
      (F.filter fun s => Even s.card).card := by
    refine card_le_card_of_injOn T ?_ inv.injective.injOn
    intro s hs
    obtain ⟨hs,ho⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨ht s hs ho, ?_⟩
    rw [Nat.even_iff] at ho ⊢
    unfold T
    split
    · next h => have := card_erase_add_one h; omega
    · next h => rw [card_insert_of_notMem h]; omega
  rw [← sum_filter_add_sum_filter_not (s := F) (fun s => Even s.card)]
  have he : ∀ s ∈ F.filter (fun s => Even s.card), (-1:ℝ)^s.card = 1 :=
    fun s hs => by rw [neg_one_pow_eq_ite, if_pos (mem_filter.mp hs).2]
  have ho : ∀ s ∈ F.filter (fun s => ¬Even s.card), (-1:ℝ)^s.card = -1 :=
    fun s hs => by rw [neg_one_pow_eq_ite, if_neg (mem_filter.mp hs).2]
  rw [sum_congr rfl he, sum_congr rfl ho]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg, ← sub_eq_add_neg, sub_nonneg]
  exact_mod_cast hc

/-- A constraint at r sees only the primes larger than r. Thus the least
bad prime can always be added at an even index, or deleted if already present. -/
lemma upper_weight (P B : Finset ℕ) (W : ℕ → Finset ℕ → Prop) :
    let F := P.powerset.filter fun s =>
      ∀ r ∈ s, Even (s.filter (r < ·)).card → W r (s.filter (r < ·))
    (if ∀ r ∈ B, r ∉ P then (1:ℝ) else 0) ≤
      ∑ s ∈ F.filter (· ⊆ B), (-1:ℝ)^s.card := by
  intro F
  split
  · next h =>
      have he : F.filter (· ⊆ B) = {∅} := by
        ext s
        rw [mem_singleton]
        constructor
        · intro hs
          obtain ⟨hs,hb⟩ := mem_filter.mp hs
          have hp := mem_powerset.mp (mem_filter.mp hs).1
          exact eq_empty_iff_forall_notMem.mpr fun r hr => h r (hb hr) (hp hr)
        · rintro rfl
          simp [F]
      simp [he]
  · next h =>
      have hn : (P ∩ B).Nonempty := by
        push Not at h
        obtain ⟨r,hb,hp⟩ := h
        exact ⟨r, mem_inter.mpr ⟨hp,hb⟩⟩
      let m := (P ∩ B).min' hn
      have hm : m ∈ P ∩ B := min'_mem _ _
      obtain ⟨hp,hb⟩ := mem_inter.mp hm
      apply sign_nonneg _ m
      intro s hs ho
      obtain ⟨hs,hsb⟩ := mem_filter.mp hs
      obtain ⟨hs,hW⟩ := mem_filter.mp hs
      have hsp := mem_powerset.mp hs
      have lower (r) (hr : r ∈ s) : m ≤ r :=
        min'_le _ _ (mem_inter.mpr ⟨hsp hr,hsb hr⟩)
      split
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
          ((erase_subset _ _).trans hsp), ?_⟩, (erase_subset _ _).trans hsb⟩
        intro r hr
        have hrs := mem_of_mem_erase hr
        have le := lower r hrs
        have he : (s.erase m).filter (r < ·) = s.filter (r < ·) := by
          ext x
          simp only [mem_filter, mem_erase]
          grind
        rw [he]
        exact hW r hrs
      · next hms =>
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
            (insert_subset hp hsp), ?_⟩, insert_subset hb hsb⟩
          intro r hr
          rcases mem_insert.mp hr with rfl | hrs
          · have he : (insert m s).filter (m < ·) = s := by
              ext x
              simp only [mem_filter, mem_insert]
              grind
            rw [he]
            exact fun e => (ho e).elim
          · have le := lower r hrs
            have he : (insert m s).filter (r < ·) = s.filter (r < ·) := by
              ext x
              simp only [mem_filter, mem_insert]
              grind
            rw [he]
            exact hW r hrs

/-- Combine all local tests into one modulus without counting squares. -/
lemma progression (q p : ℕ) (s : Finset ℕ) (hp : q.Prime)
    (hq : q ∉ s) (hs : ∀ r ∈ s, Nat.Prime r) :
    q ∣ p+2 ∧ s ⊆ (p+2).primeFactorsList.toFinset ↔ q * (∏ r ∈ s, r) ∣ p+2 := by
  constructor
  · rintro ⟨hd,hb⟩
    have hsub : insert q s ⊆ (p+2).primeFactors := by
      intro r hr
      rw [Nat.mem_primeFactors]
      rcases mem_insert.mp hr with rfl | hr
      · exact ⟨hp,hd,by omega⟩
      · exact ⟨hs r hr,Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp (hb hr)),by omega⟩
    rw [← prod_insert hq (f := fun r : ℕ => r)]
    exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)
  · intro hd
    refine ⟨dvd_trans (dvd_mul_right _ _) hd, ?_⟩
    intro r hr
    rw [List.mem_toFinset, Nat.mem_primeFactorsList (by omega : p+2 ≠ 0)]
    exact ⟨hs r hr, dvd_trans (dvd_prod_of_mem (fun t => t) hr)
      (dvd_trans (dvd_mul_left _ _) hd)⟩

/-- Interchange the sieve and the prime sum, keeping every sign. -/
lemma sift (X Y q : ℕ) (hq : q.Prime) (hy : Y < q^10) (W : ℕ → Finset ℕ → Prop) :
    let P := (range (X+3)).filter fun r => r.Prime ∧ r^10 ≤ Y
    let F := P.powerset.filter fun s =>
      ∀ r ∈ s, Even (s.filter (r < ·)).card → W r (s.filter (r < ·))
    let rough := (Icc 32 X).filter fun p =>
      p.Prime ∧ ∀ r ∈ (p+2).primeFactorsList, Y < r^10
    ((rough.filter fun p => q ∣ p+2).card : ℝ) ≤
      ∑ s ∈ F, (-1:ℝ)^s.card *
        (((Icc 32 X).filter fun p => p.Prime ∧ q * (∏ r ∈ s, r) ∣ p+2).card : ℝ) := by
  intro P F rough
  let A := (Icc 32 X).filter fun p => p.Prime ∧ q ∣ p+2
  let B (p : ℕ) := (p+2).primeFactorsList.toFinset
  have he : (rough.filter fun p => q ∣ p+2) =
      A.filter fun p => ∀ r ∈ B p, r ∉ P := by
    ext p
    simp only [rough, A, mem_filter]
    constructor
    · rintro ⟨⟨hi,hp,ha⟩,hd⟩
      exact ⟨⟨hi,hp,hd⟩,fun r hr h => (ha r (List.mem_toFinset.mp hr)).not_ge
        (mem_filter.mp h).2.2⟩
    · rintro ⟨⟨hi,hp,hd⟩,ha⟩
      refine ⟨⟨hi,hp,?_⟩,hd⟩
      intro r hr
      have hpx := (mem_Icc.mp hi).2
      have hrp := Nat.prime_of_mem_primeFactorsList hr
      have hle := Nat.le_of_dvd (by omega : 0 < p+2) (Nat.dvd_of_mem_primeFactorsList hr)
      exact lt_of_not_ge fun hh => ha r (List.mem_toFinset.mpr hr)
        (mem_filter.mpr ⟨mem_range.mpr (by omega),hrp,hh⟩)
  rw [he, ← sum_boole]
  refine (sum_le_sum fun p (_ : p ∈ A) => upper_weight P (B p) W).trans ?_
  change (∑ p ∈ A, ∑ s ∈ F.filter (· ⊆ B p), (-1:ℝ)^s.card) ≤ _
  simp_rw [sum_filter]
  rw [sum_comm]
  apply le_of_eq
  refine sum_congr rfl fun s hs => ?_
  have hsub : s ⊆ P := mem_powerset.mp (mem_filter.mp hs).1
  have hn : q ∉ s := fun h => hy.not_ge (mem_filter.mp (hsub h)).2.2
  have hpr (r) (hr : r ∈ s) := (mem_filter.mp (hsub hr)).2.1
  have hc : ((Icc 32 X).filter fun p => p.Prime ∧ q * (∏ r ∈ s, r) ∣ p+2) =
      A.filter fun p => s ⊆ B p := by
    ext p
    simp only [A, B, mem_filter, ← progression q p s hq hn hpr, and_assoc]
  rw [hc, ← sum_boole, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hh : s ⊆ B p
  · rw [if_pos hh, if_pos hh, mul_one]
  · rw [if_neg hh, if_neg hh, mul_zero]

/-- The expected mass uses zero for even moduli since p ≥ 32. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y : ℕ := ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊
    let small := (range (X+3)).filter fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X^2
    let P := (range (X+3)).filter fun r => r.Prime ∧ r^10 ≤ Y
    let W (q r : ℕ) (u : Finset ℕ) := (q * (∏ t ∈ u, t) * r^3)^5 ≤ X^3
    let F (q : ℕ) := P.powerset.filter fun s =>
      ∀ r ∈ s, Even (s.filter (r < ·)).card → W q r (s.filter (r < ·))
    let M (q : ℕ) (s : Finset ℕ) : ℝ :=
      let d := q * (∏ r ∈ s, r)
      if 2 ∣ d then 0 else (Nat.primeCounting X : ℝ) / (Nat.totient d : ℝ)
    (∑ q ∈ small, ∑ s ∈ F q, (-1:ℝ)^s.card * M q s) ≤
      (58/5)*((X:ℝ)/(log (X:ℝ))^2)

/-- Signed distribution error. Each inner count is a single progression:
q and the distinct primes in s all divide p+2, and q cannot occur in s. -/
def H2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y : ℕ := ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊
    let small := (range (X+3)).filter fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X^2
    let P := (range (X+3)).filter fun r => r.Prime ∧ r^10 ≤ Y
    let W (q r : ℕ) (u : Finset ℕ) := (q * (∏ t ∈ u, t) * r^3)^5 ≤ X^3
    let F (q : ℕ) := P.powerset.filter fun s =>
      ∀ r ∈ s, Even (s.filter (r < ·)).card → W q r (s.filter (r < ·))
    let M (q : ℕ) (s : Finset ℕ) : ℝ :=
      let d := q * (∏ r ∈ s, r)
      if 2 ∣ d then 0 else (Nat.primeCounting X : ℝ) / (Nat.totient d : ℝ)
    let C (q : ℕ) (s : Finset ℕ) : ℝ :=
      ((Icc 32 X).filter fun p => p.Prime ∧ q * (∏ r ∈ s, r) ∣ p+2).card
    (∑ q ∈ small, ∑ s ∈ F q, (-1:ℝ)^s.card * (C q s - M q s)) ≤
      (1/10)*((X:ℝ)/(log (X:ℝ))^2)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R2.H2 := by
  intro hm hd
  filter_upwards [hm, hd] with X hM hD
  let Y : ℕ := ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊
  let small := (range (X+3)).filter fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X^2
  let P := (range (X+3)).filter fun r => r.Prime ∧ r^10 ≤ Y
  let W (q r : ℕ) (u : Finset ℕ) := (q * (∏ t ∈ u, t) * r^3)^5 ≤ X^3
  let F (q : ℕ) := P.powerset.filter fun s =>
      ∀ r ∈ s, Even (s.filter (r < ·)).card → W q r (s.filter (r < ·))
  let M (q : ℕ) (s : Finset ℕ) : ℝ :=
      let d := q * (∏ r ∈ s, r)
      if 2 ∣ d then 0 else (Nat.primeCounting X : ℝ) / (Nat.totient d : ℝ)
  let C (q : ℕ) (s : Finset ℕ) : ℝ :=
    ((Icc 32 X).filter fun p => p.Prime ∧ q * (∏ r ∈ s, r) ∣ p+2).card
  let R := (X:ℝ)/(log (X:ℝ))^2
  change (∑ q ∈ small, ∑ s ∈ F q, (-1:ℝ)^s.card * M q s) ≤ (58/5)*R at hM
  change (∑ q ∈ small, ∑ s ∈ F q, (-1:ℝ)^s.card * (C q s - M q s)) ≤ (1/10)*R at hD
  simp_rw [mul_sub, sum_sub_distrib] at hD
  let rough := (Icc 32 X).filter fun p =>
    p.Prime ∧ ∀ r ∈ (p+2).primeFactorsList, Y < r^10
  change ((∑ q ∈ small, (rough.filter fun p => q ∣ p+2).card : ℕ) : ℝ) ≤ (117/10)*R
  rw [Nat.cast_sum]
  have h : (∑ q ∈ small, ∑ s ∈ F q, (-1:ℝ)^s.card * C q s) ≤ (117/10)*R := by
    linarith only [hM,hD]
  refine le_trans (sum_le_sum ?_) h
  intro q hq
  obtain ⟨_,hp,hy,_⟩ := mem_filter.mp hq
  refine (sift X Y q hp hy (W q)).trans (le_of_eq ?_)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext s
  simp only [F, P, mem_filter]

end OMA.R_TwinPrimes_twin_primes_R2_H1_R2_H2_R1

