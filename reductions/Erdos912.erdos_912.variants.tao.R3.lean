import FormalConjectures.ErdosProblems.«912»

/-! A reduction of the Tao variant of Erdős 912 using actual and model prime occupancy.
The exact factorial-to-quotient identity is due to Heyman and Miraj (arXiv:2309.16072, §3).
The model expectation is the finite Cramér product of Gabdullin and Iudelevich
(arXiv:2609.25341, §3.2). -/

open Finset
open scoped Nat Asymptotics
open Filter Asymptotics

namespace OMA.R_Erdos912_erdos_912_variants_tao_R3

private theorem valuation_eq_div_of_lt_sq (n p : ℕ) (hp : p.Prime) (hn : n < p ^ 2) :
    (n !).factorization p = n / p := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [Nat.factorization_factorial hp ((Nat.log_lt_iff_lt_pow hp.one_lt hn0).2 hn)]
  rw [show Finset.Ico (1 : ℕ) 2 = {1} from Nat.Ico_succ_singleton 1]
  simp

private theorem valuation_lt_of_div_lt {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hd : n / q < n / p) :
    (n !).factorization q < (n !).factorization p := by
  let b := max (Nat.log p n) (Nat.log q n) + 2
  have hbp : Nat.log p n < b := by dsimp [b]; omega
  have hbq : Nat.log q n < b := by dsimp [b]; omega
  rw [Nat.factorization_factorial hq hbq, Nat.factorization_factorial hp hbp]
  apply Finset.sum_lt_sum
  · exact fun i _ => Nat.div_le_div_left (Nat.pow_le_pow_left hpq.le i) (pow_pos hp.pos _)
  · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [b]; omega⟩, by simpa using hd⟩

private theorem collision_ordered {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (n !).factorization p = (n !).factorization q ↔ n / p = n / q := by
  constructor
  · intro h
    by_contra hne
    have hlt := lt_of_le_of_ne (Nat.div_le_div_left hpq.le hp.pos : n / q ≤ n / p) (Ne.symm hne)
    exact (valuation_lt_of_div_lt hp hq hpq hlt).ne h.symm
  · intro he
    -- If p² ≤ n, multiplying the shared quotient by q ≥ p + 1 overshoots n.
    have hsq : n < p ^ 2 := by
      by_contra! hge
      have hpk : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [sq] using hge)
      have h₁ := Nat.div_mul_le_self n q
      rw [← he] at h₁
      have h₂ : n < (n / p + 1) * p := (Nat.div_lt_iff_lt_mul hp.pos).1 (Nat.lt_succ_self _)
      have h₃ := Nat.mul_le_mul_left (n / p) hpq
      nlinarith only [hpk, h₁, h₂, h₃]
    rw [valuation_eq_div_of_lt_sq n p hp hsq,
        valuation_eq_div_of_lt_sq n q hq (hsq.trans_le (Nat.pow_le_pow_left hpq.le 2)), he]

private theorem collision {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (n !).factorization p = (n !).factorization q ↔ n / p = n / q := by
  rcases lt_trichotomy p q with h | rfl | h
  · exact collision_ordered hp hq h
  · simp
  · simpa only [eq_comm] using (collision_ordered hq hp h (n := n))

/-- Functions with identical equality classes on a finite set have equally many image values. -/
private theorem image_card_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (s.image f).card = (s.image g).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y :=
      fun x hx y hy => hf x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have he : f a ∈ s.image f ↔ g a ∈ s.image g := by
      simp only [mem_image]
      constructor <;> rintro ⟨x, hx, h⟩
      · exact ⟨x, hx, (hf x (mem_insert_of_mem hx) a (mem_insert_self ..)).1 h⟩
      · exact ⟨x, hx, (hf x (mem_insert_of_mem hx) a (mem_insert_self ..)).2 h⟩
    by_cases h : f a ∈ s.image f
    · simpa [image_insert, h, he.mp h] using ih hs
    · simp [image_insert, h, mt he.mpr h, ih hs]

theorem h_eq_quotient_count (n : ℕ) :
    Erdos912.h n = ((Nat.primesLE n).image (fun p => n / p)).card := by
  classical
  have hs : (n !).factorization.support = Nat.primesLE n := by
    ext p
    simp only [Nat.support_factorization, Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero n),
      Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2, h.1⟩, fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1⟩⟩
  have hr : (n !).factorization.frange = (Nat.primesLE n).image (n !).factorization := by
    ext e
    simp only [Finsupp.frange, mem_image, hs]
  rw [Erdos912.h, hr]
  exact image_card_congr _ _ _ fun _ hp _ hq =>
    collision (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2

theorem mem_quotient_image_iff (n k : ℕ) (hk : 0 < k) :
    k ∈ (Nat.primesLE n).image (fun p => n / p) ↔
      ((Finset.Ioc (n / (k + 1)) (n / k)).filter Nat.Prime).Nonempty := by
  simp only [mem_image, Nat.mem_primesLE, Finset.Nonempty, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨p, ⟨_, hp⟩, h⟩
    refine ⟨p, ⟨?_, ?_⟩, hp⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1), Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul hp.pos).1 (by omega)
    · rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).1 (by omega)
  · rintro ⟨p, ⟨h₁, h₂⟩, hp⟩
    have h₃ : k ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hk).1 h₂)
    have h₄ : n / p < k + 1 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).1 h₁)
    exact ⟨p, ⟨h₂.trans (Nat.div_le_self ..), hp⟩, by omega⟩

theorem h_eq_occupied_bins (n : ℕ) :
    Erdos912.h n = ((Finset.Icc 1 n).filter (fun k =>
      ((Finset.Ioc (n / (k + 1)) (n / k)).filter Nat.Prime).Nonempty)).card := by
  rw [h_eq_quotient_count]
  congr 1
  ext k
  rw [mem_filter, mem_Icc]
  constructor
  · intro hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    have hkpos : 0 < n / p := Nat.div_pos (Nat.mem_primesLE.mp hp).1 (Nat.mem_primesLE.mp hp).2.pos
    exact ⟨⟨hkpos, Nat.div_le_self ..⟩, (mem_quotient_image_iff _ _ hkpos).mp hk⟩
  · rintro ⟨⟨hk, _⟩, hb⟩
    exact (mem_quotient_image_iff _ _ hk).mpr hb

/-- On the longer reciprocal intervals, control the total signed difference between prime
occupancy and the probability of occupancy in the independent Cramér model. -/
def H1 : Prop :=
  (fun n : ℕ =>
    ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ^ 2 * Real.log n ≤ n),
      ((if ((Ioc (n / (k + 1)) (n / k)).filter Nat.Prime).Nonempty then (1 : ℝ) else 0) -
        (1 - ∏ m ∈ Icc (max 3 (n / (k + 1) + 1)) (n / k), (1 - (Real.log (m : ℝ))⁻¹))))
    =o[atTop] (fun n : ℕ => ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ))

/-- The corresponding signed discrepancy on the shorter intervals. -/
def H2 : Prop :=
  (fun n : ℕ =>
    ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => ¬ ((k : ℝ) ^ 2 * Real.log n ≤ n)),
      ((if ((Ioc (n / (k + 1)) (n / k)).filter Nat.Prime).Nonempty then (1 : ℝ) else 0) -
        (1 - ∏ m ∈ Icc (max 3 (n / (k + 1) + 1)) (n / k), (1 - (Real.log (m : ℝ))⁻¹))))
    =o[atTop] (fun n : ℕ => ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ))

/-- The deterministic sum of the model hit probabilities, whose leading term is obtained
in Gabdullin and Iudelevich, §3.2. -/
def H3 : Prop :=
  (fun n : ℕ => ∑ k ∈ Icc 1 n,
    (1 - ∏ m ∈ Icc (max 3 (n / (k + 1) + 1)) (n / k), (1 - (Real.log (m : ℝ))⁻¹)))
    ~[atTop] (fun n : ℕ => Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ))

theorem main : H1 → H2 → H3 → type_of% @Erdos912.erdos_912.variants.tao := by
  intro hlong hshort hmodel
  let scale : ℕ → ℝ := (fun n : ℕ => ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ))
  let hit (n k : ℕ) : ℝ :=
    (if ((Ioc (n / (k + 1)) (n / k)).filter Nat.Prime).Nonempty then (1 : ℝ) else 0)
  let model (n k : ℕ) : ℝ :=
    (1 - ∏ m ∈ Icc (max 3 (n / (k + 1) + 1)) (n / k), (1 - (Real.log (m : ℝ))⁻¹))
  let long (n k : ℕ) := (k : ℝ) ^ 2 * Real.log n ≤ n
  let total (n : ℕ) := ∑ k ∈ Icc 1 n, model n k
  let discrepancy (n : ℕ) := ∑ k ∈ Icc 1 n, (hit n k - model n k)
  change (fun n => ∑ k ∈ (Icc 1 n).filter (long n), (hit n k - model n k)) =o[atTop] scale at hlong
  change (fun n => ∑ k ∈ (Icc 1 n).filter (fun k => ¬ long n k),
    (hit n k - model n k)) =o[atTop] scale at hshort
  change total ~[atTop] (fun n => Real.sqrt (2 * Real.pi) * scale n) at hmodel
  have herr : discrepancy =o[atTop] scale := by
    apply (hlong.add hshort).congr' _ (Filter.EventuallyEq.rfl)
    apply Filter.Eventually.of_forall
    intro n
    exact Finset.sum_filter_add_sum_filter_not (Icc 1 n) (long n) _
  have hcount : (fun n => (Erdos912.h n : ℝ)) = total + discrepancy := by
    funext n
    rw [Pi.add_apply, h_eq_occupied_bins, Finset.natCast_card_filter]
    change (∑ k ∈ Icc 1 n, hit n k) =
      (∑ k ∈ Icc 1 n, model n k) + ∑ k ∈ Icc 1 n, (hit n k - model n k)
    calc
      _ = (∑ k ∈ Icc 1 n, model n k) +
          ((∑ k ∈ Icc 1 n, hit n k) - ∑ k ∈ Icc 1 n, model n k) := by abel
      _ = _ := by
        apply congrArg ((∑ k ∈ Icc 1 n, model n k) + ·)
        symm
        apply Finset.sum_sub_distrib
  change (fun n => (Erdos912.h n : ℝ)) ~[atTop] (fun n => Real.sqrt (2 * Real.pi) * scale n)
  rw [hcount]
  exact hmodel.add_isLittleO (herr.const_mul_right (by positivity : Real.sqrt (2 * Real.pi) ≠ 0))

end OMA.R_Erdos912_erdos_912_variants_tao_R3
