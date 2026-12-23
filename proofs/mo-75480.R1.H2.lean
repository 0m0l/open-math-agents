import OMAReductions.R_mo_75480_R1
import Mathlib

-- Vendored copy of the merged root proof proofs/mo-75480.lean (main), for the step
-- R1.H2 of the merged reduction reductions/mo-75480.R1.lean. The root's own final
-- declaration is renamed mo75480_root_main below; the step's solution follows it.
-- Not compile-verified here (server queue).

/-!
# MO 75480. Range of the least witness function

Credit: @FahadSirafy (AI-assisted proof using ChatGPT).
Statement: https://mathoverflow.net/questions/75480
Project: https://lefttosolve.com/p/mo-75480

The proof builds two families of primes with specified Frobenius action.
The strong test agrees at all smaller bases and disagrees at the chosen
base. Subset products enforce the divisibility of N - 1 by p - 1.
The required prime counts are proved below using weighted ideal sums,
a finite sieve, and lattice counts in fundamental cones.

Reading guide, starting from the final theorem:
* Mixed.least_witness and MixedCone.geometry_of_density
* Mixed.of_geometry and Mixed.of_geometry_coefficients
* Mixed.smooth_supply and Mixed.of_coefficient_supply
* Mixed.trace_of_ideal and Mixed.of_trace_distribution
* Mixed.of_distribution, MixedKummer.realize_both and Mixed.from_prime_supply

The analytic argument is inspired by Carmichael Meets Chebotarev by Banks,
Güloğlu and Yeager, and There are infinitely many Carmichael numbers by
Alford, Granville and Pomerance.
-/

/-! ## Scherk -/

namespace MixedScherk

open scoped Pointwise

variable {G : Type*} [CommGroup G]

/-- Scherk–Kemperman for a uniquely represented identity. -/
theorem scherk [DecidableEq G] (A B : Finset G) (ha : 1 ∈ A) (hb : 1 ∈ B)
    (hu : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases hex : ∃ e ∈ A, ∃ b ∈ B, e * b ∉ A
    · obtain ⟨e, he, b, hB, hbad⟩ := hex
      let D := B.image (e * ·)
      let A' := A ∪ D
      let B' := B.filter (fun y => e * y ∈ A)
      have hsub : B' ⊂ B :=
        ⟨Finset.filter_subset _ _, fun h => hbad (Finset.mem_filter.mp (h hB)).2⟩
      have ha' : 1 ∈ A' := Finset.mem_union_left _ ha
      have hb' : 1 ∈ B' := Finset.mem_filter.mpr ⟨hb, by simpa using he⟩
      have hi : B'.image (e * ·) = A ∩ D := by
        ext z
        rw [Finset.mem_image, Finset.mem_inter, show D = B.image (e * ·) from rfl,
          Finset.mem_image]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨htB, het⟩ := Finset.mem_filter.mp ht
          exact ⟨het, t, htB, rfl⟩
        · rintro ⟨hz, t, ht, rfl⟩
          exact ⟨t, Finset.mem_filter.mpr ⟨ht, hz⟩, rfl⟩
      have hcard : A'.card + B'.card = A.card + B.card := by
        have h := Finset.card_union_add_card_inter A D
        rw [← hi, Finset.card_image_of_injective _ (mul_right_injective e)] at h
        unfold D at h
        rw [Finset.card_image_of_injective _ (mul_right_injective e)] at h
        exact h
      have hprod : A' * B' ⊆ A * B := by
        apply Finset.mul_subset_iff.mpr
        intro x hx y hy
        obtain ⟨hyB, hey⟩ := Finset.mem_filter.mp hy
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mul_mem_mul hx hyB
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          rw [mul_right_comm]
          exact Finset.mul_mem_mul hey ht
      have hu' : ∀ x ∈ A', ∀ y ∈ B', x * y = 1 → x = 1 ∧ y = 1 := by
        intro x hx y hy hxy
        obtain ⟨hyB, hey⟩ := Finset.mem_filter.mp hy
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hu x hx y hyB hxy
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          rw [mul_right_comm] at hxy
          obtain ⟨hey1, ht1⟩ := hu _ hey t ht hxy
          obtain ⟨he1, hy1⟩ := hu e he y hyB hey1
          simp [he1, ht1, hy1]
      rw [← hcard]
      exact (ih B' hsub A' ha' hb' hu').trans (Nat.add_le_add_right (Finset.card_le_card hprod) 1)
    · push Not at hex
      have hone : B ⊆ {1} := by
        intro b hb'
        have hsub : A.image (· * b) ⊆ A := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          exact hex t ht b hb'
        have heq := Finset.eq_of_subset_of_card_le hsub
          (Finset.card_image_of_injective A (mul_left_injective b)).ge
        obtain ⟨t, ht, ht1⟩ := Finset.mem_image.mp (heq.symm ▸ ha : 1 ∈ A.image (· * b))
        exact Finset.mem_singleton.mpr (hu t ht b hb' ht1).2
      have hB := Finset.card_le_card hone
      rw [Finset.card_singleton] at hB
      exact Nat.add_le_add (Finset.card_le_card_mul_right ⟨1, hb⟩) hB

/-- If a nonempty product equal to one is impossible, the number of
available products grows by at least the size of each successive block. -/
private theorem growth (L : List (Finset G)) (h : ℕ) (hs : ∀ B ∈ L, h ≤ B.card)
    (hn : ∀ (M : List (Finset G)) (xs : List G), M.Sublist L →
      List.Forall₂ (fun x B => x ∈ B) xs M → xs ≠ [] → xs.prod ≠ 1) :
    ∃ A : Finset G, 1 ∈ A ∧ L.length * h + 1 ≤ A.card ∧
      ∀ a ∈ A, ∃ (M : List (Finset G)) (xs : List G), M.Sublist L ∧
        List.Forall₂ (fun x B => x ∈ B) xs M ∧ xs.prod = a := by
  classical
  induction L with
  | nil =>
    refine ⟨{1}, by simp, by simp, ?_⟩
    intro a ha
    exact ⟨[], [], .slnil, .nil, (Finset.mem_singleton.mp ha).symm⟩
  | cons B L ih =>
    obtain ⟨A, ha, hsize, hrep⟩ := ih (fun C hC => hs C (List.mem_cons_of_mem B hC))
      (fun M xs hM hx => hn M xs (.cons B hM) hx)
    have havoid : ∀ b ∈ B, ∀ a ∈ A, b * a ≠ 1 := by
      intro b hb a ha' hba
      obtain ⟨M, xs, hM, hx, rfl⟩ := hrep a ha'
      exact hn (B :: M) (b :: xs) (.cons_cons B hM) (.cons hb hx)
        (List.cons_ne_nil _ _) (by simpa only [List.prod_cons] using hba)
    have hB : 1 ∉ B := fun h1 => havoid 1 h1 1 ha (one_mul _)
    have hsk := scherk (insert 1 B) A (Finset.mem_insert_self _ _) ha (by
      intro b hb a ha' hba
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact ⟨rfl, by simpa using hba⟩
      · exact (havoid b hb' a ha' hba).elim)
    refine ⟨insert 1 B * A, ?_, ?_, ?_⟩
    · exact Finset.mem_mul.mpr ⟨1, Finset.mem_insert_self _ _, 1, ha, one_mul _⟩
    · rw [Finset.card_insert_of_notMem hB] at hsk
      rw [List.length_cons, Nat.succ_mul]
      have := hs B List.mem_cons_self
      omega
    · intro a ha'
      obtain ⟨b, hb, y, hy, rfl⟩ := Finset.mem_mul.mp ha'
      obtain ⟨M, xs, hM, hx, rfl⟩ := hrep y hy
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact ⟨M, xs, .cons B hM, hx, (one_mul _).symm⟩
      · exact ⟨B :: M, b :: xs, .cons_cons B hM, .cons hb' hx, List.prod_cons⟩

/-- A nonempty subsequence of blocks admits a choice of one element per
selected block with product one. -/
theorem blocksStrong [Fintype G] (L : List (Finset G)) (h : ℕ) (hs : ∀ B ∈ L, h ≤ B.card)
    (hlen : Fintype.card G ≤ L.length * h) :
    ∃ (M : List (Finset G)) (xs : List G), M.Sublist L ∧
      List.Forall₂ (fun x B => x ∈ B) xs M ∧ xs ≠ [] ∧ xs.prod = 1 := by
  by_contra! hn
  obtain ⟨A, _, hg, _⟩ := growth L h hs hn
  exact (Nat.not_succ_le_self _) (hg.trans ((Finset.card_le_univ A).trans hlen))

theorem blocks [Fintype G] (L : List (Finset G)) (h : ℕ) (hs : ∀ B ∈ L, h ≤ B.card)
    (hlen : Fintype.card G ≤ L.length * (h - 1)) :
    ∃ (M : List (Finset G)) (xs : List G), M.Sublist L ∧
      List.Forall₂ (fun x B => x ∈ B) xs M ∧ xs ≠ [] ∧ xs.prod = 1 :=
  blocksStrong L h hs (hlen.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end MixedScherk

/-! ## SelectCollisions -/

/-! Finite selection estimates for mixing two conjugacy classes. -/

namespace MixedCollision
open Finset

/-- Number of ordered pairs that give the same residue. -/
def energy (S : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ S, if b % k = a % k then 1 else 0

def width (S : Finset ℕ) (k : ℕ) : ℕ := (S.image (· % k)).card

theorem energy_bound (S : Finset ℕ) (k : ℕ) :
    S.card ^ 2 ≤ width S k * energy S k := by
  let f := fun n : ℕ => n % k
  let g := fun y => (S.filter fun x => f x = y).card
  have he : energy S k = ∑ y ∈ S.image f, g y ^ 2 := by
    have hs := Finset.sum_fiberwise_of_maps_to' (s := S) (t := S.image f) (g := f)
      (fun _ hx => mem_image_of_mem _ hx) g
    calc
      energy S k = ∑ i ∈ S, g (f i) := by
        unfold energy
        apply sum_congr rfl
        intro i _
        rw [sum_boole, Nat.cast_id]
      _ = _ := by
        rw [← hs]
        apply sum_congr rfl
        intro y _
        rw [sum_const, smul_eq_mul, sq]
  have hc : S.card = ∑ y ∈ S.image f, g y := card_eq_sum_card_image f S
  rw [he, hc]
  simpa only [width, f, Nat.cast_id] using (sq_sum_le_card_mul_sum_sq (s := S.image f) (f := g))

/-- Only divisors in the candidate set of moduli can contribute a collision. -/
def SmallDifferences (S : Finset ℕ) (D : ℕ) (K : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → (K.filter fun k => k ∣ b - a).card ≤ D

theorem sum_energy {S K : Finset ℕ} {D : ℕ} (h : SmallDifferences S D K) :
    ∑ k ∈ K, energy S k ≤ S.card * K.card + S.card ^ 2 * D := by
  have aux (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) :
      (∑ k ∈ K, if b % k = a % k then 1 else 0 : ℕ) ≤
        (if a = b then K.card else 0) + D := by
    rw [sum_boole, Nat.cast_id]
    rcases lt_trichotomy a b with hl|he|hg
    · apply le_trans _ (Nat.le_add_left D _)
      refine (card_le_card ?_).trans (h a ha b hb hl)
      intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (Nat.modEq_iff_dvd' hl.le).mp
        (Eq.symm (mem_filter.mp hk).2)⟩
    · subst b
      simp
    · apply le_trans _ (Nat.le_add_left D _)
      refine (card_le_card ?_).trans (h b hb a ha hg)
      intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (Nat.modEq_iff_dvd' hg.le).mp
        (mem_filter.mp hk).2⟩
  unfold energy
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((if a = b then K.card else 0) + D) := by
      apply sum_le_sum
      intro a ha
      rw [sum_comm]
      exact sum_le_sum fun b hb => aux a b ha hb
    _ = _ := by
      simp only [sum_add_distrib, sum_const, smul_eq_mul]
      have hs : (∑ a ∈ S, ∑ b ∈ S, if a = b then K.card else 0) = S.card * K.card := by
        rw [← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro a ha
        simp [ha]
      rw [hs]
      ring


/-- A modulus that supports fewer than h distinct residues has large energy. -/
theorem few_bad {S K : Finset ℕ} {D : ℕ} (h : ℕ)
    (hS : 0 < S.card) (hK : K.card ≤ S.card) (hd : SmallDifferences S D K) :
    (K.filter fun k => width S k < h).card ≤ h * (1 + D) := by
  let T := K.filter fun k => width S k < h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card ^ 2 by positivity)
  calc
    T.card * S.card ^ 2 = ∑ _k ∈ T, S.card ^ 2 := by simp
    _ ≤ ∑ k ∈ T, h * energy S k := by
      refine sum_le_sum fun k hk => (energy_bound S k).trans ?_
      exact Nat.mul_le_mul_right _ (mem_filter.mp hk).2.le
    _ ≤ h * ∑ k ∈ K, energy S k := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    _ ≤ h * (S.card * S.card + S.card ^ 2 * D) := by
      apply Nat.mul_le_mul_left
      exact (sum_energy (K := K) hd).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hK) _)
    _ = _ := by ring

/-- Each member of a family is a set of distinct integer products. -/
def losses {r : ℕ} (A : Fin r → Finset ℕ) (h k : ℕ) : ℕ :=
  ∑ i, if width (A i) k < h then 1 else 0

theorem loss_bound {r D : ℕ} {K : Finset ℕ} {A : Fin r → Finset ℕ} (h : ℕ)
    (hA : ∀ i, 0 < (A i).card ∧ K.card ≤ (A i).card ∧ SmallDifferences (A i) D K) :
    ∑ k ∈ K, losses A h k ≤ r * (h * (1 + D)) := by
  unfold losses
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin r, h * (1 + D) := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_boole, Nat.cast_id]
      exact few_bad h (hA i).1 (hA i).2.1 (hA i).2.2
    _ = _ := by simp

/-- At most twice the single-block bound fail on half the blocks. -/
theorem few_bad_moduli {r D : ℕ} {K : Finset ℕ} {A : Fin r → Finset ℕ}
    (hr : 0 < r) (h : ℕ)
    (hA : ∀ i, 0 < (A i).card ∧ K.card ≤ (A i).card ∧ SmallDifferences (A i) D K) :
    (K.filter fun k => r ≤ 2 * losses A h k).card ≤ 2 * (h * (1 + D)) := by
  let T := K.filter fun k => r ≤ 2 * losses A h k
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    T.card * r = ∑ _k ∈ T, r := by simp
    _ ≤ ∑ k ∈ T, 2 * losses A h k := sum_le_sum fun _ hk => (mem_filter.mp hk).2
    _ ≤ 2 * ∑ k ∈ K, losses A h k := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    _ ≤ 2 * (r * (h * (1 + D))) := Nat.mul_le_mul_left _ (loss_bound h hA)
    _ = _ := by ring


/-- Pick both multipliers at once. Each side has a strict majority of usable
blocks modulo the multiplier from the other side. -/
theorem compatible_pair {r D h₁ h₂ : ℕ} (hr : 0 < r)
    {K L : Finset ℕ} (A B : ℕ → Fin r → Finset ℕ)
    (hK : 4 * (h₁ * (1 + D)) < K.card) (hL : 4 * (h₂ * (1 + D)) < L.card)
    (hA : ∀ k ∈ K, ∀ i, 0 < (A k i).card ∧ L.card ≤ (A k i).card ∧
      SmallDifferences (A k i) D L)
    (hB : ∀ l ∈ L, ∀ i, 0 < (B l i).card ∧ K.card ≤ (B l i).card ∧
      SmallDifferences (B l i) D K) :
    ∃ k ∈ K, ∃ l ∈ L, 2 * losses (A k) h₂ l < r ∧ 2 * losses (B l) h₁ k < r := by
  let c₁ := 2 * (h₁ * (1 + D))
  let c₂ := 2 * (h₂ * (1 + D))
  let u := fun k l => if r ≤ 2 * losses (A k) h₂ l then 1 else 0
  let v := fun k l => if r ≤ 2 * losses (B l) h₁ k then 1 else 0
  have hu : ∑ k ∈ K, ∑ l ∈ L, u k l ≤ K.card * c₂ := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun k hk => ?_
    unfold u
    rw [sum_boole, Nat.cast_id]
    exact few_bad_moduli hr h₂ (hA k hk)
  have hv : ∑ k ∈ K, ∑ l ∈ L, v k l ≤ L.card * c₁ := by
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun l hl => ?_
    unfold v
    rw [sum_boole, Nat.cast_id]
    exact few_bad_moduli hr h₁ (hB l hl)
  by_contra! hnot
  have hkl : K.card * L.card ≤ K.card * c₂ + L.card * c₁ := by
    refine le_trans ?_ (Nat.add_le_add hu hv)
    rw [← sum_add_distrib]
    calc
      K.card * L.card = ∑ _k ∈ K, ∑ _l ∈ L, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro l hl
        have hh := hnot k hk l hl
        dsimp [u, v]
        split_ifs <;> omega
  have hrow := Nat.mul_lt_mul_of_pos_left (show 2 * c₂ < L.card by unfold c₂; omega)
    (show 0 < K.card by omega)
  have hcol := Nat.mul_lt_mul_of_pos_left (show 2 * c₁ < K.card by unfold c₁; omega)
    (show 0 < L.card by omega)
  nlinarith only [hrow, hcol, hkl]

end MixedCollision

/-! ## Davenport -/

/-!
A binary-logarithm Davenport bound by greedy deletion of characters.
The character method is classical. See P. Rath, K. Srilakshmi and R. Thangadurai,
*On Davenport's Constant*, §2, Lemma 1 and Theorem 1. We work directly with
weighted orthogonality over the complex numbers, without using the group algebra.
-/

namespace MixedDavenport

variable {G : Type*} [CommGroup G]

private abbrev Dual (G : Type*) [CommGroup G] := AddChar (Additive G) ℂ

/-- Some value of evaluation removes at least a fraction 1/e of a set of characters. -/
private theorem stepSize (s : Finset (Dual G)) (g : G) (e : ℕ) (he : 0 < e) (hg : g ^ e = 1) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ t : Finset (Dual G),
      (∀ χ ∈ s, χ (Additive.ofMul g) ≠ a → χ ∈ t) ∧
      (1 + 1 / (e : ℚ)) * t.card ≤ (s.card : ℚ) := by
  classical
  let u := Polynomial.nthRootsFinset e (1 : ℂ)
  let v (χ : Dual G) := χ (Additive.ofMul g)
  have hv : ∀ χ ∈ s, v χ ∈ u := by
    intro χ _
    apply (Polynomial.mem_nthRootsFinset he 1).mpr
    unfold v
    rw [← AddChar.map_nsmul_eq_pow, ← ofMul_pow, hg, ofMul_one,
      AddChar.map_zero_eq_one]
  have hu : u.card = e :=
    (Complex.isPrimitiveRoot_exp e he.ne').card_nthRootsFinset
  have hpos : (0 : ℚ) < e := by exact_mod_cast he
  have havg : u.card • ((s.card : ℚ) / e) ≤ (s.card : ℚ) := by
    rw [hu, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  obtain ⟨a, ha, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hv
    ⟨1, Polynomial.one_mem_nthRootsFinset he⟩ havg
  refine ⟨a, Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero ha,
    s.filter (fun χ => v χ ≠ a), fun χ hχ hne => Finset.mem_filter.mpr ⟨hχ, hne⟩, ?_⟩
  have ht : ((s.filter (fun χ => v χ = a)).card : ℚ) +
      (s.filter (fun χ => v χ ≠ a)).card = (s.card : ℚ) := by
    exact_mod_cast s.card_filter_add_card_filter_not (fun χ => v χ = a)
  have hle : ((s.filter (fun χ => v χ ≠ a)).card : ℚ) ≤ s.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  linarith [div_le_div_of_nonneg_right hle hpos.le]

variable [Fintype G]

/-- A nonzero weighted total, with zero Fourier coefficients on all nonempty
subproducts, forces a large support. -/
private theorem support_bound (L : List G) (e : ℕ) (he : 0 < e) (hpow : ∀ x : G, x ^ e = 1)
    (s : Finset (Dual G)) (w : Dual G → ℂ) (hs : ∀ χ, χ ∉ s → w χ = 0)
    (hw : (∑ χ, w χ) ≠ 0)
    (hz : ∀ M : List G, M.Sublist L → M ≠ [] →
      (∑ χ, w χ * χ (Additive.ofMul M.prod)) = 0) :
    (1 + 1 / (e : ℚ)) ^ L.length ≤ (s.card : ℚ) := by
  classical
  induction L generalizing s w with
  | nil =>
    have hne : s.Nonempty := by
      by_contra hn
      exact hw (Finset.sum_eq_zero (fun χ _ => hs χ (fun h => hn ⟨χ, h⟩)))
    rw [List.length_nil, pow_zero]
    exact_mod_cast Finset.card_pos.mpr hne
  | cons g L ih =>
    obtain ⟨a, ha, t, ht, hc⟩ := stepSize s g e he (hpow g)
    let w' (χ : Dual G) := w χ * χ (Additive.ofMul g) - a * w χ
    have ht' : ∀ χ, χ ∉ t → w' χ = 0 := by
      intro χ hχ
      by_cases hm : χ ∈ s
      · have hval := not_not.mp (fun hn => hχ (ht χ hm hn))
        simp [w', hval, mul_comm]
      · simp [w', hs χ hm]
    have hw' : (∑ χ, w' χ) ≠ 0 := by
      have h := hz [g] (.cons_cons g (List.nil_sublist _)) (List.cons_ne_nil _ _)
      simp only [List.prod_cons, List.prod_nil, mul_one] at h
      unfold w'
      rw [Finset.sum_sub_distrib, h, ← Finset.mul_sum]
      simpa using mul_ne_zero ha hw
    have hz' : ∀ M : List G, M.Sublist L → M ≠ [] →
        (∑ χ, w' χ * χ (Additive.ofMul M.prod)) = 0 := by
      intro M hM hn
      have h₁ := hz (g :: M) (.cons_cons g hM) (List.cons_ne_nil _ _)
      have h₂ := hz M (.cons g hM) hn
      simp only [List.prod_cons, ofMul_mul, AddChar.map_add_eq_mul] at h₁
      simp only [w', sub_mul, mul_assoc, Finset.sum_sub_distrib, h₁, ← Finset.mul_sum,
        h₂, mul_zero, sub_zero]
    rw [List.length_cons, pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih t w' ht' hw' hz') (by positivity)).trans hc

/-- Every sequence of length at least e times k has a nonempty product-one
subsequence, where e is a common exponent and the group has fewer than 2^k elements. -/
theorem davenport (L : List G) (e k : ℕ) (he : 0 < e) (hpow : ∀ x : G, x ^ e = 1)
    (hcard : Fintype.card G < 2 ^ k) (hlen : e * k ≤ L.length) :
    ∃ M : List G, M.Sublist L ∧ M ≠ [] ∧ M.prod = 1 := by
  classical
  by_contra! hn
  have hz : ∀ M : List G, M.Sublist L → M ≠ [] →
      (∑ χ : Dual G, (1 : ℂ) * χ (Additive.ofMul M.prod)) = 0 := by
    intro M hM hne
    simp only [one_mul]
    exact AddChar.sum_apply_eq_zero_iff_ne_zero.mpr
      (fun h => hn M hM hne (Additive.ofMul.injective h))
  have hb := support_bound L e he hpow Finset.univ (fun _ => 1)
    (fun χ h => (h (Finset.mem_univ χ)).elim) (by simp) hz
  rw [Finset.card_univ, AddChar.card_eq, ← Fintype.card_congr (Additive.ofMul : G ≃ Additive G)] at hb
  have hpos : (0 : ℚ) < e := by exact_mod_cast he
  have hbase : (2 : ℚ) ≤ (1 + 1 / (e : ℚ)) ^ e := by
    have := one_add_mul_le_pow (show (-2 : ℚ) ≤ 1 / (e : ℚ) by
      exact (by norm_num : (-2 : ℚ) ≤ 0).trans (by positivity)) e
    rw [mul_div_cancel₀ _ hpos.ne'] at this
    norm_num only [one_add_one_eq_two] at this
    exact this
  apply (not_le_of_gt hcard)
  have hlog : (2 : ℚ) ^ k ≤ (Fintype.card G : ℚ) := calc
    (2 : ℚ) ^ k ≤ ((1 + 1 / (e : ℚ)) ^ e) ^ k := pow_le_pow_left₀ (by norm_num) hbase _
    _ = (1 + 1 / (e : ℚ)) ^ (e * k) := (pow_mul _ _ _).symm
    _ ≤ (1 + 1 / (e : ℚ)) ^ L.length :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hlen
    _ ≤ (Fintype.card G : ℚ) := hb
  exact_mod_cast hlog

/-- Indexed version. Distinct indices need not give different group elements. -/
theorem davenport_finset {ι : Type*} (s : Finset ι) (f : ι → G) (e k : ℕ)
    (he : 0 < e) (hpow : ∀ x : G, x ^ e = 1)
    (hcard : Fintype.card G < 2 ^ k) (hlen : e * k ≤ s.card) :
    ∃ t : Finset ι, t ⊆ s ∧ t.Nonempty ∧ ∏ i ∈ t, f i = 1 := by
  classical
  obtain ⟨M, hM, hne, hp⟩ := davenport (s.toList.map f) e k he hpow hcard (by simpa using hlen)
  obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hM
  refine ⟨l.toFinset, ?_, ?_, (List.prod_toFinset f (s.nodup_toList.sublist hl)).trans hp⟩
  · exact fun i hi => Finset.mem_toList.mp (hl.subset (List.mem_toFinset.mp hi))
  · cases l with
    | nil => exact (hne rfl).elim
    | cons i l => exact ⟨i, by simp⟩

end MixedDavenport

/-! ## Packet -/

/-!
# Selecting a nonempty subset from disjoint blocks

Use the product residues of each block as choices in the unit group.
The indices of the original blocks are retained even when two blocks
give exactly the same set of residues.
-/

namespace MixedPacket

/-- Unit residues represented by products of exactly `t` distinct members of a block. -/
private noncomputable def choices (k : ℕ) [NeZero k] (t : ℕ) (P : Finset ℕ) :
    Finset (ZMod k)ˣ := by
  classical
  exact Finset.univ.filter fun u =>
    ∃ T ∈ P.powersetCard t, ((∏ p ∈ T, p : ℕ) : ZMod k) = (u : ZMod k)

private theorem width {k : ℕ} [NeZero k] (t : ℕ) (P : Finset ℕ)
    (hu : ∀ p ∈ P, Nat.Coprime p k) :
    (((P.powersetCard t).image fun T => ∏ p ∈ T, p).image (· % k)).card ≤
      (choices k t P).card := by
  classical
  refine le_trans (b := ((choices k t P).image fun u : (ZMod k)ˣ => (u : ZMod k).val).card)
    (Finset.card_le_card ?_) Finset.card_image_le
  intro x hx
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hn
  have hcop : Nat.Coprime (∏ p ∈ T, p) k := by
    exact Nat.coprime_prod_left_iff.mpr fun p hp =>
      hu p ((Finset.mem_powersetCard.mp hT).1 hp)
  refine Finset.mem_image.mpr ⟨ZMod.unitOfCoprime _ hcop, ?_, ?_⟩
  · unfold choices
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hT, rfl⟩
  · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]

/-- Lift each chosen residue to a subset of its own block and multiply
the congruences by taking disjoint unions. -/
private theorem realize {b k t : ℕ} [NeZero k] (P : Fin b → Finset ℕ) (ht : 0 < t)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (I : List (Fin b)) (xs : List (ZMod k)ˣ) (hnd : I.Nodup)
    (hx : List.Forall₂ (fun x B => x ∈ B) xs (I.map fun i => choices k t (P i))) :
    ∃ S : Finset ℕ, (xs ≠ [] → S.Nonempty) ∧
      (∀ p ∈ S, ∃ i ∈ I, p ∈ P i) ∧ ((∏ p ∈ S, p : ℕ) : ZMod k) = (xs.prod : ZMod k) := by
  classical
  induction I generalizing xs with
  | nil =>
    rw [List.map_nil, List.forall₂_nil_right_iff] at hx
    subst xs
    exact ⟨∅, by simp⟩
  | cons i I ih =>
    rw [List.map_cons] at hx
    obtain ⟨x, ys, hchoice, hy, rfl⟩ := List.forall₂_cons_right_iff.mp hx
    unfold choices at hchoice
    obtain ⟨T, hT, he⟩ := (Finset.mem_filter.mp hchoice).2
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨hi, hnodup⟩ := List.nodup_cons.mp hnd
    obtain ⟨S, _, hS, hprod⟩ := ih ys hnodup hy
    have hd : Disjoint T S := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      obtain ⟨j, hj, hjp⟩ := hS p hp'
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      exact Finset.disjoint_left.mp (hdis i j hij) (hsub hp) hjp
    refine ⟨T ∪ S, ?_, ?_, ?_⟩
    · intro _
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (hcard.symm ▸ ht : 0 < T.card)
      exact ⟨p, Finset.mem_union_left _ hp⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ⟨i, List.mem_cons_self, hsub hp⟩
      · obtain ⟨j, hj, hjp⟩ := hS p hp
        exact ⟨j, List.mem_cons_of_mem i hj, hjp⟩
    · rw [Finset.prod_union hd, Nat.cast_mul, he, hprod, List.prod_cons, Units.val_mul]

/-- A packet of sufficiently wide disjoint blocks has a nonempty subset
with product one modulo `k`. -/
theorem packet {b k t h : ℕ} (P : Fin b → Finset ℕ) (hk : 0 < k) (ht : 0 < t)
    (hbig : k ≤ b * h) (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hu : ∀ i, ∀ p ∈ P i, Nat.Coprime p k)
    (hwidth : ∀ i, h ≤ ((((P i).powersetCard t).image fun T => ∏ p ∈ T, p).image (· % k)).card) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.univ.biUnion P ∧ (∏ p ∈ S, p) ≡ 1 [MOD k] := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  let I := (Finset.univ : Finset (Fin b)).toList
  let L := I.map fun i => choices k t (P i)
  have hs : ∀ B ∈ L, h ≤ B.card := by
    intro B hB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
    exact (hwidth i).trans (width t (P i) (hu i))
  have hlen : Fintype.card (ZMod k)ˣ ≤ L.length * h := by
    rw [ZMod.card_units_eq_totient, show L.length = b by simp [L, I]]
    exact (Nat.totient_le k).trans hbig
  obtain ⟨M, xs, hM, hx, hne, he⟩ := MixedScherk.blocksStrong L h hs hlen
  obtain ⟨J, hJ, rfl⟩ := List.sublist_map_iff.mp hM
  have hnd : J.Nodup := Finset.univ.nodup_toList.sublist hJ
  obtain ⟨S, hS, hsub, hprod⟩ := realize P ht hdis J xs hnd hx
  refine ⟨S, hS hne, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, hip⟩ := hsub p hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hip⟩
  · rw [← ZMod.natCast_eq_natCast_iff, hprod, he, Units.val_one, Nat.cast_one]

end MixedPacket

/-! ## SelectBlocks -/

/-! Disjoint blocks of primes and the products of their fixed-size subsets. -/

namespace MixedBlocks
open Finset

/-- Embed an array of primes in the pool and take its rows as blocks.
The prime factors recover the subset from its product. -/
theorem makeBlocks {r b t X D : ℕ} {K : Finset ℕ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ X ^ 2)
    (hsize : r * b ≤ P.card)
    (hd : ∀ n : ℕ, 0 < n → n ≤ (X ^ 2) ^ t → (K.filter fun k => k ∣ n).card ≤ D) :
    ∃ B : Fin r → Finset ℕ, (∀ i, B i ⊆ P) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i, let R := ((B i).powersetCard t).image (fun T => ∏ p ∈ T, p)
           R.card = Nat.choose b t ∧ MixedCollision.SmallDifferences R D K := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r × Fin b) ≤ Fintype.card ↥P by simpa using hsize)
  let f := fun (i : Fin r) (j : Fin b) => (e (i, j)).val
  let B := fun i => univ.image (f i)
  have hB (i : Fin r) : B i ⊆ P := by
    intro p hp'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp'
    exact (e (i, j)).property
  refine ⟨B, hB, ?_, ?_⟩
  · intro i j hne
    apply disjoint_left.mpr
    intro p hi hj
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    obtain ⟨v, _, hv⟩ := mem_image.mp hj
    exact hne (congrArg Prod.fst (e.injective (Subtype.ext hv.symm)))
  · intro i
    have hc : (B i).card = b := by
      have hf : Function.Injective (f i) := by
        intro j k h
        exact congrArg Prod.snd (e.injective (Subtype.ext h))
      rw [show B i = univ.image (f i) from rfl, card_image_of_injective _ hf,
        card_univ, Fintype.card_fin]
    have recover (T : Finset ℕ) (hT : T ∈ (B i).powersetCard t) :
        (∏ p ∈ T, p).primeFactors = T :=
      Nat.primeFactors_prod fun p hp' =>
        (hp p (hB i ((mem_powersetCard.mp hT).1 hp'))).1
    dsimp only
    constructor
    · rw [← hc, ← card_powersetCard, card_image_iff]
      intro S hS T hT he
      exact (recover S hS).symm.trans ((congrArg Nat.primeFactors he).trans (recover T hT))
    · intro a _ c hmem hlt
      apply hd _ (Nat.sub_pos_of_lt hlt)
      refine (Nat.sub_le c a).trans ?_
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hmem
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
      calc
        (∏ p ∈ T, p) ≤ ∏ _p ∈ T, X ^ 2 :=
          prod_le_prod' fun p h => (hp p (hB i (hsub h))).2
        _ = (X ^ 2) ^ t := by rw [prod_const, hcard]

end MixedBlocks

/-! ## SelectPackets -/

/-! Simultaneous selection of disjoint packets from the blocks of large width. -/

namespace MixedBlocks
open Finset

/-- When more than half of the blocks have large width, we can discard the
blocks containing prime factors of `k` and still form `g` disjoint packets. -/
theorem packets {r g b k t h : ℕ} (P : Fin r → Finset ℕ)
    (hk : 0 < k) (ht : 0 < t) (hbig : k ≤ b * h)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p) (hr : 2 * (g * b + k.primeFactors.card) ≤ r)
    (hloss : 2 * MixedCollision.losses
      (fun i => ((P i).powersetCard t).image (fun T => ∏ p ∈ T, p)) h k < r) :
    ∃ S : Fin g → Finset ℕ,
      (∀ i, (S i).Nonempty ∧ S i ⊆ Finset.univ.biUnion P ∧
        (∏ p ∈ S i, p) ≡ 1 [MOD k]) ∧
      ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
  classical
  let A := fun i => ((P i).powersetCard t).image (fun T => ∏ p ∈ T, p)
  let bad := fun i => MixedCollision.width (A i) k < h
  let wide := univ.filter (fun i => ¬ bad i)
  let tainted := fun i => ∃ p ∈ P i, p ∣ k
  let blocked := wide.filter tainted
  let good := wide.filter (fun i => ¬ tainted i)
  have hblocked : blocked.card ≤ k.primeFactors.card := by
    have hchoose : ∀ i : ↥blocked, ∃ p : ↥k.primeFactors, p.val ∈ P i.val := by
      intro i
      obtain ⟨p, hmem, hdvd⟩ := (mem_filter.mp i.property).2
      exact ⟨⟨p, Nat.mem_primeFactors.mpr ⟨hp _ _ hmem, hdvd, hk.ne'⟩⟩, hmem⟩
    choose prime hprime using hchoose
    apply Finset.card_le_card_of_injective (f := prime)
    intro i j heq
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hdis _ _ hne) (hprime i) (heq.symm ▸ hprime j)
  have hparts : blocked.card + good.card = wide.card :=
    card_filter_add_card_filter_not tainted
  have hcard : g * b ≤ good.card := by
    have he : MixedCollision.losses A h k = (univ.filter bad).card := by
      unfold MixedCollision.losses
      rw [sum_boole, Nat.cast_id]
    have ht' : (univ.filter bad).card + wide.card = r := by
      rw [show wide = univ.filter (fun i => ¬ bad i) from rfl,
        card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    change 2 * MixedCollision.losses A h k < r at hloss
    rw [he] at hloss
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin g × Fin b) ≤ Fintype.card ↥good by simpa using hcard)
  let f := fun (i : Fin g) (j : Fin b) => (e (i, j)).val
  let Q := fun i j => P (f i j)
  have existsS (i : Fin g) : ∃ S : Finset ℕ,
      S.Nonempty ∧ S ⊆ univ.biUnion (Q i) ∧ (∏ p ∈ S, p) ≡ 1 [MOD k] := by
    refine MixedPacket.packet (Q i) hk ht hbig ?_ ?_ ?_
    · intro j l hjl
      apply hdis
      exact fun he => hjl (congrArg Prod.snd (e.injective (Subtype.ext he)))
    · intro j p hmem
      apply (hp (f i j) p hmem).coprime_iff_not_dvd.mpr
      exact fun hdvd => (mem_filter.mp (e (i, j)).property).2 ⟨p, hmem, hdvd⟩
    · intro j
      exact le_of_not_gt (mem_filter.mp (mem_filter.mp (e (i, j)).property).1).2
  choose S hS using existsS
  refine ⟨S, ?_, ?_⟩
  · intro i
    refine ⟨(hS i).1, ?_, (hS i).2.2⟩
    intro p hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp ((hS i).2.1 hp)
    exact mem_biUnion.mpr ⟨f i j, mem_univ _, hj⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp ((hS i).2.1 hp)
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp ((hS j).2.1 hq)
    have hne : f i a ≠ f j c :=
      fun he => hij (congrArg Prod.fst (e.injective (Subtype.ext he)))
    exact disjoint_left.mp (hdis _ _ hne) ha hc

end MixedBlocks

/-! ## PrimeDiv -/

namespace MixedShort

open Finset

/-- The number of divisors from a family whose elements have at most u
distinct prime factors. The powers of each prime count as separate options. -/
theorem few_divisors {K : Finset ℕ} {n u v : ℕ} (hn : 0<n) (hsize : n < 2^v)
    (hu : ∀ k ∈ K, 0 < k ∧ k.primeFactors.card ≤ u) :
    (K.filter fun k => k ∣ n).card ≤ (v+1)^u := by
  classical
  let R (p : ℕ) := (range (n.factorization p)).image fun i => p^(i+1)
  let Q := insert 1 (n.primeFactors.biUnion R)
  have hsum : ∑ p ∈ n.primeFactors, n.factorization p ≤ v := by
    have hl : 2^(∑ p ∈ n.primeFactors, n.factorization p) ≤ n := by
      rw [← prod_pow_eq_pow_sum]
      calc
        _ ≤ ∏ p ∈ n.primeFactors, p^n.factorization p :=
          prod_le_prod' fun p hp =>
            Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
        _ = n := by simpa only [Finsupp.prod, Nat.support_factorization] using
                       Nat.prod_factorization_pow_eq_self hn.ne'
    by_contra! h
    exact hsize.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h.le).trans hl)
  have hQ : Q.card ≤ v+1 := by
    apply (card_insert_le 1 _).trans
    gcongr
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => ?_).trans hsum)
    exact card_image_le.trans (card_range _).le
  let F : (Fin u → Q) → ℕ := fun f => ∏ i, (f i : ℕ)
  have hsub : (K.filter fun k => k ∣ n) ⊆ univ.image F := by
    intro k hk
    obtain ⟨hkK, hd⟩ := mem_filter.mp hk
    obtain ⟨hk0, hlen⟩ := hu k hkK
    let l := (k.primeFactors.toList.map (fun p => p^k.factorization p)) ++
      List.replicate (u-k.primeFactors.card) 1
    have hl : l.length = u := by simp [l, Nat.add_sub_of_le hlen]
    have hq (x) (hx : x ∈ l) : x ∈ Q := by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        have hpk := mem_toList.mp hp
        have hle := (Nat.factorization_le_iff_dvd hk0.ne' hn.ne').mpr hd p
        have hpos : 0 < k.factorization p := Nat.pos_of_ne_zero (by
          rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨p, Nat.primeFactors_mono hd hn.ne' hpk,
          mem_image.mpr ⟨k.factorization p-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hpos]⟩⟩)
      · exact mem_insert.mpr (.inl (List.mem_replicate.mp hx).2)
    have eh (v : ℕ) (l : List ℕ) (hl : l.length = v) (hq : ∀ x ∈ l, x ∈ Q) :
        ∃ f : Fin v → Q, (∏ i, (f i : ℕ)) = l.prod := by
      subst v
      exact ⟨fun i => ⟨l[i.val], hq _ (List.getElem_mem i.isLt)⟩, Fin.prod_univ_getElem l⟩
    obtain ⟨f,hf⟩ := eh u l hl hq
    refine mem_image.mpr ⟨f,mem_univ _,hf.trans ?_⟩
    simp only [l, List.prod_append, List.prod_replicate, one_pow, mul_one]
    rw [prod_map_toList]
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hk0.ne'
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  exact Nat.pow_le_pow_left hQ u

end MixedShort

/-! ## Union -/

namespace MixedPacket

/-- Select a nonempty subcollection with product one modulo `L`.
Disjointness lets the union retain the packet congruence modulo `k`. -/
theorem collect {g k L : ℕ} (S : Fin g → Finset ℕ) (hL : 0 < L)
    (hs : ∀ i, (S i).Nonempty ∧ (∏ p ∈ S i, p) ≡ 1 [MOD k])
    (hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hu : ∀ i, ∀ p ∈ S i, Nat.Coprime p L)
    (hd : ∀ f : Fin g → (ZMod L)ˣ, ∃ T : Finset (Fin g), T.Nonempty ∧ ∏ i ∈ T, f i = 1) :
    ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ Finset.univ.biUnion S ∧
      (∏ p ∈ A, p) ≡ 1 [MOD L] ∧ (∏ p ∈ A, p) ≡ 1 [MOD k] := by
  have : NeZero L := ⟨hL.ne'⟩
  have hcop : ∀ i, Nat.Coprime (∏ p ∈ S i, p) L :=
    fun i => Nat.coprime_prod_left_iff.mpr (hu i)
  let f : Fin g → (ZMod L)ˣ := fun i => ZMod.unitOfCoprime _ (hcop i)
  obtain ⟨T, hT, he⟩ := hd f
  have hpair : Set.PairwiseDisjoint (T : Set (Fin g)) S :=
    fun i _ j _ hne => hdis i j hne
  have hprod : (∏ p ∈ T.biUnion S, p) = ∏ i ∈ T, ∏ p ∈ S i, p :=
    Finset.prod_biUnion (f := fun p => p) hpair
  refine ⟨T.biUnion S, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hT
    obtain ⟨p, hp⟩ := (hs i).1
    exact ⟨p, Finset.mem_biUnion.mpr ⟨i, hi, hp⟩⟩
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  · have hcast := congrArg (fun u : (ZMod L)ˣ => (u : ZMod L)) he
    rw [hprod, ← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_one]
    simpa only [Units.coe_prod, Units.val_one, f, ZMod.coe_unitOfCoprime] using hcast
  · rw [hprod]
    refine Finset.prod_induction _ (fun n => n ≡ 1 [MOD k]) ?_ (Nat.ModEq.refl _) ?_
    · intro a b ha hb
      simpa only [one_mul] using ha.mul hb
    · exact fun i _ => (hs i).2

end MixedPacket

/-! ## Mix -/

namespace Mixed
open Finset

/-- All parameters for the two finite families, apart from their individual
width thresholds. The two multiplier sets may occupy different size ranges. -/
structure Scale where
  X : ℕ
  L : ℕ
  e : ℕ
  z : ℕ
  r : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  Lpos : 0 < L
  epos : 0 < e
  rpos : 0 < r
  tpos : 0 < t
  expBound : ∀ x : (ZMod L)ˣ, x ^ e = 1
  logBound : L < 2 ^ z
  rows : 2 * ((e*z)*c + u) ≤ r
  logSize : (X^2)^t < 2 ^ v

def Scale.limit (q : Scale) := (q.v+1)^q.u

structure Pool (q : Scale) (C : ℕ → Prop) where
  K : Finset ℕ
  h : ℕ
  mass : 4 * (h * (1 + q.limit)) < K.card
  cap : K.card ≤ q.b.choose q.t
  short : ∀ k ∈ K, 0 < k ∧ k.primeFactors.card ≤ q.u
  upper : ∀ k ∈ K, k ≤ q.c*h
  coprime : ∀ k ∈ K, Nat.Coprime k q.L
  P : ℕ → Finset ℕ
  size : ∀ k ∈ K, q.r*q.b ≤ (P k).card
  primes : ∀ k ∈ K, ∀ p ∈ P k, Nat.Prime p ∧ p ≤ q.X^2 ∧
    Nat.Coprime p q.L ∧ (∃ d : ℕ, d ∣ q.L ∧ p = d*k+1) ∧ C p

variable {q : Scale} {C E : ℕ → Prop}

def products (q : Scale) (A : Fin q.r → Finset ℕ) (i : Fin q.r) :=
  ((A i).powersetCard q.t).image fun T => ∏ p ∈ T, p

private theorem prepare (U : Pool q C) (V : Pool q E) :
    ∃ B : ℕ → Fin q.r → Finset ℕ, ∀ k ∈ U.K,
      (∀ i, B k i ⊆ U.P k) ∧ (∀ i j, i ≠ j → Disjoint (B k i) (B k j)) ∧
      ∀ i, 0 < (products q (B k) i).card ∧ V.K.card ≤ (products q (B k) i).card ∧
        MixedCollision.SmallDifferences (products q (B k) i) q.limit V.K := by
  have hex (k : ℕ) : ∃ A : Fin q.r → Finset ℕ, k ∈ U.K →
      (∀ i, A i ⊆ U.P k) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i, 0 < (products q A i).card ∧ V.K.card ≤ (products q A i).card ∧
        MixedCollision.SmallDifferences (products q A i) q.limit V.K := by
    by_cases hk : k ∈ U.K
    · have hD (n : ℕ) (hn : 0 < n) (hsize : n ≤ (q.X^2)^q.t) :
          (V.K.filter fun j => j ∣ n).card ≤ q.limit :=
        MixedShort.few_divisors hn (hsize.trans_lt q.logSize) V.short
      obtain ⟨A,hA,hd,hw⟩ := MixedBlocks.makeBlocks (U.P k)
        (fun p hp => ⟨(U.primes k hk p hp).1, (U.primes k hk p hp).2.1⟩)
        (U.size k hk) hD
      refine ⟨A,fun _ => ⟨hA,hd,fun i => ?_⟩⟩
      have heq : (products q A i).card = q.b.choose q.t := (hw i).1
      refine ⟨?_,?_,(hw i).2⟩
      · rw [heq]
        exact lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) V.mass) V.cap
      · rw [heq]
        exact V.cap
    · exact ⟨fun _ => ∅,fun h => False.elim (hk h)⟩
  exact Classical.axiomOfChoice hex

private theorem extract (U : Pool q C) (V : Pool q E)
    {k l : ℕ} (hk : k ∈ U.K) (hl : l ∈ V.K)
    (A : Fin q.r → Finset ℕ) (hA : ∀ i, A i ⊆ U.P k)
    (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hloss : 2 * MixedCollision.losses (products q A) V.h l < q.r) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ U.P k ∧
      (∏ p ∈ S, p) ≡ 1 [MOD q.L] ∧ (∏ p ∈ S, p) ≡ 1 [MOD l] := by
  let : NeZero q.L := ⟨q.Lpos.ne'⟩
  have hr : 2 * ((q.e*q.z)*q.c + l.primeFactors.card) ≤ q.r := by
    have hf : l.primeFactors.card ≤ q.u := (V.short l hl).2
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hf _)) q.rows
  obtain ⟨S,hS,hpair⟩ := MixedBlocks.packets A (V.short l hl).1 q.tpos
    (V.upper l hl) hdis (fun i p hp => (U.primes k hk p (hA i hp)).1) hr hloss
  have hsub (i) : S i ⊆ U.P k := by
    intro p hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp ((hS i).2.1 hp)
    exact hA j hj
  have hcard : Fintype.card (ZMod q.L)ˣ < 2 ^ q.z := by
    rw [ZMod.card_units_eq_totient]
    exact lt_of_le_of_lt (Nat.totient_le _) q.logBound
  have hd (f : Fin (q.e*q.z) → (ZMod q.L)ˣ) :
      ∃ T : Finset (Fin (q.e*q.z)), T.Nonempty ∧ ∏ i ∈ T, f i = 1 := by
    obtain ⟨T,_,hn,hp⟩ := MixedDavenport.davenport_finset univ f q.e q.z
      q.epos q.expBound hcard (by simp)
    exact ⟨T,hn,hp⟩
  obtain ⟨T, hn, ht, hL, hll⟩ := MixedPacket.collect S q.Lpos
    (fun i => ⟨(hS i).1,(hS i).2.2⟩) hpair
    (fun i p hp => (U.primes k hk p (hsub i hp)).2.2.1) hd
  refine ⟨T,hn,?_,hL,hll⟩
  intro p hp
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (ht hp)
  exact hsub j hj

/-- Simultaneously select two nonempty sets with all four congruences. -/
theorem select (U : Pool q C) (V : Pool q E) :
    ∃ k ∈ U.K, ∃ l ∈ V.K, ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧
      A ⊆ U.P k ∧ B ⊆ V.P l ∧ (∏ p ∈ A, p) ≡ 1 [MOD q.L] ∧
      (∏ p ∈ B, p) ≡ 1 [MOD q.L] ∧ (∏ p ∈ A, p) ≡ 1 [MOD l] ∧
      (∏ p ∈ B, p) ≡ 1 [MOD k] := by
  obtain ⟨F,hF⟩ := prepare U V
  obtain ⟨G,hG⟩ := prepare V U
  obtain ⟨k,hk,l,hl,hk',hl'⟩ := MixedCollision.compatible_pair q.rpos
    (fun k => products q (F k)) (fun l => products q (G l)) U.mass V.mass
    (fun k hk => (hF k hk).2.2) (fun l hl => (hG l hl).2.2)
  obtain ⟨A,ha,ha',haL,hal⟩ := extract U V hk hl (F k) (hF k hk).1 (hF k hk).2.1 hk'
  obtain ⟨B,hb,hb',hbL,hbk⟩ := extract V U hl hk (G l) (hG l hl).1 (hG l hl).2.1 hl'
  exact ⟨k,hk,l,hl,A,B,ha,hb,ha',hb',haL,hbL,hal,hbk⟩

end Mixed

/-! ## Separation -/

namespace MixedSeparation

variable {I J : Type*}

private def pairing (S : Finset I) (u w : I → ℚ) : ℚ :=
  ∑ i ∈ S, w i * u i

private lemma separate_one (S : Finset I) (v u : I → ℚ)
    (h : ¬ ∃ c : ℚ, ∀ i ∈ S, u i = c * v i) :
    ∃ w : I → ℚ, pairing S v w = 0 ∧ pairing S u w ≠ 0 := by
  classical
  by_contra! hn
  apply h
  by_cases hv : ∀ i ∈ S, v i = 0
  · refine ⟨0, fun j hj => ?_⟩
    have hz := hn (fun k => if j = k then 1 else 0) (by
      simp [pairing, ite_mul, hj, hv j hj])
    simpa [pairing, ite_mul, hj] using hz
  push Not at hv
  obtain ⟨i, hi, hvi⟩ := hv
  refine ⟨u i / v i, fun j hj => ?_⟩
  have hz := hn (fun k => (if j = k then v i else 0) - (if i = k then v j else 0))
    (by simp [pairing, sub_mul, Finset.sum_sub_distrib, ite_mul, hi, hj]; ring)
  simp only [pairing, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, if_pos hi, if_pos hj] at hz
  field_simp
  linear_combination hz

private lemma separate_rat (S : Finset I) (v : I → ℚ) (u : J → I → ℚ) (T : Finset J)
    (h : ∀ b ∈ T, ¬ ∃ c : ℚ, ∀ i ∈ S, u b i = c * v i) :
    ∃ w : I → ℚ, pairing S v w = 0 ∧ ∀ b ∈ T, pairing S (u b) w ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [pairing]⟩
  | @insert a T ha ih =>
    obtain ⟨x, hx, hxT⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨y, hy, hya⟩ := separate_one S v (u a) (h a (by simp))
    let bad (b : J) := -pairing S (u b) x / pairing S (u b) y
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert a T).image bad)
    let w (i : I) := x i + t * y i
    have hlin (z : I → ℚ) :
        pairing S z w = pairing S z x + t * pairing S z y := by
      simp [pairing, w, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨w, by rw [hlin, hx, hy, mul_zero, add_zero], ?_⟩
    intro b hb he
    rw [hlin] at he
    by_cases hby : pairing S (u b) y = 0
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hya hby
      · exact hxT b hb (by simpa [hby] using he)
    apply ht
    exact Finset.mem_image.mpr ⟨b, hb, (div_eq_iff hby).2 (by linarith)⟩

/-- A single integer linear form separates each of a finite list of vectors
from the line spanned by the given vector. -/
theorem separate (S : Finset I) (v : I → ℚ) (u : J → I → ℚ) (T : Finset J)
    (h : ∀ b ∈ T, ¬ ∃ c : ℚ, ∀ i ∈ S, u b i = c * v i) :
    ∃ w : I → ℤ, (∑ i ∈ S, (w i : ℚ) * v i) = 0 ∧
      ∀ b ∈ T, (∑ i ∈ S, (w i : ℚ) * u b i) ≠ 0 := by
  classical
  obtain ⟨x, hx, hxt⟩ := separate_rat S v u T h
  let D := ∏ i ∈ S, (x i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (x i).den_ne_zero
  let w (i : I) : ℤ := (x i).num * (D / (x i).den : ℕ)
  have hw (i : I) (hi : i ∈ S) : (w i : ℚ) = D * x i := by
    have hd : (x i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hh : ((D / (x i).den : ℕ) : ℚ) * (x i).den = D := by
      exact_mod_cast Nat.div_mul_cancel hd
    have he : ((x i).num : ℚ) = x i * (x i).den :=
      (div_eq_iff (by exact_mod_cast (x i).den_ne_zero)).mp (x i).num_div_den
    simp only [w, Int.cast_mul, Int.cast_natCast]
    rw [he, ← hh]
    ring
  have hsum (z : I → ℚ) :
      (∑ i ∈ S, (w i : ℚ) * z i) = D * pairing S z x := by
    rw [pairing, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hw i hi, mul_assoc]
  refine ⟨w, by rw [hsum, hx, mul_zero], fun b hb => ?_⟩
  rw [hsum]
  exact mul_ne_zero (by exact_mod_cast hD) (hxt b hb)

/-- No smaller base greater than one lies on the rational line spanned by
the prime exponents of an integer which is not a proper power. -/
theorem exponent_independent {m b : ℕ} (hm : 2 ≤ m)
    (hpow : ¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) (hb : 2 ≤ b) (hlt : b < m) :
    ¬ ∃ r : ℚ, ∀ p : ℕ, (b.factorization p : ℚ) = r * (m.factorization p : ℚ) := by
  rintro ⟨r, hr⟩
  let i := b.factorization m.minFac
  let j := m.factorization m.minFac
  have hj : j ≠ 0 := Nat.factorization_minFac_ne_zero hm
  have hij : m ^ i = b ^ j := by
    apply Nat.eq_of_factorization_eq (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega))
    intro p
    rw [Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    suffices (i : ℚ) * (m.factorization p : ℚ) = (j : ℚ) * (b.factorization p : ℚ) by
      exact_mod_cast this
    dsimp [i,j]
    rw [hr, hr p]
    ring
  obtain ⟨c, hcm, hcb⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inr hj) hij
  by_cases h1 : 2 ≤ j / i.gcd j
  · exact hpow ⟨c, _, h1, hcm.symm⟩
  have h2 : j / i.gcd j = 1 := by
    by_contra hn
    have hn0 : j / i.gcd j = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (lt_of_le_of_ne (Nat.le_of_lt_succ (lt_of_not_ge h1)) hn))
    rw [hn0, pow_zero] at hcm
    omega
  rw [h2, pow_one] at hcm
  have h3 : i / i.gcd j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hcb
    omega
  exact hlt.not_ge (by rw [hcm, hcb]; exact Nat.le_self_pow h3 c)

private lemma factor_outside {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using h

/-- Integer weights on the primes annihilating the exponent vector of m
and nonzero on the exponent vector of every smaller base greater than one. -/
theorem exists_weights {m : ℕ} (hm : 2 ≤ m)
    (hpow : ¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) :
    ∃ w : ℕ → ℤ, (∑ p ∈ m.primeFactors, w p * (m.factorization p : ℤ)) = 0 ∧
      ∀ b : ℕ, 2 ≤ b → b < m →
        (∑ p ∈ b.primeFactors, w p * (b.factorization p : ℤ)) ≠ 0 := by
  let S := (Finset.range (m + 1)).filter Nat.Prime
  let u (n p : ℕ) : ℚ := n.factorization p
  have hs {n : ℕ} (hn : n ≤ m) : n.primeFactors ⊆ S := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hn)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hind : ∀ b ∈ Finset.Ico 2 m, ¬ ∃ c : ℚ, ∀ i ∈ S, u b i = c * u m i := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hb
    rintro ⟨c, hc⟩
    apply exponent_independent hm hpow h₁ h₂
    refine ⟨c, fun p => ?_⟩
    by_cases hp : p ∈ S
    · exact hc p hp
    rw [factor_outside (n := b) (p := p) (fun h => hp (hs h₂.le h)),
      factor_outside (n := m) (p := p) (fun h => hp (hs le_rfl h))]
    simp
  obtain ⟨w, hw, hwb⟩ := separate S (u m) u (Finset.Ico 2 m) hind
  have hsum {n : ℕ} (hn : n ≤ m) :
      (∑ p ∈ n.primeFactors, w p * (n.factorization p : ℤ)) =
      (∑ p ∈ S, w p * (n.factorization p : ℤ)) := by
    apply Finset.sum_subset (hs hn)
    intro p _ hp
    rw [factor_outside hp]
    simp
  refine ⟨w, ?_, fun b hb hlt => ?_⟩
  · rw [hsum le_rfl]
    dsimp [u] at hw
    exact_mod_cast hw
  · rw [hsum hlt.le]
    have hz := hwb b (Finset.mem_Ico.mpr ⟨hb, hlt⟩)
    dsimp [u] at hz
    exact_mod_cast hz

end MixedSeparation

/-! ## Weights -/

namespace MixedSeparation

/-- Evaluate a vector of exponents on the prime factorization of the base. -/
def pairingInt (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, w p * (n.factorization p : ℤ)

private theorem odd_coordinate {m : ℕ} (hm : 2 ≤ m)
    (hpow : ¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) :
    ∃ p ∈ m.primeFactors, Odd (m.factorization p) := by
  by_contra! hn
  apply hpow
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), 2, le_rfl, ?_⟩
  rw [← Finset.prod_pow]
  calc
    _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have he := hn p hp
      rw [← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by
        have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp he)
        omega]
    _ = m := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self (n := m) (by omega))

private theorem stable {x : ℤ} {t : ℕ} (hx : ¬ (2 : ℤ) ^ t ∣ x)
    (z : ℤ) (r : ℕ) :
    (2 : ℤ) ^ r ∣ x ↔ (2 : ℤ) ^ r ∣ x + (2 : ℤ) ^ t * z := by
  rcases le_total r t with h|h
  · exact (Int.dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) h) z)).symm
  · have htr := pow_dvd_pow (2 : ℤ) h
    have hne : ¬ (2 : ℤ) ^ t ∣ x + 2 ^ t * z := by
      rw [Int.dvd_add_left (dvd_mul_right (2 ^ t : ℤ) z)]
      exact hx
    exact iff_of_false (fun q => hx (htr.trans q)) (fun q => hne (htr.trans q))

/-- The orders of the two residue vectors agree on every smaller base.
Here the modulus is 2^(t+1) and the perturbation is 2^t. -/
theorem two_weights {m : ℕ} (hm : 2 ≤ m)
    (hpow : ¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) :
    ∃ (w : ℕ → ℤ) (j t : ℕ), j ∈ m.primeFactors ∧ 2 ≤ t ∧
      2 * pairingInt w m = 0 ∧
      2 * pairingInt w m + 2 ^ t * (m.factorization j : ℤ) ≡ 2 ^ t [ZMOD 2 ^ (t + 1)] ∧
      ∀ b : ℕ, 1 ≤ b → b < m → ∀ r : ℕ,
        ((2 : ℤ) ^ r ∣ 2 * pairingInt w b ↔
          (2 : ℤ) ^ r ∣ 2 * pairingInt w b + 2 ^ t * (b.factorization j : ℤ)) := by
  obtain ⟨w, hzero, hne⟩ := exists_weights hm hpow
  obtain ⟨j, hj, ho⟩ := odd_coordinate hm hpow
  let f := fun b => (2 * pairingInt w b).natAbs
  let t := (Finset.range m).sup f + 2
  change pairingInt w m = 0 at hzero
  refine ⟨w, j, t, hj, Nat.le_add_left _ _, by rw [hzero, mul_zero], ?_, ?_⟩
  · obtain ⟨q, hq⟩ := ho
    rw [Int.modEq_iff_dvd, hzero, hq]
    refine ⟨-(q : ℤ), ?_⟩
    push_cast
    rw [pow_succ]
    ring
  · intro b hb hbm r
    rcases eq_or_lt_of_le hb with he | hlt
    · subst b
      simp
    apply stable
    have hne' : 2 * pairingInt w b ≠ 0 := mul_ne_zero (by norm_num) (hne b hlt hbm)
    have hsmall : f b < 2 ^ t := by
      have hs : f b ≤ (Finset.range m).sup f := Finset.le_sup (f := f) (Finset.mem_range.mpr hbm)
      exact lt_trans (show f b < t by unfold t; omega) Nat.lt_two_pow_self
    intro hd
    have hz := Nat.le_of_dvd (Int.natAbs_pos.mpr hne') (Int.natAbs_dvd_natAbs.mpr hd)
    simp only [Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl] at hz
    exact hsmall.not_ge hz

end MixedSeparation

/-! ## LocalTest -/

namespace MixedLocal

open MixedSeparation

/-- Raising to successive powers of two tests divisibility of the exponent
of the primitive root, including when that exponent is negative. -/
theorem power_iff {p d s r : ℕ} {z : ZMod p} {ζ : (ZMod p)ˣ} {e : ℤ}
    (hζ : IsPrimitiveRoot ζ (2 ^ s)) (he : z ^ d = ↑(ζ ^ e)) (hr : r ≤ s) :
    z ^ (2 ^ r * d) = 1 ↔ (2 : ℤ) ^ (s - r) ∣ e := by
  rw [mul_comm, pow_mul, he, ← Units.val_pow_eq_pow_val, Units.val_eq_one,
      ← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd]
  push_cast
  rw [show (2 : ℤ) ^ s = 2 ^ (s - r) * 2 ^ r by
        rw [← pow_add, Nat.sub_add_cancel hr],
      mul_dvd_mul_iff_right (by positivity : (2 : ℤ) ^ r ≠ 0)]

private lemma neg_of_step {p d r : ℕ} {z : ZMod p}
    (hp : p.Prime) (hn : z ^ (2 ^ r * d) ≠ 1)
    (hy : z ^ (2 ^ (r + 1) * d) = 1) :
    z ^ (2 ^ r * d) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  apply (sq_eq_one_iff.mp _).resolve_left hn
  rw [← pow_mul, mul_right_comm, ← pow_succ]
  exact hy

/-- The two prescribed power-residue characters give a uniform strong-test
outcome below m and opposite signs at m. -/
theorem local_tests {A B : Finset ℕ} {m j t : ℕ} {w : ℕ → ℤ}
    (hm : 2 ≤ m) (hAB : Disjoint A B) (hp : ∀ p ∈ A ∪ B, p.Prime)
    (hzero : 2 * pairingInt w m = 0)
    (hhalf : 2 * pairingInt w m + 2 ^ t * (m.factorization j : ℤ) ≡
      2 ^ t [ZMOD 2 ^ (t + 1)])
    (hstable : ∀ b : ℕ, 1 ≤ b → b < m → ∀ r : ℕ,
        ((2 : ℤ) ^ r ∣ 2 * pairingInt w b ↔
          (2 : ℤ) ^ r ∣ 2 * pairingInt w b + 2 ^ t * (b.factorization j : ℤ)))
    (h7 : ∀ p ∈ A ∪ B, ∃ ζ : (ZMod p)ˣ, IsPrimitiveRoot ζ (2 ^ (t + 1)) ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ m →
        (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(ζ ^ (2 * pairingInt w b +
            if p ∈ B then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0))) :
    (∀ b : ℕ, 1 ≤ b → b < m →
      (∀ p ∈ A ∪ B, (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) = 1) ∨
      ∃ r < t + 1, ∀ p ∈ A ∪ B,
        (b : ZMod p) ^ (2 ^ r * ((p - 1) / 2 ^ (t + 1))) = -1) ∧
    (∀ p ∈ A, (m : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) = 1) ∧
    (∀ p ∈ B, (m : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hbm
    let P (r : ℕ) := (2 : ℤ) ^ (t + 1 - r) ∣ 2 * pairingInt w b
    have hall (p : ℕ) (h : p ∈ A ∪ B) (r : ℕ) (hr : r ≤ t + 1) :
        (b : ZMod p) ^ (2 ^ r * ((p - 1) / 2 ^ (t + 1))) = 1 ↔ P r := by
      obtain ⟨ζ, hζ, htest⟩ := h7 p h
      rw [power_iff hζ (htest b hb hbm.le) hr]
      by_cases hB : p ∈ B
      · rw [if_pos hB]
        exact (hstable b hb hbm _).symm
      · rw [if_neg hB, add_zero]
    have htop : P (t + 1) := by simp [P]
    have hex : ∃ r, P r := ⟨_, htop⟩
    classical
    have hk := Nat.find_spec hex
    have hk' : Nat.find hex ≤ t + 1 := Nat.find_min' hex htop
    cases e : Nat.find hex with
    | zero =>
      left
      intro p h
      rw [e] at hk
      simpa only [pow_zero, one_mul] using (hall p h 0 (Nat.zero_le _)).mpr hk
    | succ r =>
      rw [e] at hk hk'
      refine Or.inr ⟨r, hk', fun p h => ?_⟩
      exact neg_of_step (hp p h)
        (fun hu => Nat.find_min hex (show r < Nat.find hex by omega)
          ((hall p h r (by omega)).mp hu)) ((hall p h (r+1) hk').mpr hk)
  · intro p h
    obtain ⟨ζ, _, hu⟩ := h7 p (Finset.mem_union_left _ h)
    have hB : p ∉ B := Finset.disjoint_left.mp hAB h
    rw [hu m (by omega) le_rfl]
    simp [hzero, hB]
  · intro p h
    have hp' : p ∈ A ∪ B := Finset.mem_union_right _ h
    obtain ⟨ζ, hζ, hu⟩ := h7 p hp'
    have he := hu m (by omega) le_rfl
    rw [if_pos h] at he
    have hneg := neg_of_step (r := 0) (d := (p - 1) / 2 ^ (t + 1))
      (z := (m : ZMod p)) (hp p hp') (by
        rw [ne_eq, power_iff hζ he (by omega), Nat.sub_zero, hhalf.dvd_iff]
        exact fun hdiv => (Nat.not_succ_le_self t)
          ((pow_dvd_pow_iff (by norm_num : (2 : ℤ) ≠ 0) (by norm_num [Int.isUnit_iff])).mp hdiv)) (by
        rw [power_iff hζ he (by omega), Nat.add_sub_cancel]
        exact (hhalf.of_dvd (pow_dvd_pow _ (Nat.le_succ t))).dvd_iff.mpr dvd_rfl)
    simpa only [pow_zero, one_mul] using hneg

end MixedLocal

/-! ## PrimeTests -/

namespace MixedLocal

open MixedSeparation

private lemma coe_zpow_sum {R : Type*} [CommRing R] (ζ : Rˣ) (S : Finset ℕ)
    (e : ℕ → ℤ) : (∏ q ∈ S, (↑(ζ ^ e q) : R)) = ↑(ζ ^ ∑ q ∈ S, e q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, zpow_add, Units.val_mul, ih]

private lemma sum_exponents (b j t : ℕ) (w : ℕ → ℤ) (bit : Bool) :
    (∑ q ∈ b.primeFactors, (2 * w q +
        if bit then (2 : ℤ) ^ t * (q.factorization j : ℤ) else 0) * b.factorization q)
    = 2 * pairingInt w b + if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0 := by
  simp only [add_mul, Finset.sum_add_distrib, pairingInt, Finset.mul_sum, mul_assoc]
  congr 1
  cases bit with
  | false => simp
  | true =>
    simp only [if_true]
    by_cases hj : j ∈ b.primeFactors
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp [(Nat.prime_of_mem_primeFactors hj).factorization]
      · intro q hq hn
        simp [(Nat.prime_of_mem_primeFactors hq).factorization, Ne.symm hn]
    · have hz : b.factorization j = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hj
      rw [hz, Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro q hq
      have hn : q ≠ j := fun h => hj (h ▸ hq)
      simp [(Nat.prime_of_mem_primeFactors hq).factorization, Ne.symm hn]

/-- Power-residue identities for prime bases extend multiplicatively to
all bases in the same interval. The bit chooses the perturbed character. -/
theorem of_prime_bases {p m j t : ℕ} {w : ℕ → ℤ} {ζ : (ZMod p)ˣ} (bit : Bool)
    (h : ∀ b : ℕ, b.Prime → b ≤ m →
        (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(ζ ^ (2 * w b + if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0))) :
    ∀ b : ℕ, 1 ≤ b → b ≤ m →
        (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(ζ ^ (2 * pairingInt w b +
            if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0)) := by
  intro b hb hbm
  have hbprod : (b : ZMod p) =
      ∏ q ∈ b.primeFactors, (q : ZMod p) ^ b.factorization q := by
    have hn : (∏ q ∈ b.primeFactors, q ^ b.factorization q) = b := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self (n := b) (by omega))
    simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod p)) hn.symm
  rw [hbprod, ← Finset.prod_pow, ← sum_exponents, ← coe_zpow_sum]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [pow_right_comm, h q (Nat.prime_of_mem_primeFactors hq)
    ((Nat.le_of_mem_primeFactors hq).trans hbm), zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val]

/-- A root of unity of order dividing p - 1 lies in the prime field. -/
theorem descend_root {p D : ℕ} {K : Type*} [Field K] [CharP K p]
    (hp : p.Prime) (hd : D ∣ p - 1) {η : Kˣ} (hη : IsPrimitiveRoot η D) :
    ∃ ζ : (ZMod p)ˣ, IsPrimitiveRoot ζ D ∧
      Units.map (ZMod.castHom (m := p) dvd_rfl K).toMonoidHom ζ = η := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ZMod p →+* K := ZMod.castHom dvd_rfl K
  have hx : (η : K) ∈ (⊥ : Subfield K) := by
    rw [Subfield.mem_bot_iff_pow_eq_self K p]
    have he := (hη.pow_eq_one_iff_dvd _).mpr hd
    conv_lhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ]
    rw [← Units.val_pow_eq_pow_val, he, Units.val_one, one_mul]
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hx
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp hx
  change f a = (η : K) at ha
  have ha₀ : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ha
    exact η.ne_zero ha.symm
  let ζ := Units.mk0 a ha₀
  have hζ : Units.map f.toMonoidHom ζ = η := Units.ext ha
  refine ⟨ζ, ?_, hζ⟩
  apply IsPrimitiveRoot.of_map_of_injective (f := Units.map f.toMonoidHom) _ (Units.map_injective f.injective)
  rwa [hζ]

/-- Descend the character from a residue field and extend it from prime
bases to all positive bases at most m. -/
theorem of_residue_primes {p m j t : ℕ} {w : ℕ → ℤ} {K : Type*} [Field K] [CharP K p]
    (hp : p.Prime) (hd : 2 ^ (t + 1) ∣ p - 1) (bit : Bool)
    {η : Kˣ} (hη : IsPrimitiveRoot η (2 ^ (t + 1)))
    (h : ∀ b : ℕ, b.Prime → b ≤ m →
        (b : K) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(η ^ (2 * w b + if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0))) :
    ∃ ζ : (ZMod p)ˣ, IsPrimitiveRoot ζ (2 ^ (t + 1)) ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ m →
        (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(ζ ^ (2 * pairingInt w b +
            if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ZMod p →+* K := ZMod.castHom dvd_rfl K
  obtain ⟨ζ, hζ, he⟩ := descend_root hp hd hη
  change Units.map f.toMonoidHom ζ = η at he
  refine ⟨ζ, hζ, of_prime_bases bit ?_⟩
  intro b hb hbm
  apply f.injective
  rw [map_pow, map_natCast, h b hb hbm, ← he, ← map_zpow, Units.coe_map]
  rfl

end MixedLocal

/-! ## FrobTests -/

namespace MixedLocal

open MixedSeparation

/-- The Frobenius action on the root of unity determines the exact
2-part of p - 1. -/
theorem frobenius_order {K : Type*} [Field K] {p s : ℕ} (hp : p.Prime)
    {ξ : Kˣ} (hξ : IsPrimitiveRoot ξ (2 * 2 ^ s)) (hF : ξ ^ p = -ξ) :
    (p - 1).factorization 2 = s ∧ IsPrimitiveRoot (ξ ^ (2 : ℕ)) (2 ^ s) := by
  have hv : ξ ^ (2 ^ s : ℕ) ≠ 1 := by
    rw [ne_eq, hξ.pow_eq_one_iff_dvd]
    intro hd
    have hs : 0 < (2 : ℕ) ^ s := by positivity
    have := Nat.le_of_dvd hs hd
    omega
  have hh : ξ ^ (2 ^ s : ℕ) = -1 := by
    apply Units.ext
    rw [Units.val_neg, Units.val_one]
    apply (sq_eq_one_iff.mp _).resolve_left (fun h => hv (Units.val_eq_one.mp h))
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hξ.pow_eq_one, Units.val_one]
  have hpower : ξ ^ (p - 1) = ξ ^ (2 ^ s : ℕ) := by
    apply mul_right_cancel (b := ξ)
    rw [← pow_succ, Nat.sub_add_cancel hp.pos, hF, hh, neg_mul, one_mul]
  have hprim : IsPrimitiveRoot (ξ ^ (2 : ℕ)) (2 ^ s) :=
    hξ.pow (by positivity) rfl
  have hn : p - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
  refine ⟨le_antisymm ?_ ?_, hprim⟩
  · by_contra! h
    have hdiv := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h
    rw [pow_succ'] at hdiv
    exact hv (hpower.symm.trans ((hξ.pow_eq_one_iff_dvd _).mpr hdiv))
  · rw [← Nat.prime_two.pow_dvd_iff_le_factorization hn,
        ← hprim.pow_eq_one_iff_dvd, pow_right_comm, hpower, ← pow_mul, mul_comm,
        hξ.pow_eq_one]

/-- A radical whose Frobenius multiplier is prescribed gives the corresponding
power-residue identity. -/
private lemma radical_power {K : Type*} [Field K] {p D : ℕ}
    (hp : p.Prime) (hd : D ∣ p - 1) {α γ : Kˣ} {x : K}
    (hx : (α : K) ^ D = x) (hf : α ^ p = α * γ) :
    x ^ ((p - 1) / D) = (γ : K) := by
  have h : α ^ (p - 1) = γ := by
    apply mul_left_cancel (a := α)
    rw [← pow_succ', Nat.sub_add_cancel hp.pos, hf]
  rw [← hx, ← pow_mul, Nat.mul_div_cancel' hd, ← Units.val_pow_eq_pow_val, h]

/-- Starting from the residue-field form of the Frobenius actions,
obtain the exact valuation and all local characters over the prime field. -/
theorem of_frobenius {p m j t : ℕ} {w : ℕ → ℤ} {K : Type*} [Field K] [CharP K p]
    (hp : p.Prime) (bit : Bool) {ξ : Kˣ}
    (hξ : IsPrimitiveRoot ξ (2 * 2 ^ (t + 1))) (hF : ξ ^ p = -ξ)
    (hα : ∀ q : ℕ, q.Prime → q ≤ m → ∃ α : Kˣ,
      (α : K) ^ (2 ^ (t + 1) : ℕ) = (q : K) ∧
        α ^ p = α * (ξ ^ (2 : ℕ)) ^ (2 * w q +
          if bit then (2 : ℤ) ^ t * (q.factorization j : ℤ) else 0)) :
    (p - 1).factorization 2 = t + 1 ∧
    ∃ ζ : (ZMod p)ˣ, IsPrimitiveRoot ζ (2 ^ (t + 1)) ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ m →
        (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(ζ ^ (2 * pairingInt w b +
            if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0)) := by
  obtain ⟨hv, hη⟩ := frobenius_order hp hξ hF
  have hd : 2 ^ (t + 1) ∣ p - 1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt))).mpr hv.ge
  refine ⟨hv, of_residue_primes hp hd bit hη ?_⟩
  intro q hq hqm
  obtain ⟨α, ha, hf⟩ := hα q hq hqm
  exact radical_power hp hd ha hf

end MixedLocal

/-! ## Witness -/

/-!
# From local tests to the least strong witness

The odd part of each local exponent divides the odd part of the global
exponent with an odd quotient. This preserves both signs in the test.
-/

namespace MixedWitness

open OMA.S_mo_75480

/-- A signed power congruence holds modulo a squarefree product if it holds
modulo each prime factor. -/
private theorem crt_power {S : Finset ℕ} {N b t : ℕ} (c : ℤ)
    (hN : N = ∏ p ∈ S, p) (hp : ∀ p ∈ S, p.Prime)
    (h : ∀ p ∈ S, (b : ZMod p) ^ t = (c : ZMod p)) :
    (b : ZMod N) ^ t = (c : ZMod N) := by
  have hd : (N : ℤ) ∣ (b : ℤ) ^ t - c := by
    rw [hN, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp' q hq' hne => ?_) (fun p hmem => ?_)
    · exact ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne).isCoprime
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
        sub_eq_zero]
      exact h p hmem
  rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    sub_eq_zero] at hd

/-- The odd parts inherit divisibility, with an odd quotient. -/
private theorem odd_quotient {N p s : ℕ} (hN : 1 < N)
    (hd : p - 1 ∣ N - 1) (hv : (p - 1).factorization 2 = s) :
    ∃ u : ℕ, Odd u ∧ ordCompl[2] (N - 1) = (p - 1) / 2 ^ s * u := by
  obtain ⟨v, hv'⟩ := hd
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at hv'
    omega
  refine ⟨ordCompl[2] v, Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hv0), ?_⟩
  rw [hv', Nat.ordCompl_mul, hv]

private theorem signs_distinct {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (-1 : ZMod p) ≠ 1 := by
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (by
    intro h
    exact ho.not_two_dvd_nat (by rw [h]))⟩
  exact ZMod.neg_one_ne_one

/-- Two nonempty classes of prime factors have a common pass on every
earlier base and opposite signs at the odd exponent for the target base. -/
theorem of_local_tests {A B : Finset ℕ} {N m s : ℕ} (_hm : 2 ≤ m)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hN : N = ∏ p ∈ A ∪ B, p)
    (hp : ∀ p ∈ A ∪ B, p.Prime)
    (ho : ∀ p ∈ A ∪ B, Odd p)
    (hk : ∀ p ∈ A ∪ B, p - 1 ∣ N - 1)
    (hv : ∀ p ∈ A ∪ B, (p - 1).factorization 2 = s)
    (hsmall : ∀ b : ℕ, 1 ≤ b → b < m →
      (∀ p ∈ A ∪ B, (b : ZMod p) ^ ((p - 1) / 2 ^ s) = 1) ∨
      ∃ r < s, ∀ p ∈ A ∪ B, (b : ZMod p) ^ (2 ^ r * ((p - 1) / 2 ^ s)) = -1)
    (hplus : ∀ p ∈ A, (m : ZMod p) ^ ((p - 1) / 2 ^ s) = 1)
    (hminus : ∀ p ∈ B, (m : ZMod p) ^ ((p - 1) / 2 ^ s) = -1) :
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m := by
  obtain ⟨p, hpa⟩ := hA
  obtain ⟨q, hqb⟩ := hB
  have hpS : p ∈ A ∪ B := Finset.mem_union.mpr (.inl hpa)
  have hqS : q ∈ A ∪ B := Finset.mem_union.mpr (.inr hqb)
  have hodd : Odd N := by
    rw [hN]
    exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one ho
  have hdiv : ∀ i ∈ A ∪ B, i ∣ N := by
    rw [hN]
    exact fun _ hi => Finset.dvd_prod_of_mem _ hi
  have hgt : 1 < N := lt_of_lt_of_le (hp p hpS).one_lt
    (Nat.le_of_dvd hodd.pos (hdiv p hpS))
  have hcomp : ¬ N.Prime := by
    intro hprime
    have hpn := (Nat.prime_dvd_prime_iff_eq (hp p hpS) hprime).mp (hdiv p hpS)
    have hqn := (Nat.prime_dvd_prime_iff_eq (hp q hqS) hprime).mp (hdiv q hqS)
    exact Finset.disjoint_left.mp hAB hpa (by rwa [hpn.trans hqn.symm])
  have hs : s ≤ (N - 1).factorization 2 := by
    rw [← hv p hpS]
    exact (Nat.factorization_le_iff_dvd
      (by have := (hp p hpS).one_lt; omega) (by omega)).mpr (hk p hpS) 2
  refine ⟨N, hodd, hgt, hcomp, ?_, ?_⟩
  · intro hpass
    rcases hpass with hfirst | ⟨r, _, hr⟩
    · have hq := congrArg (ZMod.castHom (hdiv q hqS) (ZMod q)) hfirst
      obtain ⟨u, hu, hdu⟩ := odd_quotient hgt (hk q hqS) (hv q hqS)
      rw [map_pow, map_natCast, map_one, hdu, pow_mul, hminus q hqb, hu.neg_one_pow] at hq
      exact signs_distinct (hp q hqS) (ho q hqS) hq
    · have hpp := congrArg (ZMod.castHom (hdiv p hpS) (ZMod p)) hr
      obtain ⟨u, _, hdu⟩ := odd_quotient hgt (hk p hpS) (hv p hpS)
      rw [map_pow, map_natCast, map_neg, map_one, mul_comm (2 ^ r), pow_mul, hdu, pow_mul,
        hplus p hpa, one_pow, one_pow] at hpp
      exact signs_distinct (hp p hpS) (ho p hpS) hpp.symm
  · intro b hb hbm
    rcases hsmall b hb hbm with hfirst | ⟨r, hr, hsecond⟩
    · left
      suffices h : (b : ZMod N) ^ (ordCompl[2] (N - 1)) = ((1 : ℤ) : ZMod N) by
        simpa only [Int.cast_one] using h
      apply crt_power 1 hN hp
      intro i hi
      obtain ⟨u, _, hdu⟩ := odd_quotient hgt (hk i hi) (hv i hi)
      rw [hdu, pow_mul, hfirst i hi, one_pow, Int.cast_one]
    · right
      refine ⟨r, hr.trans_le hs, ?_⟩
      suffices h : (b : ZMod N) ^ (2 ^ r * (ordCompl[2] (N - 1))) = ((-1 : ℤ) : ZMod N) by
        simpa only [Int.cast_neg, Int.cast_one] using h
      apply crt_power (-1) hN hp
      intro i hi
      obtain ⟨u, hu, hdu⟩ := odd_quotient hgt (hk i hi) (hv i hi)
      rw [hdu, ← mul_assoc, pow_mul, hsecond i hi, hu.neg_one_pow, Int.cast_neg, Int.cast_one]

private theorem prod_own_modulus {A : Finset ℕ} {k L : ℕ}
    (hform : ∀ p ∈ A, ∃ d : ℕ, d ∣ L ∧ p = d * k + 1) :
    (∏ p ∈ A, p) ≡ 1 [MOD k] := by
  refine Finset.prod_induction _ (fun n => n ≡ 1 [MOD k]) ?_ (Nat.ModEq.refl _) ?_
  · intro a b ha hb
    simpa only [one_mul] using ha.mul hb
  · intro p hp
    obtain ⟨d, _, h⟩ := hform p hp
    rw [h, mul_comm]
    exact Nat.ModEq.modulus_mul_add

/-- Each subset product is one modulo the common modulus and the opposite
multiplier. The two multipliers need not be relatively prime to each other. -/
theorem korselt_of_products {A B : Finset ℕ} {N k₁ k₂ L : ℕ}
    (hAB : Disjoint A B) (hN : N = ∏ p ∈ A ∪ B, p)
    (hc₁ : Nat.Coprime k₁ L) (hc₂ : Nat.Coprime k₂ L)
    (ha : ∀ p ∈ A, ∃ d : ℕ, d ∣ L ∧ p = d * k₁ + 1)
    (hb : ∀ p ∈ B, ∃ d : ℕ, d ∣ L ∧ p = d * k₂ + 1)
    (haL : (∏ p ∈ A, p) ≡ 1 [MOD L]) (hbL : (∏ p ∈ B, p) ≡ 1 [MOD L])
    (ha₂ : (∏ p ∈ A, p) ≡ 1 [MOD k₂]) (hb₁ : (∏ p ∈ B, p) ≡ 1 [MOD k₁]) :
    ∀ p ∈ A ∪ B, p - 1 ∣ N - 1 := by
  have combine : ∀ k : ℕ, (∏ p ∈ A, p) ≡ 1 [MOD k] →
      (∏ p ∈ B, p) ≡ 1 [MOD k] → k ∣ N - 1 := by
    intro k h₁ h₂
    have h := h₁.mul h₂
    rw [one_mul] at h
    rw [hN, Finset.prod_union hAB]
    exact h.symm.dvd'
  have hL := combine L haL hbL
  have h₁ := combine k₁ (prod_own_modulus ha) hb₁
  have h₂ := combine k₂ ha₂ (prod_own_modulus hb)
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · obtain ⟨d, hd, heq⟩ := ha p h
    rw [heq, Nat.add_sub_cancel]
    exact (mul_dvd_mul hd (dvd_refl k₁)).trans (hc₁.symm.mul_dvd_of_dvd_of_dvd hL h₁)
  · obtain ⟨d, hd, heq⟩ := hb p h
    rw [heq, Nat.add_sub_cancel]
    exact (mul_dvd_mul hd (dvd_refl k₂)).trans (hc₂.symm.mul_dvd_of_dvd_of_dvd hL h₂)

/-- The two subset products and their local tests give the desired witness. -/
theorem of_mixed_products {A B : Finset ℕ} {m s k₁ k₂ L : ℕ} (hm : 2 ≤ m)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hc₁ : Nat.Coprime k₁ L) (hc₂ : Nat.Coprime k₂ L)
    (ha : ∀ p ∈ A, ∃ d : ℕ, d ∣ L ∧ p = d * k₁ + 1)
    (hb : ∀ p ∈ B, ∃ d : ℕ, d ∣ L ∧ p = d * k₂ + 1)
    (haL : (∏ p ∈ A, p) ≡ 1 [MOD L]) (hbL : (∏ p ∈ B, p) ≡ 1 [MOD L])
    (ha₂ : (∏ p ∈ A, p) ≡ 1 [MOD k₂]) (hb₁ : (∏ p ∈ B, p) ≡ 1 [MOD k₁])
    (hp : ∀ p ∈ A ∪ B, p.Prime) (ho : ∀ p ∈ A ∪ B, Odd p)
    (hv : ∀ p ∈ A ∪ B, (p - 1).factorization 2 = s)
    (hsmall : ∀ b : ℕ, 1 ≤ b → b < m →
      (∀ p ∈ A ∪ B, (b : ZMod p) ^ ((p - 1) / 2 ^ s) = 1) ∨
      ∃ r < s, ∀ p ∈ A ∪ B, (b : ZMod p) ^ (2 ^ r * ((p - 1) / 2 ^ s)) = -1)
    (hplus : ∀ p ∈ A, (m : ZMod p) ^ ((p - 1) / 2 ^ s) = 1)
    (hminus : ∀ p ∈ B, (m : ZMod p) ^ ((p - 1) / 2 ^ s) = -1) :
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  of_local_tests hm hA hB hAB rfl hp ho
    (korselt_of_products hAB rfl hc₁ hc₂ ha hb haL hbL ha₂ hb₁) hv hsmall hplus hminus

end MixedWitness

/-! ## Bridge -/

namespace Mixed

open MixedSeparation Finset OMA.S_mo_75480

/-- Specified power-residue conditions on the bases up to m.
The sign of the perturbation is irrelevant modulo 2^(t+1). -/
def ClassAt (m j t : ℕ) (w : ℕ → ℤ) (bit : Bool) (p : ℕ) : Prop :=
  m < p ∧ (p - 1).factorization 2 = t + 1 ∧
    ∃ ζ : (ZMod p)ˣ, IsPrimitiveRoot ζ (2 ^ (t + 1)) ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ m →
        (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(ζ ^ (2 * pairingInt w b + if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0))

variable {m j t p : ℕ} {w : ℕ → ℤ} {bit : Bool}

theorem ClassAt.all_bases (hc : ClassAt m j t w bit p) :
    ∃ ζ : (ZMod p)ˣ, IsPrimitiveRoot ζ (2 ^ (t + 1)) ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ m →
        (b : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) =
          ↑(ζ ^ (2 * pairingInt w b + if bit then (2 : ℤ) ^ t * (b.factorization j : ℤ) else 0)) := hc.2.2

theorem class_disjoint (hm : 2 ≤ m)
    (hzero : 2 * pairingInt w m = 0)
    (hhalf : 2 * pairingInt w m + 2 ^ t * (m.factorization j : ℤ) ≡
      2 ^ t [ZMOD 2 ^ (t + 1)])
    (h₁ : ClassAt m j t w false p) (h₂ : ClassAt m j t w true p) : False := by
  obtain ⟨_,_,ha⟩ := h₁.all_bases
  obtain ⟨ζ,hζ,hb⟩ := h₂.all_bases
  have he : (m : ZMod p) ^ ((p - 1) / 2 ^ (t + 1)) = 1 := by
    rw [ha m (by omega) le_rfl]
    simp [hzero]
  have h := hb m (by omega) le_rfl
  rw [he, if_pos rfl] at h
  have hd := (hζ.zpow_eq_one_iff_dvd _).mp (Units.val_eq_one.mp h.symm)
  push_cast at hd
  rw [hhalf.dvd_iff] at hd
  exact (Nat.not_succ_le_self t)
    ((pow_dvd_pow_iff (by norm_num : (2 : ℤ) ≠ 0) (by norm_num [Int.isUnit_iff])).mp hd)

/-- Construct one witness once both classes have enough primes. -/
theorem witness_of_pools (hm : 2 ≤ m)
    (hzero : 2 * pairingInt w m = 0)
    (hhalf : 2 * pairingInt w m + 2 ^ t * (m.factorization j : ℤ) ≡
      2 ^ t [ZMOD 2 ^ (t + 1)])
    (hstable : ∀ b : ℕ, 1 ≤ b → b < m → ∀ r : ℕ,
        ((2 : ℤ) ^ r ∣ 2 * pairingInt w b ↔
          (2 : ℤ) ^ r ∣ 2 * pairingInt w b + 2 ^ t * (b.factorization j : ℤ)))
    (q : Scale) (U : Pool q (ClassAt m j t w false))
    (V : Pool q (ClassAt m j t w true)) :
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m := by
  obtain ⟨k,hk,l,hl,A,B,hA,hB,ha,hb,haL,hbL,hal,hbk⟩ := select U V
  have cA (p) (h : p ∈ A) := (U.primes k hk p (ha h)).2.2.2.2
  have cB (p) (h : p ∈ B) := (V.primes l hl p (hb h)).2.2.2.2
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun {p} h₁ h₂ =>
    class_disjoint hm hzero hhalf (cA p h₁) (cB p h₂)
  have hp (p) (h : p ∈ A ∪ B) : Nat.Prime p := by
    rcases mem_union.mp h with h|h
    · exact (U.primes k hk p (ha h)).1
    · exact (V.primes l hl p (hb h)).1
  have hc (p) (h : p ∈ A ∪ B) : ClassAt m j t w (decide (p ∈ B)) p := by
    by_cases hx : p ∈ B
    · simpa [hx] using cB p hx
    · simpa [hx] using cA p ((mem_union.mp h).resolve_right hx)
  have ho (p) (h : p ∈ A ∪ B) : Odd p :=
    (hp p h).odd_of_ne_two (ne_of_gt (hm.trans_lt (hc p h).1))
  obtain ⟨hsmall,hplus,hminus⟩ := MixedLocal.local_tests hm hd hp hzero hhalf hstable
    (fun p h => by simpa only [decide_eq_true_eq] using (hc p h).all_bases)
  exact MixedWitness.of_mixed_products hm hA hB hd (U.coprime k hk) (V.coprime l hl)
    (fun p h => (U.primes k hk p (ha h)).2.2.2.1)
    (fun p h => (V.primes l hl p (hb h)).2.2.2.1) haL hbL hal hbk hp ho
    (fun p h => (hc p h).2.1) hsmall hplus hminus

/-- A simultaneous supply of the two prime classes suffices uniformly in m. -/
theorem from_prime_supply
    (supply : ∀ (m j t : ℕ) (w : ℕ → ℤ), 2 ≤ m → j ∈ m.primeFactors → 2 ≤ t →
      ∃ q : Scale, ∀ bit : Bool, Nonempty (Pool q (ClassAt m j t w bit))) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m := by
  intro m hm hn
  obtain ⟨w,j,t,hj,ht,hzero,hhalf,hstable⟩ := two_weights hm hn
  obtain ⟨q,hq⟩ := supply m j t w hm hj ht
  obtain ⟨U⟩ := hq false
  obtain ⟨V⟩ := hq true
  exact witness_of_pools hm hzero hhalf hstable q U V

end Mixed

/-! ## Incidence -/

namespace Mixed
open Finset
open scoped Classical

/-- A finite test for a set of primes in a family of progressions. -/
noncomputable def hits (q : Scale) (C : ℕ → Prop) (D : Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact D.filter fun d => Nat.Prime (d*k+1) ∧ d*k+1 ≤ q.X^2 ∧
    Nat.Coprime (d*k+1) q.L ∧ C (d*k+1)

/-- This statement only counts primes, without demanding compatible
subsets or any primality-test witnesses. -/
def Count (q : Scale) (C : ℕ → Prop) : Prop :=
  ∃ (D I : Finset ℕ) (h : ℕ),
    (∀ d ∈ D, d ∣ q.L) ∧ I.card ≤ q.b.choose q.t ∧
    (∀ k ∈ I, 0 < k ∧ k.primeFactors.card ≤ q.u ∧ k ≤ q.c*h ∧ Nat.Coprime k q.L) ∧
    I.card * (q.r*q.b) + 4 * (h * (1 + q.limit)) * D.card <
      ∑ k ∈ I, (hits q C D k).card

private theorem large_fibres (I : Finset ℕ) (f : ℕ → ℕ) (n a d : ℕ)
    (hf : ∀ k ∈ I, f k ≤ d)
    (hb : I.card * n + a*d < ∑ k ∈ I, f k) :
    a < (I.filter fun k => n ≤ f k).card := by
  by_contra! h
  apply hb.not_ge
  calc
    ∑ k ∈ I, f k ≤ ∑ k ∈ I, (n + if n ≤ f k then d else 0) := by
      apply sum_le_sum
      intro k hk
      have := hf k hk
      split <;> omega
    _ = I.card * n + (I.filter fun k => n ≤ f k).card * d := by
      rw [sum_add_distrib, ← sum_filter]
      simp
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right d h) _

theorem pool_of_count {q : Scale} {C E : ℕ → Prop}
    (hc : Count q C) (hce : ∀ p, p.Prime → C p → E p) :
    Nonempty (Pool q E) := by
  obtain ⟨D,I,h,hd,hcap,hi,hmass⟩ := hc
  let K := I.filter (fun k => q.r*q.b ≤ (hits q C D k).card)
  have hK : 4 * (h * (1 + q.limit)) < K.card :=
    large_fibres I (fun k => (hits q C D k).card) _ _ _
      (fun k _ => card_filter_le _ _) hmass
  have hkk (k) (hk : k ∈ K) := hi k (mem_filter.mp hk).1
  let P := fun k => (hits q C D k).image fun d => d*k+1
  refine ⟨⟨K, h, hK, (card_filter_le _ _).trans hcap, ?_, ?_, ?_, P, ?_, ?_⟩⟩
  · exact fun k hk => ⟨(hkk k hk).1,(hkk k hk).2.1⟩
  · exact fun k hk => (hkk k hk).2.2.1
  · exact fun k hk => (hkk k hk).2.2.2
  · intro k hk
    have hpos := (hkk k hk).1
    have hin : Function.Injective (fun d : ℕ => d*k+1) := fun _ _ he =>
      Nat.eq_of_mul_eq_mul_right hpos (Nat.add_right_cancel he)
    unfold P
    rw [card_image_of_injective _ hin]
    exact (mem_filter.mp hk).2
  · intro k _ p hp
    obtain ⟨d,hmem,rfl⟩ := mem_image.mp hp
    unfold hits at hmem
    obtain ⟨hD,hpr,hsize,hcop,hc'⟩ := mem_filter.mp hmem
    exact ⟨hpr,hsize,hcop,⟨d,hd d hD,rfl⟩,hce _ hpr hc'⟩

end Mixed

/-! ## KummerRat -/

namespace MixedRat

/-- An integral product equal to a rational power determines the exponents
through the absolute value of the reduced numerator. -/
theorem exponent_dvd {ι : Type*} [Fintype ι] (p u : ι → ℕ) (D : ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (x : ℚ)
    (hx : (∏ i, (p i : ℚ) ^ (2 * u i)) = x ^ D) (i : ι) :
    D ∣ 2 * u i := by
  have hx' : ((∏ j, p j ^ (2 * u j) : ℕ) : ℚ) = x ^ D := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hx
  have heq : (∏ j, p j ^ (2 * u j) : ℕ) = x.num.natAbs ^ D := by
    simpa only [Rat.num_natCast, Int.natAbs_natCast, Rat.num_pow, Int.natAbs_pow] using
      congrArg (fun r : ℚ => r.num.natAbs) hx'
  have hval : (∏ j, p j ^ (2 * u j)).factorization (p i) = 2 * u i := by
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero),
        Finset.sum_eq_single i]
    · exact Nat.factorization_pow_self (hp i)
    · intro j _ hji
      rw [(hp j).factorization_pow, Finsupp.single_eq_of_ne (hi.ne hji.symm)]
    · simp
  rw [← hval, heq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

end MixedRat

/-! ## CycloMove -/

namespace MixedCyclo

/-- For D divisible by eight, the automorphism of the cyclotomic field
given by the power 1 + D/2 extends to the ambient Galois extension.
Its square takes a primitive (2D)-th root of unity to its negative. -/
theorem exists_sq_neg {D : ℕ} (hD : 0 < D) (h8 : 8 ∣ D)
    {K : Type*} [Field K] [CharZero K] [alg : Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ (2 * D)) :
    ∃ τ : Gal(K/ℚ), (τ * τ) ζ = -ζ := by
  obtain ⟨m, rfl⟩ := h8
  have hn : 0 < 2 * (8 * m) := by omega
  have hc : Nat.Coprime (1 + 4 * m) (2 * (8 * m)) := by
    have h : Nat.Coprime (1 + 4 * m) (4 * m) :=
      Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
    exact (h.pow_right 2).of_dvd_right ⟨m, by ring⟩
  have hζ' := hζ.pow_of_coprime _ hc
  have hmin : minpoly ℚ (ζ ^ (1 + 4 * m)) = minpoly ℚ ζ := by
    rw [Subsingleton.elim alg DivisionRing.toRatAlgebra]
    exact (Polynomial.cyclotomic_eq_minpoly_rat hζ' hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hζ hn)
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root'
    (x := ζ ^ (1 + 4 * m)) (IsAlgebraic.of_finite ℚ ζ)
    (by rw [← hmin, minpoly.aeval])
  have hneg : ζ ^ (8 * m) = -1 :=
    (hζ.pow hn (Nat.mul_comm 2 (8 * m))).eq_neg_one_of_two_right
  refine ⟨τ, ?_⟩
  rw [AlgEquiv.mul_apply, hτ, map_pow, hτ, ← pow_mul,
    show (1 + 4 * m) * (1 + 4 * m) = 2 * (8 * m) * m + (8 * m + 1) by ring,
    pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_succ, hneg, neg_one_mul]

/-- Inversion of roots of unity extends to a Galois automorphism. -/
theorem exists_inv {D : ℕ} (hD : 0 < D)
    {K : Type*} [Field K] [CharZero K] [alg : Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ (2 * D)) :
    ∃ τ : Gal(K/ℚ), τ ζ = ζ⁻¹ := by
  have hn : 0 < 2 * D := by omega
  have hmin : minpoly ℚ (ζ⁻¹) = minpoly ℚ ζ := by
    rw [Subsingleton.elim alg DivisionRing.toRatAlgebra]
    exact (Polynomial.cyclotomic_eq_minpoly_rat hζ.inv hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hζ hn)
  exact minpoly.exists_algEquiv_of_root'
    (x := ζ⁻¹) (IsAlgebraic.of_finite ℚ ζ)
    (by rw [← hmin, minpoly.aeval])

end MixedCyclo

/-! ## KummerOrthogonality -/

/-! Orthogonality for a finite family of characters with bounded exponent. -/

namespace MixedKummer
open Finset

variable {ι G K : Type*} [Fintype ι] [Group G] [Fintype G] [Field K] [CharZero K]

/-- A tuple is attained simultaneously if it respects every multiplicative
relation between the characters. -/
theorem simultaneous {D : ℕ} (hD : 0 < D)
    (χ : G → ι → K) (hmul : ∀ g s i, χ (g * s) i = χ g i * χ s i)
    (hχ : ∀ g i, χ g i ^ D = 1)
    (c : ι → K) (hc : ∀ i, c i ^ D = 1)
    (hrel : ∀ u : ι → Fin D,
      (∀ g, ∏ i, χ g i ^ (u i).val = 1) → ∏ i, c i ^ (u i).val = 1) :
    ∃ g, ∀ i, χ g i = c i := by
  classical
  let Z := fun g (u : ι → Fin D) => ∏ i, (χ g i / c i) ^ (u i).val
  let good := fun u : ι → Fin D => ∀ g, ∏ i, χ g i ^ (u i).val = 1
  have hcol (u : ι → Fin D) :
      (∑ g, Z g u) = if good u then (Fintype.card G : K) else 0 := by
    split_ifs with hu
    · have hz (g : G) : Z g u = 1 := by
        dsimp [Z]
        simp_rw [div_pow]
        rw [prod_div_distrib, hu g, hrel u hu, div_one]
      simp [hz]
    · unfold good at hu
      push Not at hu
      obtain ⟨s, hs⟩ := hu
      have he : (∏ i, χ s i ^ (u i).val) * (∑ g, Z g u) = ∑ g, Z g u := by
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun g => ?_
        change _ = Z (s * g) u
        unfold Z
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        rw [hmul, mul_div_assoc, mul_pow]
      exact (mul_eq_mul_right_iff.mp (he.trans (one_mul _).symm)).resolve_left hs
  have hex : (univ.filter good).Nonempty := by
    refine ⟨fun _ => ⟨0, hD⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro g
    simp
  have hsum : (∑ u, ∑ g, Z g u) ≠ 0 := by
    simp_rw [hcol]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hex).ne')
      (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  by_contra! hmiss
  apply hsum
  rw [sum_comm]
  apply sum_eq_zero
  intro g _
  obtain ⟨i, hi⟩ := hmiss g
  let f := fun j (n : Fin D) => (χ g j / c j) ^ n.val
  change (∑ u : ι → Fin D, ∏ j, f j (u j)) = 0
  rw [← Fintype.prod_sum f]
  refine prod_eq_zero (mem_univ i) ?_
  have hc0 : c i ≠ 0 := by
    intro he
    simpa [he, zero_pow hD.ne'] using hc i
  have h1 : χ g i / c i - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hi ((div_eq_one_iff_eq hc0).mp h))
  change (∑ n : Fin D, (χ g i / c i) ^ n.val) = 0
  rw [Fin.sum_univ_eq_sum_range (fun n => (χ g i / c i) ^ n)]
  apply (mul_eq_zero.mp _).resolve_right h1
  rw [geom_sum_mul, div_pow, hχ, hc, div_one, sub_self]

end MixedKummer

/-! ## KummerRelations -/

/-! Relations among radicals in an even cyclotomic extension. -/

namespace MixedKummer
open Finset

variable {K ι : Type*} [Field K] [Algebra ℚ K] {D : ℕ} {ζ : K}

/-- Every automorphism fixing the cyclotomic generator fixes all Dth roots of unity. -/
theorem fixes_unity (hD : 0 < D) (hζ : IsPrimitiveRoot ζ (2 * D))
    (σ : Gal(K/ℚ)) (hs : σ ζ = ζ) (y : K) (hy : y ^ D = 1) : σ y = y := by
  have : NeZero D := ⟨hD.ne'⟩
  have hz : IsPrimitiveRoot (ζ ^ 2) D := hζ.pow (by omega) rfl
  obtain ⟨j, _, hj⟩ := hz.eq_pow_of_pow_eq_one hy
  rw [← hj, map_pow, map_pow, hs]

/-- Galois conjugates of an element fixed by the cyclotomic stabilizer
commute with inversion on the cyclotomic generator. -/
theorem commute_inversion (hD : 0 < D) (hζ : IsPrimitiveRoot ζ (2 * D))
    (ρ : Gal(K/ℚ)) (hρ : ρ ζ = ζ⁻¹) {x : K}
    (hfix : ∀ σ : Gal(K/ℚ), σ ζ = ζ → σ x = x)
    (σ : Gal(K/ℚ)) : ρ (σ x) = σ (ρ x) := by
  have : NeZero (2 * D) := ⟨by omega⟩
  have h : (σ ζ) ^ (2 * D) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one h
  have hh : ρ (σ ζ) = σ (ρ ζ) := by
    rw [hρ, map_inv₀, ← hj, map_pow, hρ, inv_pow]
  have he := hfix ((σ * ρ).symm * (ρ * σ)) (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hh]
    exact (σ * ρ).symm_apply_apply ζ)
  rw [AlgEquiv.mul_apply] at he
  exact (σ * ρ).symm.injective (he.trans ((σ * ρ).symm_apply_apply x).symm)

variable [FiniteDimensional ℚ K] [IsGalois ℚ K]

/-- If a monomial lies in the cyclotomic field and its Dth power is rational,
multiplying it by its conjugate yields a rational number. No choice of real
branches for the radicals is required. -/
theorem rational_product (hD : 0 < D) (hζ : IsPrimitiveRoot ζ (2 * D))
    (ρ : Gal(K/ℚ)) (hρ : ρ ζ = ζ⁻¹) {x : K} (hx : x ≠ 0)
    (hfix : ∀ σ : Gal(K/ℚ), σ ζ = ζ → σ x = x)
    (hpow : ∀ σ : Gal(K/ℚ), σ (x ^ D) = x ^ D) :
    ∃ q : ℚ, algebraMap ℚ K q = ρ x * x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (ρ x * x)).mpr
  intro σ
  have : NeZero D := ⟨hD.ne'⟩
  have hz : IsPrimitiveRoot (ζ ^ 2) D := hζ.pow (by omega) rfl
  have hr : (σ x / x) ^ D = 1 := by
    rw [div_pow, ← map_pow, hpow, div_self (pow_ne_zero _ hx)]
  obtain ⟨j, _, hj⟩ := hz.eq_pow_of_pow_eq_one hr
  have hinv : ρ (σ x / x) = (σ x / x)⁻¹ := by
    rw [← hj, map_pow, map_pow, hρ, inv_pow, inv_pow]
  rw [map_div₀, commute_inversion hD hζ ρ hρ hfix σ, inv_div] at hinv
  have hs : σ x ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hx
  have ht : ρ x ≠ 0 := (map_ne_zero_iff ρ ρ.injective).mpr hx
  rw [map_mul, (div_eq_div_iff ht hs).mp hinv, mul_comm]

variable [Fintype ι] [CharZero K]

/-- All fixed monomials have exponents divisible by D after doubling. -/
theorem fixed_monomial (hD : 0 < D) (hζ : IsPrimitiveRoot ζ (2 * D))
    (ρ : Gal(K/ℚ)) (hρ : ρ ζ = ζ⁻¹)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (α : ι → K) (hα : ∀ i, α i ^ D = (p i : K))
    (u : ι → ℕ)
    (hfix : ∀ σ : Gal(K/ℚ), σ ζ = ζ → σ (∏ i, α i ^ u i) = ∏ i, α i ^ u i)
    (i : ι) : D ∣ 2 * u i := by
  let x := ∏ i, α i ^ u i
  have hpow : x ^ D = ∏ i, (p i : K) ^ u i := by
    unfold x
    rw [← prod_pow]
    apply prod_congr rfl
    intro j _
    rw [← pow_mul, Nat.mul_comm, pow_mul, hα]
  have hx : x ≠ 0 := by
    intro h
    have hne : (∏ i, (p i : K) ^ u i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp j).ne_zero)
    exact hne (by rw [← hpow, h, zero_pow hD.ne'])
  have hrat (σ : Gal(K/ℚ)) : σ (x ^ D) = x ^ D := by
    simp only [hpow, map_prod, map_pow, map_natCast]
  obtain ⟨q, hq⟩ := rational_product hD hζ ρ hρ hx hfix hrat
  refine MixedRat.exponent_dvd p u D hp hi q ?_ i
  apply (algebraMap ℚ K).injective
  rw [map_pow, hq, mul_pow, ← map_pow, hrat, hpow, ← sq, ← prod_pow, map_prod]
  apply prod_congr rfl
  intro j _
  rw [map_pow, map_natCast, ← pow_mul, Nat.mul_comm]

end MixedKummer

/-! ## Kummer -/

/-! Simultaneous realization of all even exponent vectors. -/

namespace MixedKummer
open Finset

/-- Given distinct prime radicands, the required even powers can be prescribed
while the cyclotomic generator changes sign. The ambient finite Galois field
can be any field containing the indicated roots. -/
theorem realize {ι K : Type*} [Fintype ι] [Field K] [CharZero K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] {D : ℕ} (hD : 0 < D) (h8 : 8 ∣ D)
    (ζ : K) (hζ : IsPrimitiveRoot ζ (2 * D))
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (α : ι → K) (hα : ∀ i, α i ^ D = (p i : K))
    (e : ι → ℕ) (he : ∀ i, Even (e i)) :
    ∃ σ : Gal(K/ℚ), σ ζ = -ζ ∧ ∀ i, σ (α i) = (ζ ^ 2) ^ e i * α i := by
  classical
  obtain ⟨ρ, hρ⟩ := MixedCyclo.exists_inv hD ζ hζ
  obtain ⟨τ, hτ⟩ := MixedCyclo.exists_sq_neg hD h8 ζ hζ
  have hz : IsPrimitiveRoot (ζ ^ 2) D := hζ.pow (by omega) rfl
  have hne (i : ι) : α i ≠ 0 := by
    intro heq
    exact (Nat.cast_ne_zero.mpr (hp i).ne_zero : (p i : K) ≠ 0)
      (by rw [← hα i, heq, zero_pow hD.ne'])
  let R := fun (σ : Gal(K/ℚ)) i => σ (α i) / α i
  have hR (σ : Gal(K/ℚ)) (i : ι) : R σ i ^ D = 1 := by
    unfold R
    rw [div_pow, ← map_pow, hα, map_natCast, div_self (Nat.cast_ne_zero.mpr (hp i).ne_zero)]
  have hrmul (σ s : Gal(K/ℚ)) (hs : σ ζ = ζ) (i : ι) :
      R (σ * s) i = R σ i * R s i := by
    have hf := fixes_unity hD hζ σ hs _ (hR s i)
    have hsn : σ (α i) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hne i)
    rw [← hf]
    unfold R
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp [hne i]
  let H := MulAction.stabilizer (Gal(K/ℚ)) ζ
  let χ := fun (σ : H) => R σ.val
  let c := fun i => (ζ ^ 2) ^ e i / R (τ * τ) i
  have hc (i : ι) : c i ^ D = 1 := by
    unfold c
    rw [div_pow, hR, div_one, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hrel (u : ι → Fin D) (hu : ∀ σ, ∏ i, χ σ i ^ (u i).val = 1) :
      ∏ i, c i ^ (u i).val = 1 := by
    let x := ∏ i, α i ^ (u i).val
    have hx : x ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hne j)
    have hmono (σ : Gal(K/ℚ)) :
        (∏ i, R σ i ^ (u i).val) = σ x / x := by
      simp only [R, x, div_pow, prod_div_distrib, map_prod, map_pow]
    have hfix (σ : Gal(K/ℚ)) (hs : σ ζ = ζ) : σ x = x := by
      apply (div_eq_one_iff_eq hx).mp
      rw [← hmono]
      exact hu ⟨σ, hs⟩
    have hd := fixed_monomial hD hζ ρ hρ p hp hi α hα (fun i => (u i).val) hfix
    have hsign : (τ x / x) ^ 2 = 1 := by
      rw [← hmono, ← prod_pow]
      apply prod_eq_one
      intro i _
      obtain ⟨q, hq⟩ := hd i
      rw [← pow_mul, Nat.mul_comm, hq, pow_mul, hR, one_pow]
    have htx : (τ * τ) x = x := by
      rw [AlgEquiv.mul_apply]
      rcases sq_eq_one_iff.mp hsign with h | h
      · rw [(div_eq_one_iff_eq hx).mp h, (div_eq_one_iff_eq hx).mp h]
      · have heq := (div_eq_iff hx).mp h
        rw [neg_one_mul] at heq
        rw [heq, map_neg, heq, neg_neg]
    unfold c
    simp_rw [div_pow]
    rw [prod_div_distrib, hmono, htx, div_self hx, div_one]
    apply prod_eq_one
    intro i _
    rw [← pow_mul]
    apply (hz.pow_eq_one_iff_dvd _).mpr
    obtain ⟨v, hv⟩ := he i
    rw [hv, ← two_mul, mul_comm 2 v, mul_assoc]
    exact dvd_mul_of_dvd_right (hd i) _
  obtain ⟨g, hg⟩ := simultaneous hD χ
    (fun σ s i => hrmul σ.val s.val σ.property i) (fun σ => hR σ.val) c hc hrel
  have hgz : g.val ζ = ζ := g.property
  refine ⟨g.val * (τ * τ), by rw [AlgEquiv.mul_apply, hτ, map_neg, hgz], ?_⟩
  intro i
  apply (div_eq_iff (hne i)).mp
  change R (g.val * (τ * τ)) i = _
  rw [hrmul _ _ hgz]
  exact (eq_div_iff (show R (τ * τ) i ≠ 0 from
    div_ne_zero ((map_ne_zero_iff _ (τ * τ).injective).mpr (hne i)) (hne i))).mp (hg i)

end MixedKummer

/-! ## RadicalField -/

namespace MixedRadical

open Polynomial

private theorem root_of_dvd {f g : ℚ[X]} (hf : f ≠ 0) (hd : g ∣ f) (hg : g.natDegree ≠ 0) :
    ∃ x : f.SplittingField, (g.map (algebraMap ℚ f.SplittingField)).eval x = 0 := by
  have hs := (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf) (Polynomial.map_dvd _ hd)
  exact hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rwa [natDegree_map]))

/-- A single finite Galois extension contains all prescribed radicals and
a primitive root of unity of twice the radical degree. -/
theorem exists_field {ι : Type} [Fintype ι] (p : ι → ℕ) {D : ℕ} (hD : 0 < D) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (ζ : K) (α : ι → K), IsPrimitiveRoot ζ (2 * D) ∧ ∀ i, α i ^ D = (p i : K) := by
  let g : ι → ℚ[X] := fun i => X ^ D - C (p i : ℚ)
  let f := cyclotomic (2 * D) ℚ * ∏ i, g i
  have hf : f ≠ 0 := mul_ne_zero (cyclotomic_ne_zero _ _)
    (Finset.prod_ne_zero_iff.mpr fun i _ => X_pow_sub_C_ne_zero hD _)
  let K := f.SplittingField
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  have hG : IsGalois ℚ K := {to_normal := SplittingField.instNormal f}
  have h2D : 0 < 2 * D := Nat.mul_pos (by decide) hD
  have hd : cyclotomic (2 * D) ℚ ∣ f := dvd_mul_right _ _
  obtain ⟨ζ, hζ⟩ := root_of_dvd hf hd (by
    rw [natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr h2D).ne')
  rw [map_cyclotomic] at hζ
  have hα : ∀ i, ∃ a : K, a ^ D = (p i : K) := by
    intro i
    have hi : g i ∣ f :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem g (Finset.mem_univ i)) _
    obtain ⟨a, ha⟩ := root_of_dvd hf hi (by
      dsimp [g]
      rw [natDegree_X_pow_sub_C]
      exact hD.ne')
    refine ⟨a, ?_⟩
    simpa [g, sub_eq_zero] using ha
  choose α hα using hα
  exact ⟨K, inferInstance, hK, hG, ζ, α,
    (isRoot_cyclotomic_iff_charZero h2D).mp hζ, hα⟩

end MixedRadical

/-! ## Realize -/

/-! Two prescribed Galois actions on one number field. -/

namespace MixedKummer

/-- An even integral target has an even natural representative modulo
the next power of two. -/
private theorem even_representative (t : ℕ) (ht : 2 ≤ t)
    (w : ℤ) (a : ℕ) (bit : Bool) :
    ∃ e : ℕ, Even e ∧ (e : ℤ) ≡ 2 * w +
      (if bit then (2 : ℤ) ^ t * a else 0) [ZMOD 2 ^ (t + 1)] := by
  let v := w + if bit then (2 : ℤ) ^ (t - 1) * a else 0
  have he : 2 * v = 2 * w + (if bit then (2 : ℤ) ^ t * a else 0) := by
    dsimp [v]
    rw [mul_add]
    split
    · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    · simp
  refine ⟨2 * (v % 2 ^ t).toNat, even_two_mul _, ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg
    (Int.emod_nonneg v (by positivity)), ← he, pow_succ']
  exact (Int.mod_modEq v (2 ^ t)).mul_left'

/-- Both exponent vectors are realized in one finite Galois extension. -/
theorem realize_both (m j t : ℕ) (ht : 2 ≤ t) (w : ℕ → ℤ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      ∀ bit : Bool, ∃ (σ : Gal(K/ℚ)) (ξ : K),
        IsPrimitiveRoot ξ (2 * 2 ^ (t + 1)) ∧ σ ξ = -ξ ∧
        (∀ q : ℕ, q.Prime → q ≤ m → ∃ (α : K) (e : ℕ),
          α ^ (2 ^ (t + 1) : ℕ) = q ∧ σ α = (ξ ^ 2) ^ e * α ∧
          (e : ℤ) ≡ 2 * w q +
            (if bit then (2 : ℤ) ^ t * q.factorization j else 0) [ZMOD 2 ^ (t + 1)]) := by
  classical
  let P := (Finset.range (m + 1)).filter Nat.Prime
  let p : ↥P → ℕ := Subtype.val
  have hp (i : ↥P) : (p i).Prime := (Finset.mem_filter.mp i.property).2
  have hi : Function.Injective p := Subtype.val_injective
  have hD : 0 < (2 : ℕ) ^ (t + 1) := by positivity
  have h8 : 8 ∣ (2 : ℕ) ^ (t + 1) := pow_dvd_pow 2 (show 3 ≤ t + 1 by omega)
  obtain ⟨K, hK, hN, hG, ξ, α, hξ, hα⟩ := MixedRadical.exists_field p hD
  refine ⟨K, hK, hN, hG, ?_⟩
  intro bit
  choose e he hmod using fun i : ↥P =>
    even_representative t ht (w (p i)) ((p i).factorization j) bit
  obtain ⟨σ, hσ, hs⟩ := realize hD h8 ξ hξ p hp hi α hα e he
  refine ⟨σ, ξ, hξ, hσ, ?_⟩
  intro q hq hqm
  let i : ↥P := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩⟩
  exact ⟨α i, e i, hα i, hs i, hmod i⟩

end MixedKummer

/-! ## Move -/

namespace MixedCyclo

private theorem iter_action {K : Type*} [Field K] [Algebra ℚ K] {σ : Gal(K/ℚ)}
    {x c : K} (hc : σ c = c) (hx : σ x = c * x) (u : ℕ) :
    (σ ^ u) x = c ^ u * x := by
  induction u with
  | zero => rw [pow_zero, AlgEquiv.one_apply, pow_zero, one_mul]
  | succ u ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, hx, ← mul_assoc, pow_succ]

/-- Raising the automorphism to an odd power preserves the prescribed exponents
after replacing the primitive root of unity by the same odd power. -/
theorem action_pow {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    {σ : Gal(K/ℚ)} {D : ℕ} (hDpow : ∃ t : ℕ, D = 2 ^ t) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * D)) (hσ : σ ζ = -ζ) (u : ℕ) (hu : Odd u) :
    ∃ ξ : K, IsPrimitiveRoot ξ (2 * D) ∧ (σ ^ u) ξ = -ξ ∧
      ∀ (α : K) (e : ℕ), σ α = (ζ ^ 2) ^ e * α → (σ ^ u) α = (ξ ^ 2) ^ e * α := by
  have hc : Nat.Coprime u (2 * D) := by
    obtain ⟨t, rfl⟩ := hDpow
    rw [← pow_succ']
    exact (Nat.coprime_two_right.mpr hu).pow_right _
  refine ⟨ζ ^ u, hζ.pow_of_coprime _ hc, ?_, ?_⟩
  · have h := iter_action (σ := σ) (c := -1) (x := ζ)
      (by rw [map_neg, map_one]) (by rw [neg_one_mul, hσ]) u
    rw [map_pow, h, hu.neg_one_pow, neg_one_mul, hu.neg_pow]
  · intro α e hα
    have hc' : σ ((ζ ^ 2) ^ e) = (ζ ^ 2) ^ e := by rw [map_pow, map_pow, hσ, neg_sq]
    rw [iter_action hc' hα, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2
    ring

/-- Conjugating the odd power transports the action to the corresponding
conjugate radicals, preserving their rational powers. -/
theorem action_conj_pow {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    {σ : Gal(K/ℚ)} {D : ℕ} (hDpow : ∃ t : ℕ, D = 2 ^ t) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * D)) (hσ : σ ζ = -ζ) (u : ℕ) (hu : Odd u)
    (τ : Gal(K/ℚ)) :
    ∃ ξ : K, IsPrimitiveRoot ξ (2 * D) ∧ (τ * σ ^ u * τ⁻¹) ξ = -ξ ∧
      ∀ (α : K) (e p : ℕ), σ α = (ζ ^ 2) ^ e * α → α ^ D = (p : K) →
        (τ * σ ^ u * τ⁻¹) (τ α) = (ξ ^ 2) ^ e * τ α ∧ (τ α) ^ D = (p : K) := by
  obtain ⟨ξ, hξ, hneg, hact⟩ := action_pow hDpow hζ hσ u hu
  have hconj (x : K) : (τ * σ ^ u * τ⁻¹) (τ x) = τ ((σ ^ u) x) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, show τ⁻¹ (τ x) = x from τ.symm_apply_apply x]
  refine ⟨τ ξ, hξ.map_of_injective τ.injective, ?_, ?_⟩
  · rw [hconj, hneg, map_neg]
  · intro α e p hα hp
    constructor
    · rw [hconj, hact α e hα, map_mul, map_pow, map_pow]
    · rw [← map_pow, hp, map_natCast]

end MixedCyclo

/-! ## Reduction -/

namespace MixedLocal

open NumberField

/-- Reduction modulo a prime over p preserves the specified radical action
and the order of the root of unity, since p is odd and p exceeds all bases. -/
theorem reduction {K : Type} [Field K] [NumberField K] {p m j t : ℕ} {w : ℕ → ℤ}
    (hp : p.Prime) (hpm : m < p) (hm : 2 ≤ m) (bit : Bool)
    {P : Ideal (𝓞 K)} [P.IsMaximal] (hP : P.under ℤ = Ideal.span {(p : ℤ)})
    {σ : Gal(K/ℚ)} (hF : IsArithFrobAt ℤ σ P)
    {ξ : K} (hξ : IsPrimitiveRoot ξ (2 * 2 ^ (t + 1))) (hσ : σ ξ = -ξ)
    (hα : ∀ q : ℕ, q.Prime → q ≤ m → ∃ (α : K) (e : ℕ),
      α ^ (2 ^ (t + 1) : ℕ) = (q : K) ∧ σ α = (ξ ^ (2 : ℕ)) ^ e * α ∧
      (e : ℤ) ≡ 2 * w q + (if bit then (2 : ℤ) ^ t * (q.factorization j : ℤ) else 0)
        [ZMOD 2 ^ (t + 1)]) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : CharP F p, ∃ η : Fˣ,
      IsPrimitiveRoot η (2 * 2 ^ (t + 1)) ∧ η ^ p = -η ∧
      ∀ q : ℕ, q.Prime → q ≤ m → ∃ β : Fˣ,
        (β : F) ^ (2 ^ (t + 1) : ℕ) = (q : F) ∧
        β ^ p = β * (η ^ (2 : ℕ)) ^ (2 * w q +
          if bit then (2 : ℤ) ^ t * (q.factorization j : ℤ) else 0) := by
  let F := 𝓞 K ⧸ P
  let : Field F := Ideal.Quotient.field P
  let ρ : 𝓞 K →+* F := Ideal.Quotient.mk P
  have : CharP F p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast ρ, Ideal.Quotient.eq_zero_iff_mem]
    have h : (p : ℤ) ∈ P.under ℤ := hP.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp h
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [hP, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hfrob (x : 𝓞 K) : ρ x ^ p = ρ (σ • x) := by
    rw [← hcard]
    exact (hF.mk_apply x).symm
  have htwo : (2 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F (p := p) Nat.prime_two
      (ne_of_gt (lt_of_le_of_lt hm hpm))
  have : NeZero ((↑(2 * 2 ^ (t + 1) : ℕ)) : F) := by
    constructor
    push_cast
    exact mul_ne_zero htwo (pow_ne_zero _ htwo)
  let X : 𝓞 K := hξ.toInteger
  have hX : IsPrimitiveRoot (ρ X) (2 * 2 ^ (t + 1)) := by
    apply Polynomial.isRoot_cyclotomic_iff.mp
    have h := (hξ.toInteger_isPrimitiveRoot.isRoot_cyclotomic (by positivity)).map (f := ρ)
    rwa [Polynomial.map_cyclotomic] at h
  let η := Units.mk0 (ρ X) (hX.ne_zero (by positivity))
  have hη : IsPrimitiveRoot η (2 * 2 ^ (t + 1)) :=
    IsPrimitiveRoot.coe_units_iff.mp hX
  refine ⟨F, inferInstance, inferInstance, η, hη, ?_, ?_⟩
  · have hx : σ • X = -X := RingOfIntegers.ext hσ
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg]
    change ρ X ^ p = -ρ X
    rw [hfrob, hx, map_neg]
  intro q hq hqm
  obtain ⟨α, e, ha, hs, he⟩ := hα q hq hqm
  have hi : IsIntegral ℤ α := IsIntegral.of_pow (n := 2 ^ (t + 1)) (by positivity)
    (by rw [ha]; exact isIntegral_natCast q)
  let A : 𝓞 K := ⟨α, hi⟩
  have hA : A ^ (2 ^ (t + 1) : ℕ) = (q : 𝓞 K) := by
    apply RingOfIntegers.ext
    exact ha
  have hβ : ρ A ^ (2 ^ (t + 1) : ℕ) = (q : F) := by
    rw [← map_pow, hA, map_natCast]
  have hn : ρ A ≠ 0 := by
    intro h
    have hne := CharP.cast_ne_zero_of_ne_of_prime F (p := p) hq
      (ne_of_gt (lt_of_le_of_lt hqm hpm))
    exact hne (hβ.symm.trans (by rw [h, zero_pow (by positivity)]))
  let β := Units.mk0 (ρ A) hn
  refine ⟨β, hβ, ?_⟩
  have hprim : IsPrimitiveRoot (η ^ (2 : ℕ)) (2 ^ (t + 1)) :=
    hη.pow (by positivity) rfl
  have heq : (η ^ (2 : ℕ)) ^ (e : ℤ) = (η ^ (2 : ℕ)) ^ (2 * w q +
      if bit then (2 : ℤ) ^ t * (q.factorization j : ℤ) else 0) := by
    rw [zpow_eq_zpow_iff_modEq, ← hprim.eq_orderOf]
    push_cast
    exact he
  have hsa : σ • A = (X ^ (2 : ℕ)) ^ e * A := RingOfIntegers.ext hs
  rw [← heq, zpow_natCast, mul_comm β]
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mul]
  change ρ A ^ p = (ρ X ^ (2 : ℕ)) ^ e * ρ A
  rw [hfrob, hsa, map_mul, map_pow, map_pow]

end MixedLocal

/-! ## Distribution -/

namespace Mixed

open NumberField OMA.S_mo_75480

/-- A rational prime, specified by a Frobenius element over p. -/
def FrobSet {K : Type} [Field K] [NumberField K] (m : ℕ) (σ : Gal(K/ℚ)) (p : ℕ) : Prop :=
  m < p ∧ ∃ (P : Ideal (𝓞 K)) (_ : P.IsMaximal),
    P.under ℤ = Ideal.span {(p : ℤ)} ∧
      ∃ (u : ℕ) (τ : Gal(K/ℚ)), Odd u ∧ IsArithFrobAt ℤ (τ * σ ^ u * τ⁻¹) P

/-- A simultaneous estimate on the number of primes of the form dk+1.
The two automorphisms need not differ. Each count can use its own intervals. -/
def Distribution : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (m : ℕ)
    (σ : Bool → Gal(K/ℚ)), (∀ i, Even (orderOf (σ i))) →
    ∃ q : Scale, ∀ i, Count q (FrobSet m (σ i))

variable {K : Type} [Field K] [NumberField K] {m j t : ℕ} {w : ℕ → ℤ}

private theorem moves_even {σ : Gal(K/ℚ)} {ξ : K} (hn : ξ ≠ 0) (hs : σ ξ = -ξ) :
    Even (orderOf σ) := by
  have ho (i : ℕ) : (σ^i) ξ = (-1 : K)^i * ξ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_neg, map_one, hs, pow_succ]
      ring
  by_contra he
  have hh := ho (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply, (Nat.not_even_iff_odd.mp he).neg_one_pow,
    neg_one_mul] at hh
  exact hn ((mul_eq_zero.mp (show (2 : K) * ξ = 0 by linear_combination hh)).resolve_left (by norm_num))

theorem class_of_arithmetic_frobenius (hm : 2 ≤ m) (bit : Bool)
    {σ : Gal(K/ℚ)} {ξ : K} (hξ : IsPrimitiveRoot ξ (2 * 2 ^ (t+1))) (hs : σ ξ = -ξ)
    (ha : ∀ b : ℕ, b.Prime → b ≤ m → ∃ (α : K) (e : ℕ),
      α ^ (2 ^ (t + 1) : ℕ) = b ∧ σ α = (ξ ^ 2) ^ e * α ∧
      (e : ℤ) ≡ 2 * w b + (if bit then (2 : ℤ) ^ t * b.factorization j else 0)
        [ZMOD 2 ^ (t + 1)])
    (p : ℕ) (hp : p.Prime) (h : FrobSet m σ p) : ClassAt m j t w bit p := by
  obtain ⟨hpm,P,hP,hZ,u,τ,hu,hF⟩ := h
  obtain ⟨η,hη,hτ,hact⟩ := MixedCyclo.action_conj_pow ⟨t+1,rfl⟩ hξ hs u hu τ
  obtain ⟨F,hfield,hchar,ζ,hζ,hf,hr⟩ := MixedLocal.reduction
    (w := w) (j := j) (t := t) hp hpm hm bit hZ hF hη hτ (fun b hb hle => by
      obtain ⟨α,e,he,hmul,hcon⟩ := ha b hb hle
      obtain ⟨h₁,h₂⟩ := hact α e b hmul he
      exact ⟨τ α,e,h₂,h₁,hcon⟩)
  exact ⟨hpm, MixedLocal.of_frobenius (w := w) (j := j) hp bit hζ hf hr⟩

/-- The estimate on primes suffices for the exact quantifiers in MO 75480. -/
theorem of_distribution (h : Distribution) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m := by
  apply from_prime_supply
  intro m j t w hm _ ht
  obtain ⟨K,hfield,hn,hg,hs⟩ := MixedKummer.realize_both m j t ht w
  choose σ ξ hξ hσ hact using hs
  have hev : ∀ bit, Even (orderOf (σ bit)) := fun bit =>
    moves_even ((hξ bit).ne_zero (by positivity)) (hσ bit)
  obtain ⟨q,hq⟩ := h K m σ hev
  exact ⟨q, fun bit => pool_of_count (hq bit)
    (class_of_arithmetic_frobenius hm bit (hξ bit) (hσ bit) (hact bit))⟩

end Mixed

/-! ## TaylorBound -/

/-!
# The coefficient estimate and the harmonic prime window

These results accompany Sections 3–5 of the elementary argument. All coefficient bounds
are finite. The required lattice estimates are established later in the proof.
-/

namespace MixedTaylor
open Finset

/-- Coefficients of the power series identity L' = L M in (3.1). -/
def Recurrence (u v : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, ((j + 1 : ℕ) : ℂ) * u (j + 1) = ∑ i ∈ range (j + 1), u i * v (j - i)

private lemma eight_sum (n : ℕ) :
    (∑ i ∈ range n, (8 : ℝ) ^ (n - (i + 1) + 1)) ≤ 2 * (8 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [pow_succ]
    linarith [show 0 < (8 : ℝ) ^ n from by positivity]

/-- The division estimate in Section 5. No convergence of the associated
formal series is assumed. -/
theorem coefficient_bound {u v : ℕ → ℂ} {A : ℝ} (hA : 2 ≤ A)
    (h₀ : A⁻¹ ≤ ‖u 0‖) (hu : ∀ i, ‖u i‖ ≤ A ^ (i + 1))
    (hrec : Recurrence u v) (n : ℕ) :
    ‖v n‖ ≤ (8 * A ^ 3) ^ (n + 1) := by
  have ha : 1 ≤ A := by linarith
  have hp : 0 < A := by linarith
  have h₁ := (inv_le_iff_one_le_mul₀' hp).mp h₀
  have hpow (i : ℕ) : A * A ^ (i + 1 + 1) ≤ (A ^ 3) ^ (i + 1) := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ ha (by omega)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have heq := hrec n
    rw [sum_range_succ', Nat.sub_zero] at heq
    have hn : ((n + 1 : ℕ) : ℝ) ≤ (8 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n := n)).trans_le
        (Nat.pow_le_pow_left (by decide : 2 ≤ 8) n))
    have hfirst :
        A * ‖((n + 1 : ℕ) : ℂ) * u (n + 1)‖ ≤ (8 : ℝ) ^ n * (A ^ 3) ^ (n + 1) := by
      rw [norm_mul, Complex.norm_natCast, mul_left_comm]
      exact mul_le_mul hn ((mul_le_mul_of_nonneg_left (hu _) hp.le).trans (hpow _))
        (by positivity) (by positivity)
    have hsum :
        A * ‖∑ i ∈ range n, u (i + 1) * v (n - (i + 1))‖ ≤
          2 * (8 : ℝ) ^ n * (A ^ 3) ^ (n + 1) := by
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp.le) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (eight_sum n)
        (show 0 ≤ (A ^ 3) ^ (n + 1) by positivity))
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun i hi => ?_
      have ilt := mem_range.mp hi
      rw [norm_mul, ← mul_assoc]
      refine le_trans (mul_le_mul
        ((mul_le_mul_of_nonneg_left (hu (i + 1)) hp.le).trans (hpow i))
        (ih (n - (i + 1)) (by omega)) (norm_nonneg _) (by positivity)) ?_
      rw [mul_pow, mul_left_comm, ← pow_add]
      have hidx : i + 1 + (n - (i + 1) + 1) = n + 1 := by omega
      rw [hidx]
    have hnorm : ‖v n‖ ≤ A * ‖u 0 * v n‖ := by
      rw [norm_mul, ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) h₁
    apply hnorm.trans
    rw [eq_sub_of_add_eq' heq.symm]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le) ?_
    rw [mul_add, mul_pow, pow_succ (8 : ℝ)]
    linarith [show 0 ≤ (8 : ℝ) ^ n * (A ^ 3) ^ (n + 1) from by positivity]

open PowerSeries in
private lemma recurrence_iff {u v : ℕ → ℂ} :
    Recurrence u v ↔ derivative ℂ (PowerSeries.mk u) = PowerSeries.mk u * PowerSeries.mk v := by
  have e (n : ℕ) : coeff n (PowerSeries.mk u * PowerSeries.mk v) =
      ∑ i ∈ range (n + 1), u i * v (n - i) := by
    rw [coeff_mul]
    simp only [coeff_mk]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u i * v j) n
  constructor
  · intro h
    ext n
    rw [e, coeff_derivative, coeff_mk, mul_comm, ← Nat.cast_succ]
    exact h n
  · intro h n
    rw [← e, ← h, coeff_derivative, coeff_mk, Nat.cast_succ]
    exact mul_comm _ _

noncomputable section
open PowerSeries

/-- Coefficients after removing the simple pole at z = δ. -/
def cleared (δ : ℂ) (u : ℕ → ℂ) (j : ℕ) :=
  coeff j ((C δ - X) * PowerSeries.mk u)

private lemma geometric (δ : ℂ) (hδ : δ ≠ 0) :
    (C δ - X) * PowerSeries.mk (fun j : ℕ => δ⁻¹ ^ (j + 1)) = 1 := by
  ext n
  rw [sub_mul, map_sub, coeff_C_mul, coeff_mk, coeff_one]
  cases n with
  | zero => rw [coeff_zero_X_mul]; simp [hδ]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mk, pow_succ' _ (n + 1), ← mul_assoc,
      mul_inv_cancel₀ hδ, one_mul, sub_self]
    simp

/-- The recurrence for the error in the principal case follows by a
formal product rule, with no analytic differentiation. -/
theorem clear_pole {δ : ℂ} (hδ : δ ≠ 0) {u v : ℕ → ℂ} (h : Recurrence u v) :
    Recurrence (cleared δ u) (fun j => v j - δ⁻¹ ^ (j + 1)) := by
  rw [recurrence_iff] at h ⊢
  have huv : PowerSeries.mk (cleared δ u) = (C δ - X) * PowerSeries.mk u := by
    ext n
    exact coeff_mk n _
  have hv : PowerSeries.mk (fun j => v j - δ⁻¹ ^ (j + 1)) =
      PowerSeries.mk v - PowerSeries.mk (fun j : ℕ => δ⁻¹ ^ (j + 1)) := by
    ext n
    simp only [coeff_mk, map_sub]
  rw [huv, hv, Derivation.leibniz, map_sub, derivative_C, derivative_X, h,
    smul_eq_mul, smul_eq_mul, mul_sub, mul_sub, mul_right_comm (C δ - X) (PowerSeries.mk u) (PowerSeries.mk (fun j : ℕ => δ⁻¹ ^ (j + 1))),
    geometric δ hδ]
  ring

/-- Bound the weighted coefficient with either the vanishing or the
principal main term.  The pole parameter δ is positive. -/
theorem weighted_error {u v : ℕ → ℂ} {A δ : ℝ} (hA : 2 ≤ A) (hδ : 0 < δ)
    (principal : Bool) (hrec : Recurrence u v)
    (h₀ : A⁻¹ ≤ ‖(if principal then cleared δ u else u) 0‖)
    (hu : ∀ i, ‖(if principal then cleared δ u else u) i‖ ≤ A ^ (i + 1))
    (R : ℕ) :
    ‖(δ : ℂ) ^ R * v R - (if principal then (δ : ℂ)⁻¹ else 0)‖ ≤
      δ ^ R * (8 * A ^ 3) ^ (R + 1) := by
  have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hr : Recurrence (if principal then cleared δ u else u)
      (fun j => v j - (if principal then (δ : ℂ)⁻¹ ^ (j + 1) else 0)) := by
    cases principal
    · simpa using hrec
    · exact clear_pole hd hrec
  have h := coefficient_bound hA h₀ hu hr R
  have heq : (δ : ℂ) ^ R * v R - (if principal then (δ : ℂ)⁻¹ else 0) =
      (δ : ℂ) ^ R * (v R - (if principal then (δ : ℂ)⁻¹ ^ (R + 1) else 0)) := by
    cases principal
    · simp
    · simp only [if_true, mul_sub, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd,
        one_pow, one_mul]
  rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Exponential saving in (5.1). For δ = c/R with c = 1/2,1,2 the scale
assumption is eventually satisfied when A is a fixed power of log R. -/
theorem small_error {A δ : ℝ} (hA : 2 ≤ A) (hδ : 0 < δ)
    (hsmall : 2 * δ * (8 * A ^ 3) ^ 2 ≤ 1) {R : ℕ} (hR : 1 ≤ R) :
    δ ^ R * (8 * A ^ 3) ^ (R + 1) ≤ (1 / 2 : ℝ) ^ R := by
  have hb : 1 ≤ 8 * A ^ 3 := by
    have hu := one_le_pow₀ (show 1 ≤ A by linarith) (n := 3)
    linarith
  have hh : δ * (8 * A ^ 3) ^ 2 ≤ 1 / 2 := by linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by have := hb.trans' zero_le_one; positivity) hh R)
  rw [mul_pow δ, ← pow_mul (8 * A ^ 3)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) (by positivity)

/-- Character sum representing the degree-one primes remaining in the window.
The factor a_E(p) is included in w. -/
def twisted {d : ℕ} (P : Finset ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ p ∈ P, χ (p : ZMod d) * (w p : ℂ)

/-- Average the estimate in (5.2) to obtain (5.3), with the same absolute
error for each modulus. -/
theorem average {d : ℕ} [NeZero d] {P : Finset ℕ} {w : ℕ → ℝ} {m ε : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ d,
      ‖twisted P w χ - (if χ = 1 then (m : ℂ) else 0)‖ ≤ ε) :
    |(∑ p ∈ P.filter (fun p : ℕ => (p : ZMod d) = 1), w p) - m / d.totient| ≤ ε := by
  classical
  let S := ∑ p ∈ P.filter (fun p : ℕ => (p : ZMod d) = 1), w p
  have hsum : ∑ χ : DirichletCharacter ℂ d, twisted P w χ = (d.totient : ℂ) * (S : ℂ) := by
    unfold twisted S
    rw [sum_comm, Complex.ofReal_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_mul, DirichletCharacter.sum_characters_eq]
    split <;> simp
  have havg : ‖(d.totient : ℂ) * (S : ℂ) - m‖ ≤ d.totient * ε := by
    let f := fun χ : DirichletCharacter ℂ d =>
      twisted P w χ - (if χ = 1 then (m : ℂ) else 0)
    have htot : ∑ χ, f χ = (d.totient : ℂ) * (S : ℂ) - m := by
      unfold f
      rw [sum_sub_distrib, hsum]
      simp
    rw [← htot]
    refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum (fun χ _ => h χ)) ?_)
    rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      nsmul_eq_mul]
  have ht : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul]
  rw [abs_of_pos ht, mul_sub, mul_div_cancel₀ _ ht.ne', ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simpa only [S, Complex.ofReal_sum] using havg

/-- The analytic input for one character after the bounds of Sections 3–4.
For the principal character, specialize u and v to the unrestricted series,
and supply the bounds on its pole-cleared coefficients. -/
structure Coefficients (δ A : ℝ) (principal : Bool) where
  u : ℕ → ℂ
  v : ℕ → ℂ
  rec_eq : Recurrence u v
  h₀ : A⁻¹ ≤ ‖(if principal then cleared δ u else u) 0‖
  hu : ∀ i, ‖(if principal then cleared δ u else u) i‖ ≤ A ^ (i + 1)

/-- The window in (5.1), evaluated at t = log(NI)/R. -/
def window (R : ℕ) (t : ℝ) : ℝ := Real.exp (-t) * t ^ R / R.factorial

lemma window_left {t : ℝ} {R : ℕ} (hn : 0 ≤ t) (ht : t ≤ (R : ℝ) / 2) :
    window R t ≤ (Real.exp (1/2) / 2) ^ R * window R (2*t) := by
  have he : Real.exp t ≤ Real.exp (1/2) ^ R := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ = (Real.exp t / 2 ^ R) * window R (2*t) := by
      unfold window
      rw [mul_pow]
      field_simp
      rw [mul_assoc, ← Real.exp_add, mul_comm (t ^ R)]
      congr 2
      ring
    _ ≤ _ := by
      rw [div_pow]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity))
        (by unfold window; positivity)

lemma window_right {t : ℝ} {R : ℕ} (ht : 2 * (R : ℝ) ≤ t) :
    window R t ≤ (2 * Real.exp (-1)) ^ R * window R (t/2) := by
  have hn : 0 ≤ t := by linarith [show (0 : ℝ) ≤ R by positivity]
  have he : Real.exp (-(t/2)) ≤ Real.exp (-1) ^ R := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ = (2 ^ R * Real.exp (-(t/2))) * window R (t/2) := by
      unfold window
      rw [div_pow]
      field_simp
      rw [pow_two, ← Real.exp_add, mul_comm (t ^ R)]
      congr 2
      ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
        (by unfold window; positivity)

lemma window_nonneg (R : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ window R t := by
  unfold window
  positivity

/-- Absolute bound for discarding both tails of the window and the higher
prime powers in the middle. Here u is the full twisted summand, v the
retained summand and h a majorant on the unwanted prime powers. -/
theorem truncate {ι : Type*} {R : ℕ} {t w h : ι → ℝ} {u v : ι → ℂ}
    {full retained : ℂ} {small large powers : ℝ}
    (ht : ∀ i, 0 ≤ t i) (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i)
    (hfull : HasSum u full) (hret : HasSum v retained)
    (hs : HasSum (fun i => w i * window R (2 * t i)) small)
    (hl : HasSum (fun i => w i * window R (t i / 2)) large)
    (hp : HasSum h powers)
    (ha : ∀ i, ‖u i - v i‖ ≤ w i * window R (t i))
    (hm : ∀ i, (R : ℝ) / 2 ≤ t i → t i ≤ 2 * (R : ℝ) → ‖u i - v i‖ ≤ h i) :
    ‖full - retained‖ ≤ (Real.exp (1/2) / 2) ^ R * small +
      (2 * Real.exp (-1)) ^ R * large + powers := by
  refine (hfull.sub hret).norm_le_of_bounded
    (((hs.mul_left _).add (hl.mul_left _)).add hp) fun i => ?_
  have hu := window_nonneg R (show 0 ≤ 2 * t i by have := ht i; positivity)
  have hv := window_nonneg R (show 0 ≤ t i / 2 by have := ht i; positivity)
  have hw' := hw i
  have hs' : 0 ≤ (Real.exp (1/2) / 2) ^ R * (w i * window R (2 * t i)) := by positivity
  have hl' : 0 ≤ (2 * Real.exp (-1)) ^ R * (w i * window R (t i / 2)) := by positivity
  rcases le_total (t i) (R / 2 : ℝ) with hi | hi
  · apply (ha i).trans
    have hle := mul_le_mul_of_nonneg_left (window_left (ht i) hi) hw'
    rw [mul_left_comm] at hle
    exact hle.trans ((le_add_of_nonneg_right hl').trans (le_add_of_nonneg_right (hh i)))
  rcases le_total (t i) (2 * R : ℝ) with hi' | hi'
  · exact (hm i hi hi').trans (le_add_of_nonneg_left (add_nonneg hs' hl'))
  · apply (ha i).trans
    have hle := mul_le_mul_of_nonneg_left (window_right hi') hw'
    rw [mul_left_comm] at hle
    exact hle.trans ((le_add_of_nonneg_left hs').trans (le_add_of_nonneg_right (hh i)))

/-- A uniform version of (5.3), given coefficient data for the twists and a
bound for the truncation, such as that supplied by `truncate`. -/
theorem progression {R d : ℕ} [NeZero d] {A err : ℝ} (hR : 1 ≤ R) (hA : 2 ≤ A)
    (hsmall : 2 * (R : ℝ)⁻¹ * (8 * A ^ 3) ^ 2 ≤ 1)
    (P : Finset ℕ) (w : ℕ → ℝ)
    (data : ∀ χ : DirichletCharacter ℂ d, Coefficients (R : ℝ)⁻¹ A (decide (χ = 1)))
    (htrunc : ∀ χ : DirichletCharacter ℂ d,
      ‖((R : ℂ)⁻¹) ^ R * (data χ).v R - twisted P w χ‖ ≤ err) :
    |(∑ p ∈ P.filter (fun p : ℕ => (p : ZMod d) = 1), w p) - (R : ℝ) / d.totient| ≤
      err + (1 / 2 : ℝ) ^ R := by
  have hδ : 0 < (R : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hR)
  apply average
  intro χ
  have hcoeff := (weighted_error hA hδ (decide (χ = 1)) (data χ).rec_eq
    (data χ).h₀ (data χ).hu R).trans (small_error hA hδ hsmall hR)
  have hh := htrunc χ
  rw [norm_sub_rev] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh ?_)
  simpa using hcoeff

/-- A finite version of (5.4). The two degree-one estimates have common
main term m. Their difference is supported on the requested class. -/
theorem lower_weight {P : Finset ℕ} {a b w : ℕ → ℝ} {m ε G : ℝ}
    (ha : |(∑ p ∈ P, a p * w p) - m| ≤ ε)
    (hb : |(∑ p ∈ P, b p * w p) - m| ≤ ε)
    (C : ℕ → Prop) [DecidablePred C] (hG : 0 < G)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hs : ∀ p ∈ P, a p - b p / 2 ≤ if C p then G else 0)
    (hε : 6 * ε ≤ m) :
    m / (4 * G) ≤ ∑ p ∈ P.filter C, w p := by
  have hdiff : (∑ p ∈ P, a p * w p) - (∑ p ∈ P, b p * w p) / 2 ≤
      G * ∑ p ∈ P.filter C, w p := by
    rw [sum_div, ← sum_sub_distrib, mul_sum, sum_filter]
    refine sum_le_sum fun p hp => ?_
    have hh := mul_le_mul_of_nonneg_right (hs p hp) (hw p hp)
    rw [sub_mul, div_mul_eq_mul_div, ite_mul, zero_mul] at hh
    exact hh
  apply (div_le_iff₀ (by positivity : 0 < 4 * G)).mpr
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]



/-- The principal-series expansion (3.3) implies geometric bounds after
pole removal. The regular part b includes the constant term κ. -/
theorem cleared_bound {u b : ℕ → ℂ} {δ B A : ℝ} {κ : ℂ}
    (hδ : 0 < δ) (hd : δ ≤ 1) (hb : 1 ≤ B) (ha : 2 * B ≤ A)
    (hk : ‖κ‖ ≤ B) (hl : A⁻¹ + δ * B ≤ ‖κ‖)
    (hexp : ∀ j, u j = κ * (δ : ℂ)⁻¹ ^ (j + 1) + b j)
    (he : ∀ j, ‖b j‖ ≤ B ^ (j + 1)) :
    A⁻¹ ≤ ‖cleared δ u 0‖ ∧ ∀ j, ‖cleared δ u j‖ ≤ A ^ (j + 1) := by
  have hd' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hnorm : ‖(δ : ℂ)‖ = δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hbase : cleared δ u 0 = κ + (δ : ℂ) * b 0 := by
    unfold cleared
    rw [sub_mul, map_sub, coeff_C_mul, coeff_zero_X_mul, sub_zero, coeff_mk, hexp,
      zero_add, pow_one, mul_add, mul_left_comm, mul_inv_cancel₀ hd', mul_one]
  have h0 : ‖(δ : ℂ) * b 0‖ ≤ δ * B := by
    rw [norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left (by simpa using he 0) hδ.le
  constructor
  · rw [hbase]
    have hrev := norm_sub_le (κ + (δ : ℂ) * b 0) ((δ : ℂ) * b 0)
    rw [add_sub_cancel_right] at hrev
    linarith
  rintro (_ | j)
  · rw [hbase, zero_add, pow_one]
    exact (norm_add_le ..).trans (by nlinarith)
  have hs : cleared δ u (j + 1) = (δ : ℂ) * b (j + 1) - b j := by
    unfold cleared
    rw [sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk,
      hexp, hexp, mul_add, mul_left_comm (δ : ℂ) κ, pow_succ' _ (j + 1), ← mul_assoc (δ : ℂ) (δ : ℂ)⁻¹,
      mul_inv_cancel₀ hd']
    ring
  rw [hs]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, hnorm]
  have h1 := (mul_le_of_le_one_left (norm_nonneg (b (j + 1))) hd).trans (he (j+1))
  have h2 := (he j).trans (pow_le_pow_right₀ hb (Nat.le_succ _))
  have h3 := pow_le_pow_left₀ (show 0 ≤ 2 * B by linarith) ha (j + 1 + 1)
  rw [mul_pow] at h3
  have h4 : (2 : ℝ) ^ 1 ≤ 2 ^ (j + 1 + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_one] at h4
  have h5 := mul_le_mul_of_nonneg_right h4 (pow_nonneg (show 0 ≤ B by linarith) (j+1+1))
  exact (add_le_add h1 h2).trans ((by rw [← two_mul] : B ^ (j+1+1) + B ^ (j+1+1) ≤ 2 * B ^ (j+1+1)).trans (h5.trans h3))


/-- A nonprincipal twist at a retained modulus cannot be the single exceptional
character at the common level F. This is the transfer from (5.2) to (5.3). -/
theorem average_lift {d F : ℕ} [NeZero d] [NeZero F] (hd : d ∣ F)
    {P : Finset ℕ} (hP : ∀ p ∈ P, IsUnit (p : ZMod F))
    {w : ℕ → ℝ} {m ε : ℝ} {χ₀ : DirichletCharacter ℂ F}
    (hgood : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      DirichletCharacter.changeLevel hd χ ≠ χ₀)
    (h : ∀ ψ : DirichletCharacter ℂ F, (ψ ≠ 1 → ψ ≠ χ₀) →
        ‖twisted P w ψ - (if ψ = 1 then (m : ℂ) else 0)‖ ≤ ε) :
    |(∑ p ∈ P.filter (fun p : ℕ => (p : ZMod d) = 1), w p) - m / d.totient| ≤ ε := by
  apply average
  intro χ
  have he : twisted P w (DirichletCharacter.changeLevel hd χ) = twisted P w χ := by
    refine sum_congr rfl fun p hp => ?_
    have hu := hP p hp
    have he' := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hd hu.unit
    rw [IsUnit.unit_spec, ZMod.cast_natCast hd] at he'
    rw [he']
  have hch := h (DirichletCharacter.changeLevel hd χ) fun hn =>
    hgood χ (mt (DirichletCharacter.changeLevel_eq_one_iff hd).mpr hn)
  simp only [he, DirichletCharacter.changeLevel_eq_one_iff hd] at hch
  exact hch


/-- With the common-level hypotheses of Section 5, individual coefficient
bounds and a truncation error imply a single uniform progression estimate. -/
theorem progression_lift {R d F : ℕ} [NeZero d] [NeZero F] (hd : d ∣ F)
    {A err : ℝ} (hR : 1 ≤ R) (hA : 2 ≤ A)
    (hsmall : 2 * (R : ℝ)⁻¹ * (8 * A ^ 3) ^ 2 ≤ 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, IsUnit (p : ZMod F)) (w : ℕ → ℝ)
    (χ₀ : DirichletCharacter ℂ F)
    (hgood : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      DirichletCharacter.changeLevel hd χ ≠ χ₀)
    (data : ∀ χ : DirichletCharacter ℂ F, (χ ≠ 1 → χ ≠ χ₀) →
      Coefficients (R : ℝ)⁻¹ A (decide (χ = 1)))
    (htrunc : ∀ (χ : DirichletCharacter ℂ F) (hχ : χ ≠ 1 → χ ≠ χ₀),
      ‖((R : ℂ)⁻¹) ^ R * (data χ hχ).v R - twisted P w χ‖ ≤ err) :
    |(∑ p ∈ P.filter (fun p : ℕ => (p : ZMod d) = 1), w p) - (R : ℝ) / d.totient| ≤
      err + (1 / 2 : ℝ) ^ R := by
  have hδ : 0 < (R : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hR)
  apply average_lift hd hP hgood
  intro χ hχ
  have hcoeff := (weighted_error hA hδ (decide (χ = 1)) (data χ hχ).rec_eq
    (data χ hχ).h₀ (data χ hχ).hu R).trans (small_error hA hδ hsmall hR)
  have hh := htrunc χ hχ
  rw [norm_sub_rev] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh ?_)
  simpa using hcoeff

end
end MixedTaylor

/-! ## TaylorConvolution -/

namespace MixedTaylor

open Finset

private theorem divided_add (x y : ℂ) (n : ℕ) :
    (x+y)^n / (n.factorial : ℂ) =
    ∑ i ∈ range (n+1), x^i / (i.factorial : ℂ) *
      (y^(n-i) / ((n-i).factorial : ℂ)) := by
  rw [add_pow, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hf : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n-i).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hf₀ (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  field_simp [hf₀]
  linear_combination x^i*y^(n-i)*hf

private theorem term_product {X : Type*} {u v : X → ℂ} {a b : ℂ}
    (hu : HasSum u a) (hv : HasSum v b) :
    HasSum (fun p : X × X => u p.1 * v p.2) (a * b) :=
  hu.mul hv (summable_mul_of_summable_norm (f := u) (g := v) hu.summable.norm hv.summable.norm)

/-- Equation (3.1) on a multiplicative index type. For ideals, take
`w(I) = χ(NI) (NI)^{-s}`, `l(I) = log NI` and `v(I) = Λ_E(I)`.
The hypothesis `hv` is the divisor identity for the von Mangoldt function. -/
theorem recurrence_of_divisor_sum {M : Type*} [Mul M] {w l v : M → ℂ}
    (hw : ∀ x y, w (x*y) = w x * w y)
    (hl : ∀ x y, l (x*y) = l x + l y)
    (hv : ∀ x, HasSum (fun p : {p : M × M // p.1 * p.2 = x} => v p.val.2) (l x))
    {a b : ℕ → ℂ}
    (ha : ∀ j : ℕ, HasSum (fun x => w x * (l x ^ j / (j.factorial : ℂ))) (a j))
    (hb : ∀ j : ℕ, HasSum (fun x => (w x * v x) * (l x ^ j / (j.factorial : ℂ))) (b j)) :
    Recurrence a b := by
  intro n
  let f (i : ℕ) (p : M × M) : ℂ :=
    (w p.1 * (l p.1 ^ i / (i.factorial : ℂ))) *
    ((w p.2 * v p.2) * (l p.2 ^ (n-i) / ((n-i).factorial : ℂ)))
  let a' (j : ℕ) (x : M) : ℂ := w x * (l x ^ j / (j.factorial : ℂ))
  let b' (j : ℕ) (x : M) : ℂ := (w x * v x) * (l x ^ j / (j.factorial : ℂ))
  have h (i : ℕ) (_ : i ∈ range (n+1)) : HasSum (f i) (a i * b (n-i)) :=
    term_product (u := a' i) (v := b' (n-i)) (ha i) (hb (n-i))
  have hs := (Equiv.sigmaFiberEquiv fun p : M × M => p.1 * p.2).hasSum_iff.mpr (hasSum_sum h)
  refine ((ha (n+1)).mul_left ((n+1 : ℕ) : ℂ)).unique (hs.sigma ?_)
  intro x
  have hn : ((n+1 : ℕ) : ℂ) * (w x * (l x ^ (n+1) / ((n+1).factorial : ℂ))) =
      w x * (l x ^ n / (n.factorial : ℂ)) * l x := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hf₀ (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
    have hnp : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hf₀, hnp]
  rw [hn]
  refine ((hv x).mul_left _).congr_fun fun p => ?_
  symm
  change w x * (l x ^ n / (n.factorial : ℂ)) * v p.val.2 = ∑ i ∈ range (n+1), f i p.val
  obtain ⟨⟨i,j⟩,rfl⟩ := p
  rw [hw, hl, divided_add, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  ring

end MixedTaylor

/-! ## Exceptional -/

/-!
# A common exceptional character for the weighted prime estimate

For each fixed number field use one modulus F. At s = 1 + η the Euler
logarithms are summed over prime ideal powers, indexed here by an arbitrary
type ι. The function N gives the norm of the prime ideal power modulo F.
The weight of (𝔭,j) is 1 / (j * (N 𝔭)^(j*s)). Section 4 of the elementary
argument uses these logarithms to control the series at 1 + δ.
-/

namespace MixedExceptional

variable {F : ℕ} {ι : Type*}

/-- Real Euler logarithm identities for one untwisted zeta value P and the
twisted series L at one real argument greater than 1. -/
structure EulerData (F : ℕ) (ι : Type*) (P : ℝ) (L : DirichletCharacter ℂ F → ℂ) where
  N : ι → ZMod F
  w : ι → ℝ
  hw : ∀ i, 0 ≤ w i
  hp : 0 < P
  hL : ∀ χ, L χ ≠ 0
  sumP : HasSum w (Real.log P)
  sumL : ∀ χ : DirichletCharacter ℂ F, HasSum (fun i => (χ (N i)).re * w i) (Real.log ‖L χ‖)

private theorem trig (χ : DirichletCharacter ℂ F) (x : ZMod F) :
    0 ≤ 3 + 4 * (χ x).re + ((χ ^ 2) x).re := by
  rw [sq, MulChar.mul_apply, Complex.mul_re]
  have h := χ.norm_le_one x
  have hsq : (χ x).re ^ 2 + (χ x).im ^ 2 ≤ 1 := by
    rw [← Complex.sq_norm_sub_sq_re]
    nlinarith [norm_nonneg (χ x)]
  nlinarith [sq_nonneg ((χ x).re + 1)]

private theorem pair (χ ψ : DirichletCharacter ℂ F) (hc : χ ^ 2 = 1) (hd : ψ ^ 2 = 1)
    (x : ZMod F) :
    0 ≤ 1 + (χ x).re + (ψ x).re + ((χ * ψ) x).re := by
  rw [MulChar.mul_apply]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hc x with a | a | a <;>
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hd x with b | b | b <;>
      norm_num [a,b]

variable {P : ℝ} {L : DirichletCharacter ℂ F → ℂ}

/-- The non-real character inequality, including zero values at bad primes. -/
theorem EulerData.threeFour (d : EulerData F ι P L) (χ : DirichletCharacter ℂ F) :
    1 ≤ P ^ 3 * ‖L χ‖ ^ 4 * ‖L (χ ^ 2)‖ := by
  have hsum := ((d.sumP.mul_left (3 : ℝ)).add ((d.sumL χ).mul_left (4 : ℝ))).add
    (d.sumL (χ ^ 2))
  have hp := d.hp
  have h₁ := norm_pos_iff.mpr (d.hL χ)
  have h₂ := norm_pos_iff.mpr (d.hL (χ ^ 2))
  apply (Real.log_nonneg_iff (mul_pos (mul_pos (pow_pos hp 3) (pow_pos h₁ 4)) h₂)).mp
  · rw [Real.log_mul (by positivity) h₂.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    rw [← hsum.tsum_eq]
    refine tsum_nonneg fun i => ?_
    convert! mul_nonneg (trig χ (d.N i)) (d.hw i) using 1
    ring


/-- The real-character inequality uses a single modulus for both twists. -/
theorem EulerData.twoReal (d : EulerData F ι P L) (χ ψ : DirichletCharacter ℂ F)
    (hc : χ ^ 2 = 1) (hd : ψ ^ 2 = 1) :
    1 ≤ P * ‖L χ‖ * ‖L ψ‖ * ‖L (χ * ψ)‖ := by
  have hsum := ((d.sumP.add (d.sumL χ)).add (d.sumL ψ)).add (d.sumL (χ * ψ))
  have hp := d.hp
  have h₁ := norm_pos_iff.mpr (d.hL χ)
  have h₂ := norm_pos_iff.mpr (d.hL ψ)
  have h₃ := norm_pos_iff.mpr (d.hL (χ * ψ))
  apply (Real.log_nonneg_iff (mul_pos (mul_pos (mul_pos hp h₁) h₂) h₃)).mp
  · rw [Real.log_mul (by positivity) h₃.ne', Real.log_mul (by positivity) h₂.ne',
      Real.log_mul hp.ne' h₁.ne']
    rw [← hsum.tsum_eq]
    refine tsum_nonneg fun i => ?_
    convert! mul_nonneg (pair χ ψ hc hd (d.N i)) (d.hw i) using 1
    ring



/-- At the scale of Section 4, a twisted L-value at the closer point
can be small only at one character, which must be real. Here C absorbs
the bounds in (3.2) and (4.1). The exceptional character is allowed to
be the principal character when there is no exception. -/
theorem EulerData.exceptional (d : EulerData F ι P L) (Lδ : DirichletCharacter ℂ F → ℂ)
    {C T : ℝ} (hc : 2 ≤ C) (ht : C ^ 3 < T) (hp : P ≤ C * T ^ 12)
    (hL : ∀ χ ≠ (1 : DirichletCharacter ℂ F), ‖L χ‖ ≤ C * T)
    (hclose : ∀ χ ≠ (1 : DirichletCharacter ℂ F), ‖L χ - Lδ χ‖ ≤ (C - 1) / T ^ 10) :
    ∃ χ₀ : DirichletCharacter ℂ F, χ₀ ^ 2 = 1 ∧
      ∀ χ : DirichletCharacter ℂ F, χ ≠ 1 → χ ≠ χ₀ → (T ^ 10)⁻¹ ≤ ‖Lδ χ‖ := by
  have hc₁ : 1 ≤ C := by linarith
  have hc₀ : 0 < C := by linarith
  have ht₁ : 1 ≤ T := (one_le_pow₀ hc₁ (n := 3)).trans ht.le
  have ht₀ : 0 < T := by linarith
  have hP := d.hp
  have bad (χ : DirichletCharacter ℂ F) (hχ : χ ≠ 1) (hs : ‖Lδ χ‖ < (T ^ 10)⁻¹) :
      ‖L χ‖ ≤ C / T ^ 10 := by
    have h := norm_sub_norm_le (L χ) (Lδ χ)
    have ha : (C - 1) / T ^ 10 + (T ^ 10)⁻¹ = C / T ^ 10 := by
      rw [← one_div, ← add_div, sub_add_cancel]
    linarith [hclose χ hχ]
  have hb (χ : DirichletCharacter ℂ F) (hs : ‖L χ‖ ≤ C / T ^ 10) :
      χ ^ 2 = 1 := by
    by_contra hne
    have h8 : C ^ 8 < T ^ 3 := calc
      _ ≤ C ^ 9 := pow_le_pow_right₀ hc₁ (by decide)
      _ = (C ^ 3) ^ 3 := by ring
      _ < _ := pow_lt_pow_left₀ ht (by positivity) (by decide)
    have h : 1 ≤ P ^ 3 * ‖L χ‖ ^ 4 * ‖L (χ ^ 2)‖ := EulerData.threeFour d χ
    have hu : 1 ≤ (C * T ^ 12) ^ 3 * (C / T ^ 10) ^ 4 * (C * T) :=
      h.trans (mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hP.le hp _)
          (pow_le_pow_left₀ (norm_nonneg _) hs _) (by positivity) (by positivity))
        (hL _ hne) (norm_nonneg _) (by positivity))
    rw [show (C * T ^ 12) ^ 3 * (C / T ^ 10) ^ 4 * (C * T) = C ^ 8 / T ^ 3 by
        field_simp] at hu
    exact (not_le_of_gt h8) ((one_le_div (by positivity)).mp hu)
  by_cases hex : ∃ χ : DirichletCharacter ℂ F, χ ≠ 1 ∧ ‖Lδ χ‖ < (T ^ 10)⁻¹
  · obtain ⟨χ, hχ, hs⟩ := hex
    have h1 := bad χ hχ hs
    have r1 := hb χ h1
    refine ⟨χ, r1, ?_⟩
    intro ψ hψ hne
    by_contra! hs'
    have h2 := bad ψ hψ hs'
    have r2 := hb ψ h2
    have hdiff : χ * ψ ≠ 1 := by
      intro heq
      apply hne
      exact mul_left_cancel (heq.trans (by rw [← sq, r1]))
    have h4 : C ^ 4 < T ^ 7 := calc
      _ ≤ C ^ 6 := pow_le_pow_right₀ hc₁ (by decide)
      _ = (C ^ 3) ^ 2 := by ring
      _ < T ^ 2 := pow_lt_pow_left₀ ht (by positivity) (by decide)
      _ ≤ _ := pow_le_pow_right₀ ht₁ (by decide)
    have h : 1 ≤ P * ‖L χ‖ * ‖L ψ‖ * ‖L (χ * ψ)‖ := EulerData.twoReal d χ ψ r1 r2
    have hu : 1 ≤ C * T ^ 12 * (C / T ^ 10) * (C / T ^ 10) * (C * T) :=
      h.trans (mul_le_mul
        (mul_le_mul (mul_le_mul hp h1 (by positivity) (by positivity))
          h2 (by positivity) (by positivity)) (hL _ hdiff) (norm_nonneg _) (by positivity))
    rw [show C * T ^ 12 * (C / T ^ 10) * (C / T ^ 10) * (C * T) = C ^ 4 / T ^ 7 by
        field_simp] at hu
    exact (not_le_of_gt h4) ((one_le_div (by positivity)).mp hu)
  · exact ⟨1, one_pow _, fun χ hχ _ => le_of_not_gt fun h => hex ⟨χ,hχ,h⟩⟩


/-- Remove one prime from the ambient modulus. Every nonprincipal
character at a divisor avoiding this prime lifts away from the exception.
When the exceptional label is principal, no removal is necessary. -/
theorem avoid_exception [NeZero F] (χ₀ : DirichletCharacter ℂ F) :
    ∃ q : ℕ, q.Prime ∧ (q ∣ F ∨ χ₀ = 1) ∧
      ∀ {m : ℕ} (hm : m ∣ F), ¬ q ∣ m →
        ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
          DirichletCharacter.changeLevel hm χ ≠ χ₀ := by
  by_cases h : χ₀ = 1
  · refine ⟨2, Nat.prime_two, Or.inr h, ?_⟩
    intro m hm _ χ hχ he
    exact hχ ((DirichletCharacter.changeLevel_eq_one_iff hm).mp (he.trans h))
  · obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd
      (mt (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ₀)).mpr h)
    refine ⟨q, hq, Or.inl (hqc.trans χ₀.conductor_dvd_level), ?_⟩
    intro m hm hqm χ _ he
    rw [← he, DirichletCharacter.conductor_changeLevel] at hqc
    exact hqm (hqc.trans χ.conductor_dvd_level)

end MixedExceptional

/-! ## EulerLog -/

/-!
# Logarithms of twisted Euler products

The prime index type may be the prime ideals of any number field. This
constructs the real Euler logarithm data of the exceptional character theorem
from summability of the untwisted Euler parameters.
-/

namespace MixedExceptional
noncomputable section

variable {ι : Type*}

set_option maxHeartbeats 800000 in
open Complex in
private theorem log_product (z : ι → ℂ) (hs : Summable z) (hz : ∀ i, ‖z i‖ < 1) :
    (∏' i, (1 - z i)⁻¹) ≠ 0 ∧
    HasSum (fun ik : ι × ℕ => ((z ik.1) ^ ik.2 / ik.2).re)
      (Real.log ‖∏' i, (1 - z i)⁻¹‖) := by
  let v : ι × ℕ → ℝ := fun ik => ‖z ik.1‖ ^ ik.2 / ik.2
  have hrow (i : ι) : HasSum (fun k : ℕ => v (i,k)) (-log (1 - (‖z i‖ : ℂ))).re := by
    have hu : ‖(‖z i‖ : ℂ)‖ < 1 := by simpa using hz i
    refine (hasSum_re (hasSum_taylorSeries_neg_log hu)).congr_fun fun k => ?_
    simp only [v, div_natCast_re, ← ofReal_pow, ofReal_re]
  have hv : Summable v := by
    refine (summable_prod_of_nonneg (f := v) fun ik => ?_).mpr
      ⟨fun i => (hrow i).summable, ?_⟩
    · exact div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
    · have h := (Complex.summable_ofReal.mpr hs.norm).clog_one_sub.neg
      exact (hasSum_re h.hasSum).summable.congr fun i => (hrow i).tsum_eq.symm
  let u : ι × ℕ → ℂ := fun ik => z ik.1 ^ ik.2 / ik.2
  have hu : Summable u := by
    apply hv.of_norm_bounded
    intro ik
    simp only [u, v, norm_div, norm_pow, Complex.norm_natCast, le_refl]
  have he : HasSum (fun i => -log (1 - z i)) (∑' ik, u ik) :=
    hu.hasSum.prod_fiberwise fun i => hasSum_taylorSeries_neg_log (hz i)
  have hn (i : ι) : 1 - z i ≠ 0 := by
    intro h
    have := hz i
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl _ this
  have hp : (∏' i, (1 - z i)⁻¹) = exp (∑' ik, u ik) := by
    simpa only [Function.comp_apply, exp_neg, exp_log (hn _)] using he.cexp.tprod_eq
  rw [hp, norm_exp, Real.log_exp]
  exact ⟨exp_ne_zero _, hasSum_re hu.hasSum⟩

/-- A uniformly twisted Euler product. The parameter a is the inverse real
power of the prime ideal norm, and N is that norm modulo the common level. -/
def EulerData.ofProduct {F : ℕ} (N : ι → ZMod F) (a : ι → ℝ) (ha : Summable a)
    (ha₀ : ∀ i, 0 ≤ a i) (ha₁ : ∀ i, a i < 1) :
    EulerData F (ι × ℕ) ‖∏' i, (1 - (a i : ℂ))⁻¹‖
      (fun χ => ∏' i, (1 - χ (N i) * (a i : ℂ))⁻¹) := by
  have h₀ := log_product (fun i => (a i : ℂ)) (Complex.summable_ofReal.mpr ha)
    (fun i => by rw [Complex.norm_of_nonneg (ha₀ i)]; exact ha₁ i)
  have ht (χ : DirichletCharacter ℂ F) (i : ι) :
      ‖χ (N i) * (a i : ℂ)‖ ≤ a i := by
    rw [norm_mul, Complex.norm_of_nonneg (ha₀ i)]
    exact mul_le_of_le_one_left (ha₀ i) (χ.norm_le_one _)
  have hh (χ : DirichletCharacter ℂ F) :=
    log_product (fun i => χ (N i) * (a i : ℂ)) (ha.of_norm_bounded (ht χ))
      (fun i => (ht χ i).trans_lt (ha₁ i))
  refine {
    N := fun ik => N ik.1 ^ ik.2
    w := fun ik => (a ik.1) ^ ik.2 / ik.2
    hw := fun ik => div_nonneg (pow_nonneg (ha₀ _) _) (Nat.cast_nonneg _)
    hp := norm_pos_iff.mpr h₀.1
    hL := fun χ => (hh χ).1
    sumP := h₀.2.congr_fun ?_
    sumL := fun χ => (hh χ).2.congr_fun ?_
  }
  · intro ik
    simp only [Complex.div_natCast_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro ik
    simp only [map_pow, mul_pow, Complex.div_natCast_re, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [mul_div_assoc]

end
end MixedExceptional

/-! ## EulerProduct -/

/-!
# Euler products by cancellation in a monoid

The application takes M to be the multiplicative monoid of nonzero integral
ideals. The local factors correspond to prime ideals. No ordering of the
primes and no abstract unique factorization equivalence are needed.
-/

namespace MixedExceptional
open Filter Topology

variable {M ι : Type*} [CancelCommMonoid M]

/-- The divisibility properties of a family of generators in a cancellative
monoid. No assumption on the existence of a zero is required. -/
structure PrimeFamily (p : ι → M) : Prop where
  nonunit : ∀ i, ¬ p i ∣ 1
  cancel : ∀ i j, i ≠ j → ∀ m, p j ∣ p i * m ↔ p j ∣ m
  cover : ∀ m, m ≠ 1 → ∃ i, p i ∣ m

namespace PrimeFamily

noncomputable section
open scoped Classical

variable {p : ι → M} {f : M →* ℂ}

private def residual (p : ι → M) (f : M →* ℂ) (s : Finset ι) (m : M) : ℂ :=
  if ∀ i ∈ s, ¬p i ∣ m then f m else 0

private theorem norm_residual (s : Finset ι) (m : M) :
    ‖residual p f s m‖ ≤ ‖f m‖ := by
  unfold residual
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private theorem finite_product (a : PrimeFamily p) (hf : Summable f) (s : Finset ι) :
    (∑' m, residual p f s m) =
      (∏ i ∈ s, (1 - f (p i))) * ∑' m, f m := by
  have hs (t : Finset ι) : Summable (residual p f t) :=
    hf.norm.of_norm_bounded (norm_residual t)
  induction s using Finset.induction_on with
  | empty => simp [residual]
  | @insert i s hi ih =>
    have inj : Function.Injective (fun m => p i * m) := fun _ _ h => mul_left_cancel h
    have supp : Function.support (fun m => residual p f s m - residual p f (insert i s) m)
        ⊆ Set.range (fun m => p i * m) := by
      intro m hm
      by_cases h : p i ∣ m
      · obtain ⟨b,hb⟩ := h
        exact ⟨b,hb.symm⟩
      · exfalso
        apply hm
        simp [residual,h]
    have hc (m : M) :
        residual p f s (p i * m) - residual p f (insert i s) (p i * m) =
          f (p i) * residual p f s m := by
      have hv : (∀ j ∈ s, ¬p j ∣ p i * m) ↔ ∀ j ∈ s, ¬p j ∣ m := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        exact not_congr (a.cancel i j (fun e => hi (e ▸ hj)) m)
      simp only [residual, Finset.forall_mem_insert, dvd_mul_right, not_true_eq_false,
        false_and, if_false, sub_zero, hv, map_mul]
      split <;> simp
    have he := inj.tsum_eq supp
    simp only [hc, tsum_mul_left, (hs s).tsum_sub (hs (insert i s))] at he
    rw [Finset.prod_insert hi, mul_assoc, ← ih]
    linear_combination he

private theorem tends_one (a : PrimeFamily p) (hf : Summable f) :
    Tendsto (fun s : Finset ι => ∑' m, residual p f s m) atTop (𝓝 1) := by
  let g : M → ℂ := fun m => if m = 1 then 1 else 0
  have hg : (∑' m, g m) = 1 := by simp [g]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence hf.norm (fun m => ?_)
    (Eventually.of_forall fun s => norm_residual s)
  refine tendsto_const_nhds.congr' ?_
  by_cases hm : m = 1
  · exact Eventually.of_forall fun s => by simp [residual,hm,g,a.nonunit]
  · obtain ⟨i,hi⟩ := a.cover m hm
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    have his : i ∈ s := hs (by simp)
    have h : ¬ (∀ j ∈ s, ¬ p j ∣ m) := fun hx => hx i his hi
    simp [residual,g,hm,h]

/-- Any summable multiplicative weight gives the geometric Euler product. -/
theorem euler_product (a : PrimeFamily p) (hf : Summable f) :
    HasProd (fun i => (1 - f (p i))⁻¹) (∑' m, f m) := by
  have ht := tends_one a hf
  have hh := (tendsto_const_nhds (x := ∑' m, f m)).div ht (by norm_num)
  rw [div_one] at hh
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, (1 - f (p i))⁻¹) atTop _
  refine hh.congr' ?_
  filter_upwards [ht.eventually_ne (by norm_num : (1 : ℂ) ≠ 0)] with s hs
  dsimp only [Pi.div_apply] at hs ⊢
  rw [finite_product a hf s] at hs ⊢
  rw [Finset.prod_inv_distrib]
  have h := (mul_ne_zero_iff.mp hs).2
  field_simp

/-- The prime indices are injective because distinct primes cannot divide
one another. -/
theorem injective (a : PrimeFamily p) : Function.Injective p := by
  intro i j hij
  by_contra hne
  exact a.nonunit j ((a.cancel i j hne 1).mp (by rw [hij, mul_one]))

/-- Passing from weights on all nonzero ideals to Euler logarithms on
prime ideal powers, for every character at once. -/
def ofSeries (a : PrimeFamily p) {F : ℕ} (N : M →* ZMod F) (w : M →* ℝ)
    (hw : Summable w) (hw₀ : ∀ m, 0 ≤ w m) (hw₁ : ∀ i, w (p i) < 1) :
    EulerData F (ι × ℕ) ‖∑' m, (w m : ℂ)‖
      (fun χ => ∑' m, χ (N m) * (w m : ℂ)) := by
  let W : M →* ℂ := Complex.ofRealHom.toMonoidHom.comp w
  have eqP : (∏' i, (1 - (w (p i) : ℂ))⁻¹) = ∑' m, (w m : ℂ) :=
    (a.euler_product (f := W) (Complex.summable_ofReal.mpr hw)).tprod_eq
  have eqL : (fun χ : DirichletCharacter ℂ F => ∏' i, (1 - χ (N (p i)) * (w (p i) : ℂ))⁻¹)
      = fun χ => ∑' m, χ (N m) * (w m : ℂ) := by
    funext χ
    let V : M →* ℂ := (χ.toMonoidHom.comp N) * W
    have hV : Summable V := by
      refine hw.of_norm_bounded fun m => ?_
      change ‖χ (N m) * (w m : ℂ)‖ ≤ w m
      rw [norm_mul, Complex.norm_of_nonneg (hw₀ m)]
      exact mul_le_of_le_one_left (hw₀ m) (χ.norm_le_one _)
    exact (a.euler_product hV).tprod_eq
  rw [← eqP, ← eqL]
  exact EulerData.ofProduct (fun i => N (p i)) (fun i => w (p i))
    (hw.comp_injective a.injective) (fun i => hw₀ (p i)) hw₁

end
end PrimeFamily

end MixedExceptional

/-! ## IdealSeries -/

/-!
# The Euler product for twisted sums over integral ideals
-/

namespace MixedExceptional.IdealSeries
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

local instance idealCancellation : CancelCommMonoid (Ideal (𝓞 K))⁰ where
  toCommMonoid := inferInstance
  mul_left_cancel a := by
    intro b c h
    apply Subtype.ext
    exact mul_left_cancel₀ (nonZeroDivisors.ne_zero a.prop) (congrArg Subtype.val h)

/-- The prime ideals as elements of the nonzero ideal monoid. -/
def prime (v : HeightOneSpectrum (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩

theorem primeFamily : PrimeFamily (prime (K := K)) where
  nonunit v := by
    rw [nonZeroDivisors_dvd_iff_dvd_coe, Ideal.dvd_iff_le]
    change ¬ (1 : Ideal (𝓞 K)) ≤ v.asIdeal
    rw [Ideal.one_eq_top, top_le_iff]
    exact v.isPrime.ne_top
  cancel u v huv I := by
    rw [nonZeroDivisors_dvd_iff_dvd_coe, nonZeroDivisors_dvd_iff_dvd_coe,
      Ideal.dvd_iff_le, Ideal.dvd_iff_le]
    change u.asIdeal * I.val ≤ v.asIdeal ↔ I.val ≤ v.asIdeal
    rw [v.isPrime.mul_le]
    have h : ¬ u.asIdeal ≤ v.asIdeal :=
      fun he => huv (HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top he))
    simp only [h, false_or]
  cover I hI := by
    have h : I.val ≠ ⊤ := by
      intro he
      apply hI
      exact Subtype.ext (he.trans Ideal.one_eq_top.symm)
    obtain ⟨J,hJ,hle⟩ := Ideal.exists_le_maximal I.val h
    have hn : J ≠ ⊥ := by
      intro he
      exact nonZeroDivisors.ne_zero I.prop (le_bot_iff.mp (he ▸ hle))
    refine ⟨⟨J, hJ.isPrime, hn⟩, ?_⟩
    exact nonZeroDivisors_dvd_iff_dvd_coe.mpr (Ideal.dvd_iff_le.mpr hle)

/-- The weight N(I)^(-s). -/
def weight (K : Type*) [Field K] [NumberField K] (s : ℝ) : (Ideal (𝓞 K))⁰ →* ℝ where
  toFun I := (Ideal.absNorm I.val : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' I J := by
    simp only [Submonoid.coe_mul, map_mul, Nat.cast_mul]
    exact Real.mul_rpow (by positivity) (by positivity)

def normMod (K : Type*) [Field K] [NumberField K] (F : ℕ) :
    (Ideal (𝓞 K))⁰ →* ZMod F where
  toFun I := (Ideal.absNorm I.val : ZMod F)
  map_one' := by simp
  map_mul' I J := by simp

/-- Real Euler logarithms of the ideal series twisted by all characters
modulo F, at a common argument s. -/
def data (K : Type*) [Field K] [NumberField K] (F : ℕ) (s : ℝ) (hs : 1 < s)
    (h : Summable (weight K s)) :
    EulerData F (HeightOneSpectrum (𝓞 K) × ℕ)
      ‖∑' I, (weight K s I : ℂ)‖
      (fun χ => ∑' I, χ (normMod K F I) * (weight K s I : ℂ)) := by
  refine primeFamily.ofSeries (normMod K F) (weight K s) h ?_ ?_
  · intro I
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · intro v
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    · linarith

open Filter Topology

private theorem dyadic_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm I.val : ℝ) ≤ (2:ℝ)^(n+1)} : ℝ)
        ≤ C * (2:ℝ)^(n+1) := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hv := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp ht
  have h := hv.eventually_le_const (lt_add_one _)
  refine ⟨NumberField.dedekindZeta_residue K + 1, ?_⟩
  filter_upwards [h] with n hn
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(n+1))).mp hn

set_option maxHeartbeats 650000 in
/-- Absolute convergence over ideals obtained from the ideal counting
limit by dividing the norms into dyadic intervals. -/
theorem weight_summable (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (weight K s) := by
  classical
  let S (n : ℕ) := {I : (Ideal (𝓞 K))⁰ | Nat.log 2 (Ideal.absNorm I.val) = n}
  let B (n : ℕ) := {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm I.val : ℝ) ≤ (2:ℝ) ^ (n+1)}
  have hB (n : ℕ) : (B n).Finite := by
    refine (Ideal.finite_setOfPred_absNorm_le₀ (2 ^ (n+1))).subset ?_
    intro I hI
    change (Ideal.absNorm I.val : ℝ) ≤ (2:ℝ)^(n+1) at hI
    change Ideal.absNorm I.val ≤ 2 ^ (n+1)
    exact_mod_cast hI
  have hsub (n : ℕ) : S n ⊆ B n := by
    intro I hI
    change Nat.log 2 (Ideal.absNorm I.val) = n at hI
    change (Ideal.absNorm I.val : ℝ) ≤ (2:ℝ)^(n+1)
    rw [← hI]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Ideal.absNorm I.val)).le
  have hS (n : ℕ) : (S n).Finite := (hB n).subset (hsub n)
  have hpart : ∀ I, ∃! n, I ∈ S n := fun I =>
    ⟨Nat.log 2 (Ideal.absNorm I.val), rfl, fun _ h => Eq.symm h⟩
  have hpos (I : (Ideal (𝓞 K))⁰) : 0 ≤ weight K s I :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (summable_partition (f := weight K s) hpos hpart).mpr ⟨?_, ?_⟩
  · intro n
    let := (hS n).fintype
    exact (hasSum_fintype _).summable
  obtain ⟨C,hC⟩ := dyadic_bound K
  have hg := summable_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (1 - s))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  refine (hg.mul_left (C * 2)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hC] with n hn
  change (Nat.card (B n) : ℝ) ≤ C * (2 : ℝ)^(n+1) at hn
  let := (hS n).fintype
  have hc : (Fintype.card (S n) : ℝ) ≤ C * 2^(n+1) := by
    apply le_trans _ hn
    rw [← Nat.card_eq_fintype_card]
    let := (hB n).fintype
    have hcard := Nat.card_le_card_of_injective (Set.inclusion (hsub n)) (Set.inclusion_injective _)
    exact Nat.cast_le.mpr hcard
  have hnn : 0 ≤ ∑' i : S n, weight K s i.val := tsum_nonneg fun i => hpos i.val
  change ‖∑' i : S n, weight K s i.val‖ ≤ C * 2 * ((2:ℝ)^(1-s))^n
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, tsum_fintype]
  calc
    _ ≤ ∑ _i : S n, ((2:ℝ)^n)^(-s) := by
      apply Finset.sum_le_sum
      intro I _
      change (Ideal.absNorm I.val.val : ℝ) ^ (-s) ≤ ((2:ℝ)^n)^(-s)
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have he : Nat.log 2 (Ideal.absNorm I.val.val) = n := I.prop
      have hl := Nat.pow_log_le_self 2 (Ideal.absNorm_pos_of_nonZeroDivisors I.val).ne'
      rw [he] at hl
      exact_mod_cast hl
    _ = (Fintype.card (S n) : ℝ) * ((2:ℝ)^n)^(-s) := by simp
    _ ≤ C * 2^(n+1) * ((2:ℝ)^n)^(-s) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = C * 2 * ((2:ℝ)^(1-s))^n := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
        mul_pow (2 : ℝ), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (-s),
        mul_comm (-s), Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      ring

/-- The Euler logarithm identities for sums over all integral ideals,
at every real s greater than one, without an extra convergence assumption. -/
def convergentData (K : Type*) [Field K] [NumberField K] (F : ℕ) (s : ℝ) (hs : 1 < s) :
    EulerData F (HeightOneSpectrum (𝓞 K) × ℕ)
      ‖∑' I, (weight K s I : ℂ)‖
      (fun χ => ∑' I, χ (normMod K F I) * (weight K s I : ℂ)) :=
  data K F s hs (weight_summable K hs)

end
end MixedExceptional.IdealSeries

/-! ## FrobCount -/

/-! Fixed cosets of two nested cyclic subgroups detect conjugates of odd powers. -/

namespace MixedFrob

variable {G : Type*} [Group G]

/-- The number of fixed left cosets for the action of `g`. -/
noncomputable def fixedCount (H : Subgroup G) (g : G) : ℕ :=
  Nat.card {x : G ⧸ H // g • x = x}

/-- Representatives of the fixed cosets. -/
def conjugators (H : Subgroup G) (g : G) : Set G := {u : G | u⁻¹ * g * u ∈ H}

theorem fixed_mk_iff (H : Subgroup G) (g u : G) :
    g • (QuotientGroup.mk u : G ⧸ H) = QuotientGroup.mk u ↔ u⁻¹ * g * u ∈ H := by
  rw [eq_comm, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, mul_assoc]

/-- Each fixed coset accounts for exactly `Nat.card H` conjugators. -/
theorem card_conjugators (H : Subgroup G) (g : G) :
    (conjugators H g).ncard = fixedCount H g * Nat.card H := by
  let S : Set (G ⧸ H) := {x | g • x = x}
  have h : conjugators H g = QuotientGroup.mk ⁻¹' S := by
    ext u
    exact (fixed_mk_iff H g u).symm
  rw [h, ← Nat.card_coe_set_eq, mul_comm, fixedCount, ← Nat.card_prod]
  exact Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H S)

open scoped Classical in
theorem sum_conjugators [Fintype G] (H : Subgroup G) (g : G) :
    (∑ u : G, if u⁻¹ * g * u ∈ H then 1 else 0) = fixedCount H g * Nat.card H := by
  rw [← card_conjugators, Finset.sum_boole, Nat.cast_id, ← Nat.card_coe_set_eq]
  change _ = Nat.card {u : G // u⁻¹ * g * u ∈ H}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_zpowers_sq {σ : G} (hσ : Even (orderOf σ)) :
    Nat.card (Subgroup.zpowers σ) = 2 * Nat.card (Subgroup.zpowers (σ ^ 2)) := by
  rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow_of_dvd (by decide : 2 ≠ 0) hσ.two_dvd,
    Nat.mul_div_cancel' hσ.two_dvd]

theorem conjugators_sq_subset (σ g : G) :
    conjugators (Subgroup.zpowers (σ ^ 2)) g ⊆ conjugators (Subgroup.zpowers σ) g := by
  have h : Subgroup.zpowers (σ ^ 2) ≤ Subgroup.zpowers σ :=
    Subgroup.zpowers_le.mpr ((Subgroup.zpowers σ).pow_mem (Subgroup.mem_zpowers σ) 2)
  exact fun _ hu => h hu

variable [Finite G]

theorem fixedCount_le (H : Subgroup G) (g : G) : fixedCount H g ≤ Nat.card G := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  rw [← card_conjugators]
  exact (conjugators H g).ncard_le_card.trans (Nat.le_mul_of_pos_right _ Nat.card_pos)

/-- A finite cyclic group of even order splits into even and odd powers. -/
theorem mem_odd_iff {σ x : G} (hσ : Even (orderOf σ)) :
    x ∈ Subgroup.zpowers σ ∧ x ∉ Subgroup.zpowers (σ ^ 2) ↔
      ∃ u : ℕ, Odd u ∧ x = σ ^ u := by
  simp only [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, ?_, rfl⟩
    by_contra h
    obtain ⟨k, hk⟩ := (Nat.not_odd_iff_even.mp h).two_dvd
    exact hn ⟨k, by rw [← pow_mul, ← hk]⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨n, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    rw [← pow_mul] at hk
    have hm := (pow_eq_pow_iff_modEq.mp hk).of_dvd hσ.two_dvd
    rw [Nat.odd_iff] at hn
    change (2 * k) % 2 = n % 2 at hm
    omega

/-- The difference of the two counts before dividing by the subgroup sizes. -/
theorem card_odd_conjugators {σ : G} (hσ : Even (orderOf σ)) (g : G) :
    {τ : G | ∃ u : ℕ, Odd u ∧ g = τ * σ ^ u * τ⁻¹}.ncard +
      fixedCount (Subgroup.zpowers (σ ^ 2)) g * Nat.card (Subgroup.zpowers (σ ^ 2)) =
      (2 * fixedCount (Subgroup.zpowers σ) g) * Nat.card (Subgroup.zpowers (σ ^ 2)) := by
  have hs : conjugators (Subgroup.zpowers σ) g \ conjugators (Subgroup.zpowers (σ ^ 2)) g =
      {τ : G | ∃ u : ℕ, Odd u ∧ g = τ * σ ^ u * τ⁻¹} := by
    ext τ
    change (τ⁻¹ * g * τ ∈ Subgroup.zpowers σ ∧ τ⁻¹ * g * τ ∉ Subgroup.zpowers (σ ^ 2)) ↔ _
    rw [mem_odd_iff hσ]
    simp only [Set.mem_ofPred_eq, eq_mul_inv_iff_mul_eq]
    simp only [mul_assoc, inv_mul_eq_iff_eq_mul]
  have h := Set.ncard_sdiff_add_ncard_of_subset (conjugators_sq_subset σ g)
  rw [hs, card_conjugators, card_conjugators, card_zpowers_sq hσ, ← mul_assoc,
    mul_comm _ 2] at h
  exact h

theorem fixedCount_sq_le {σ : G} (hσ : Even (orderOf σ)) (g : G) :
    fixedCount (Subgroup.zpowers (σ ^ 2)) g ≤ 2 * fixedCount (Subgroup.zpowers σ) g := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card (Subgroup.zpowers (σ ^ 2)) from
    Nat.card_pos)
  rw [← card_odd_conjugators hσ]
  exact Nat.le_add_left _ _

theorem fixedCount_sq_lt_iff {σ : G} (hσ : Even (orderOf σ)) (g : G) :
    fixedCount (Subgroup.zpowers (σ ^ 2)) g < 2 * fixedCount (Subgroup.zpowers σ) g ↔
      ∃ (τ : G) (u : ℕ), Odd u ∧ g = τ * σ ^ u * τ⁻¹ := by
  have hpos : 0 < Nat.card (Subgroup.zpowers (σ ^ 2)) := Nat.card_pos
  rw [← Nat.mul_lt_mul_right hpos, ← card_odd_conjugators hσ, lt_add_iff_pos_left, Set.ncard_pos]
  rfl

/-- The degree-one prime weight expressed in terms of a Frobenius element. -/
noncomputable def weight (σ g : G) : ℝ :=
  (fixedCount (Subgroup.zpowers σ) g : ℝ) -
    (fixedCount (Subgroup.zpowers (σ ^ 2)) g : ℝ) / 2

theorem weight_nonneg {σ : G} (hσ : Even (orderOf σ)) (g : G) :
    0 ≤ weight σ g := by
  rw [weight, sub_nonneg, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast fixedCount_sq_le hσ g

theorem weight_le (σ g : G) : weight σ g ≤ Nat.card G := by
  unfold weight
  apply (sub_le_self _ (by positivity)).trans
  exact_mod_cast fixedCount_le (Subgroup.zpowers σ) g

theorem weight_pos_iff {σ : G} (hσ : Even (orderOf σ)) (g : G) :
    0 < weight σ g ↔ ∃ (τ : G) (u : ℕ), Odd u ∧ g = τ * σ ^ u * τ⁻¹ := by
  rw [weight, sub_pos, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm,
    ← fixedCount_sq_lt_iff hσ]
  norm_cast

end MixedFrob

/-! ## Powers -/

namespace MixedFrob

open NumberField
open scoped Pointwise

/-- With trivial inertia the decomposition group is generated by arithmetic
Frobenius, since its action on the residue field is faithful. -/
theorem mem_powers {K : Type} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    [P.IsMaximal] [Finite (𝓞 K ⧸ P)] {g : Gal(K/ℚ)} (hf : IsArithFrobAt ℤ g P)
    (htr : P.inertia Gal(K/ℚ) = ⊥) {s : Gal(K/ℚ)}
    (hs : s ∈ MulAction.stabilizer Gal(K/ℚ) P) : ∃ n : ℕ, s = g ^ n := by
  let : Field (ℤ ⧸ P.under ℤ) := Ideal.Quotient.field _
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field _
  have := hf.finite_quotient
  let : Fintype (ℤ ⧸ P.under ℤ) := Fintype.ofFinite _
  let φ := Ideal.Quotient.stabilizerHom P (P.under ℤ) Gal(K/ℚ)
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    apply bot_unique
    intro y hy
    have hy' : y.val ∈ P.inertia Gal(K/ℚ) := hy
    rw [htr, Subgroup.mem_bot] at hy'
    exact Subgroup.mem_bot.mpr (Subtype.ext hy')
  let G : MulAction.stabilizer Gal(K/ℚ) P := ⟨g, hf.mem_stabilizer⟩
  let S : MulAction.stabilizer Gal(K/ℚ) P := ⟨s, hs⟩
  have hF : φ G = FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ P.under ℤ) (𝓞 K ⧸ P) := by
    apply DFunLike.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card]
    exact hf.mk_apply x
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (ℤ ⧸ P.under ℤ) (𝓞 K ⧸ P)).surjective (φ S)
  have he : S = G ^ n.val := by
    apply hinj
    rw [map_pow, hF]
    exact hn.symm
  exact ⟨n.val, congrArg Subtype.val he⟩

end MixedFrob

/-! ## NormUnder -/

namespace MixedFrob

open NumberField

private theorem card_le_of_pow_eq {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hp : 1 < p) (h : ∀ x : F, x ^ p = x) : Nat.card F ≤ p := by
  let := Fintype.ofFinite F
  have hd : Fintype.card F - 1 ∣ p - 1 := by
    apply (FiniteField.forall_pow_eq_one_iff F (p - 1)).mp
    intro x
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ x.ne_zero
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), h, one_mul]
  rw [Nat.card_eq_fintype_card]
  have := Nat.le_of_dvd (by omega : 0 < p - 1) hd
  omega

/-- If arithmetic Frobenius is the identity on the embedded integers of a
subfield, every residue in that subfield is fixed by the prime-power map.
Thus its residue field has degree one over the rational prime field. -/
theorem norm_under {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra E K] {P : Ideal (𝓞 K)} [P.IsMaximal] {g : Gal(K/ℚ)}
    (hf : IsArithFrobAt ℤ g P)
    (hg : ∀ x : 𝓞 E, g • (algebraMap (𝓞 E) (𝓞 K) x) = algebraMap (𝓞 E) (𝓞 K) x) :
    Ideal.absNorm (P.under (𝓞 E)) = Ideal.absNorm (P.under ℤ) := by
  let q := P.under (𝓞 E)
  let p := Ideal.absNorm (P.under ℤ)
  let F := 𝓞 E ⧸ q
  let : Field F := Ideal.Quotient.field q
  have hp : p.Prime := Nat.absNorm_under_prime P
  have hpow (a : F) : a ^ p = a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    symm
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_under, map_sub, map_pow]
    nth_rw 1 [← hg x]
    exact hf (algebraMap (𝓞 E) (𝓞 K) x)
  have hd : p ∣ Ideal.absNorm q := by
    have h := Int.absNorm_under_dvd_absNorm q
    dsimp [q] at h
    rwa [Ideal.under_under] at h
  exact le_antisymm (card_le_of_pow_eq (F := F) hp.one_lt hpow)
    (Nat.le_of_dvd (show 0 < Nat.card F from Nat.card_pos) hd)

end MixedFrob

/-! ## DegreeOne -/

/-! Counting prime ideals of rational prime norm by fixed cosets. -/

namespace MixedFrob

open NumberField
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P : Ideal (𝓞 K)} [P.IsMaximal] {g : Gal(K/ℚ)}
  (H : Subgroup Gal(K/ℚ))
  (E : Type) [Field E] [NumberField E] [Algebra E K] [IsGaloisGroup H E K]

omit [IsGalois ℚ K] [P.IsMaximal] in
/-- A coset represented by u determines the prime below u⁻¹P. -/
private theorem same_under {u v : Gal(K/ℚ)}
    (he : (QuotientGroup.mk u : Gal(K/ℚ) ⧸ H) = QuotientGroup.mk v) :
    (u⁻¹ • P).under (𝓞 E) = (v⁻¹ • P).under (𝓞 E) := by
  have : IsGaloisGroup H (𝓞 E) (𝓞 K) := .of_isFractionRing H (𝓞 E) (𝓞 K) E K
  let h : H := ⟨u⁻¹ * v, QuotientGroup.eq.mp he⟩
  have hh : h • (v⁻¹ • P) = u⁻¹ • P := by
    change (u⁻¹ * v) • (v⁻¹ • P) = _
    rw [mul_smul, smul_inv_smul]
  rw [← hh]
  exact Ideal.under_smul (𝓞 E) (v⁻¹ • P) h

/-- A prime-norm ideal of the fixed field lifts to an ideal whose Frobenius
belongs to the subgroup. -/
private theorem lift_norm_ideal (hf : IsArithFrobAt ℤ g P)
    (htr : P.inertia Gal(K/ℚ) = ⊥)
    (Q : Ideal (𝓞 E)) (hn : Ideal.absNorm Q = Ideal.absNorm (P.under ℤ)) :
    ∃ u : Gal(K/ℚ), u⁻¹ * g * u ∈ H ∧ (u⁻¹ • P).under (𝓞 E) = Q := by
  have : IsGaloisGroup H (𝓞 E) (𝓞 K) := .of_isFractionRing H (𝓞 E) (𝓞 K) E K
  have hp : Nat.Prime (Ideal.absNorm Q) := hn.symm ▸ Nat.absNorm_under_prime P
  have hQ : Q.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (Nat.irreducible_iff_prime.mpr (Nat.prime_iff.mp hp))
  have : NeZero Q := ⟨fun hz => hp.ne_zero (Ideal.absNorm_eq_zero_iff.mpr hz)⟩
  have hbase : Q.under ℤ = P.under ℤ := by
    have h := (Nat.prime_dvd_prime_iff_eq (Nat.absNorm_under_prime Q) hp).mp
      (Int.absNorm_under_dvd_absNorm Q)
    rw [← Int.ideal_span_absNorm_eq_self (Q.under ℤ), h, hn, Int.ideal_span_absNorm_eq_self]
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 K)) :=
    FaithfulSMul.algebraMap_injective _ _
  obtain ⟨T, _, hT, ht⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q
    (⊥ : Ideal (𝓞 K)) (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  change T.under (𝓞 E) = Q at ht
  obtain ⟨v, hv⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 K) Gal(K/ℚ) P T
    (by rw [← Ideal.under_under (B := 𝓞 E) T, ht, hbase])
  subst T
  have : (v • P).IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    ((smul_ne_zero_iff_ne v).mpr (NeZero.ne P))
  obtain ⟨h, hh⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) H (v • P)
  have hf' : IsArithFrobAt ℤ h.val (v • P) := by
    have heq : Nat.card (ℤ ⧸ (v • P).under ℤ) =
        Nat.card (𝓞 E ⧸ (v • P).under (𝓞 E)) := by
      rw [Ideal.under_smul, ht]
      exact hn.symm
    intro x
    rw [heq]
    exact hh x
  have he' : IsArithFrobAt ℤ (v⁻¹ * h.val * v) P := by
    simpa only [inv_inv, inv_smul_smul] using hf'.conj v⁻¹
  have he := IsArithFrobAt.mul_inv_mem_inertia hf he'
  rw [htr, Subgroup.mem_bot, mul_inv_eq_one] at he
  refine ⟨v⁻¹, ?_, by simpa using ht⟩
  rw [he, inv_inv]
  convert! h.property using 1
  group

omit [IsGalois ℚ K] in
/-- At an unramified prime the fixed-coset representation of a prime ideal
is unique, since the decomposition group is generated by Frobenius. -/
private theorem eq_coset_of_same_under (hf : IsArithFrobAt ℤ g P)
    (htr : P.inertia Gal(K/ℚ) = ⊥)
    {u v : Gal(K/ℚ)} (hu : u⁻¹ * g * u ∈ H)
    (he : (u⁻¹ • P).under (𝓞 E) = (v⁻¹ • P).under (𝓞 E)) :
    (QuotientGroup.mk u : Gal(K/ℚ) ⧸ H) = QuotientGroup.mk v := by
  have : IsGaloisGroup H (𝓞 E) (𝓞 K) := .of_isFractionRing H (𝓞 E) (𝓞 K) E K
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 E) (𝓞 K) H _ _ he
  have hstab : v * a.val * u⁻¹ ∈ MulAction.stabilizer Gal(K/ℚ) P := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul]
    change v • (a • (u⁻¹ • P)) = P
    exact (congrArg (fun I : Ideal (𝓞 K) => v • I) ha.symm).trans (smul_inv_smul v P)
  obtain ⟨n, hn⟩ := mem_powers hf htr hstab
  apply QuotientGroup.eq.mpr
  have hm : u⁻¹ * g ^ n * u ∈ H := by
    have hu' : u⁻¹ * g * (u⁻¹)⁻¹ ∈ H := by simpa using hu
    have hpow := H.pow_mem hu' n
    rw [conj_pow, inv_inv] at hpow
    exact hpow
  rw [← hn] at hm
  convert! H.mul_mem hm (H.inv_mem a.property) using 1
  group

/-- Equality between the fixed-coset count and the number of integral ideals
of rational prime norm in a field with Galois subgroup H. -/
theorem degree_one (hf : IsArithFrobAt ℤ g P)
    (htr : P.inertia Gal(K/ℚ) = ⊥) :
    fixedCount H g =
      Nat.card {Q : Ideal (𝓞 E) // Ideal.absNorm Q = Ideal.absNorm (P.under ℤ)} := by
  have : IsGaloisGroup H (𝓞 E) (𝓞 K) := .of_isFractionRing H (𝓞 E) (𝓞 K) E K
  let X := {x : Gal(K/ℚ) ⧸ H // g • x = x}
  have hrep (x : X) : x.val.out⁻¹ * g * x.val.out ∈ H := by
    apply (fixed_mk_iff _ _ _).mp
    rw [QuotientGroup.out_eq']
    exact x.property
  have hnorm (x : X) :
      Ideal.absNorm ((x.val.out⁻¹ • P).under (𝓞 E)) = Ideal.absNorm (P.under ℤ) := by
    let u := x.val.out
    let a : H := ⟨u⁻¹ * g * u, hrep x⟩
    have hconj : IsArithFrobAt ℤ a.val (u⁻¹ • P) := by
      simpa only [inv_inv] using hf.conj u⁻¹
    have : (u⁻¹ • P).IsMaximal := Ideal.IsPrime.isMaximal inferInstance
      ((smul_ne_zero_iff_ne u⁻¹).mpr (NeZero.ne P))
    have h := norm_under (E := E) hconj (fun y => smul_algebraMap a y)
    rwa [Ideal.under_smul ℤ] at h
  let f : X → {Q : Ideal (𝓞 E) // Ideal.absNorm Q = Ideal.absNorm (P.under ℤ)} :=
    fun x => ⟨(x.val.out⁻¹ • P).under (𝓞 E), hnorm x⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y hxy
    apply Subtype.ext
    have he := eq_coset_of_same_under H E hf htr (v := y.val.out)
      (hrep x) (congrArg Subtype.val hxy)
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at he
  · intro Q
    obtain ⟨u, hu, he⟩ := lift_norm_ideal H E hf htr Q.val Q.property
    let x : X := ⟨QuotientGroup.mk u, (fixed_mk_iff _ _ _).mpr hu⟩
    refine ⟨x, Subtype.ext ?_⟩
    exact (same_under H E (P := P) (u := x.val.out) (v := u)
      (QuotientGroup.out_eq' x.val)).trans he

/-- The degree-one formula for the fixed field of an arbitrary subgroup. -/
theorem degree_one_fixed (hf : IsArithFrobAt ℤ g P)
    (htr : P.inertia Gal(K/ℚ) = ⊥) {p : ℕ}
    (hp : P.under ℤ = Ideal.span {(p : ℤ)}) :
    fixedCount H g = Nat.card
      {Q : Ideal (𝓞 (FixedPoints.intermediateField H : IntermediateField ℚ K)) //
        Ideal.absNorm Q = p} := by
  have he := degree_one H (FixedPoints.intermediateField H : IntermediateField ℚ K) hf htr
  simpa only [hp, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using he

end MixedFrob

/-! ## EventualDegree -/

/-! The fixed-coset count applies simultaneously to every subgroup
outside one finite set of rational primes. -/

namespace MixedFrob

open NumberField

/-- Any nonidentity inertia element moves a ring integer whose difference
from its image is divisible by the prime. Taking one such difference for
each automorphism gives a uniform bound for all exceptional primes. -/
theorem eventual_inertia (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ B : ℕ, ∀ P : Ideal (𝓞 K), B < Ideal.absNorm (P.under ℤ) →
      P.inertia Gal(K/ℚ) = ⊥ := by
  classical
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  have moved (s : Gal(K/ℚ)) : ∃ x : 𝓞 K, s ≠ 1 → s • x ≠ x := by
    by_cases hs : s = 1
    · exact ⟨0, fun h => (h hs).elim⟩
    by_contra! hb
    apply hs
    refine eq_of_smul_eq_smul (fun x : 𝓞 K => ?_)
    rw [one_smul]
    exact (hb x).2
  choose x hx using moved
  let I := fun s : Gal(K/ℚ) => Ideal.span ({s • x s - x s} : Set (𝓞 K))
  refine ⟨Finset.univ.sup fun s => Ideal.absNorm (I s), ?_⟩
  intro P hP
  refine eq_bot_iff.mpr ?_
  intro s hs
  rw [Subgroup.mem_bot]
  by_contra hne
  have hI : I s ≠ ⊥ := by
    unfold I
    rw [Ne, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx s hne
  have hle : I s ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr (hs (x s))
  have hd := (Int.absNorm_under_dvd_absNorm P).trans (Ideal.absNorm_dvd_absNorm_of_le hle)
  exact hP.not_ge ((Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)) hd).trans
      (Finset.le_sup (f := fun s => Ideal.absNorm (I s)) (Finset.mem_univ s)))

/-- Every sufficiently large rational prime admits one Frobenius element
whose fixed-coset counts give the prime-norm ideal counts of all fixed fields. -/
theorem eventual_degree_one (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∃ (P : Ideal (𝓞 K)) (_ : P.IsMaximal) (g : Gal(K/ℚ)),
        P.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ g P ∧
        P.inertia Gal(K/ℚ) = ⊥ ∧ ∀ H : Subgroup Gal(K/ℚ),
          fixedCount H g = Nat.card
            {Q : Ideal (𝓞 (FixedPoints.intermediateField H : IntermediateField ℚ K)) //
              Ideal.absNorm Q = p} := by
  obtain ⟨B, hB⟩ := eventual_inertia K
  refine ⟨B, ?_⟩
  intro p hp hbp
  have hpn : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hpn).mpr (Nat.prime_iff_prime_int.mp hp)
  have hinj : Function.Injective (algebraMap ℤ (𝓞 K)) :=
    FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, _, hP, hbase⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (Ideal.span {(p : ℤ)}) (⊥ : Ideal (𝓞 K))
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  change P.under ℤ = Ideal.span {(p : ℤ)} at hbase
  have hn : Ideal.absNorm (P.under ℤ) = p := by
    rw [hbase, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
  have hm : P.IsMaximal := hP.isMaximal (by
    intro h
    rw [h, Ideal.under_def, Ideal.comap_bot_of_injective _ hinj, eq_comm, Ideal.span_singleton_eq_bot] at hbase
    exact hpn hbase)
  have htr := hB P (by rwa [hn])
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) P
  exact ⟨P, hm, g, hbase, hg, htr, fun H => degree_one_fixed H hg htr hbase⟩

end MixedFrob

/-! ## Dyadic -/

namespace Mixed
open Finset

/-- The maximum harmonic contribution of one interval if the prime
count never crosses the threshold. -/
noncomputable def cost (q : Scale) (D : Finset ℕ) : ℝ :=
  2 * ((q.r:ℝ) * q.b + 4 * (1 + q.limit : ℝ) * D.card / q.c)

private theorem cost_one_band {q : Scale} {C : ℕ → Prop} {D I : Finset ℕ}
    (hf : ¬ Count q C) (hc : 0 < q.c) (hd : ∀ d ∈ D, d ∣ q.L)
    (hi : I.card ≤ q.b.choose q.t) {s : ℕ} (hs : 0 < s)
    (hI : ∀ k ∈ I, q.c*s < k ∧ k ≤ q.c*(2*s) ∧
      k.primeFactors.card ≤ q.u ∧ Nat.Coprime k q.L) :
    ∑ k ∈ I, ((hits q C D k).card : ℝ) / k ≤ cost q D := by
  have h₁ : ∑ k ∈ I, (hits q C D k).card ≤
      I.card*(q.r*q.b) + 4*(2*s*(1+q.limit))*D.card := by
    by_contra! hg
    refine hf ⟨D,I,2*s,hd,hi,?_,hg⟩
    intro k hk
    obtain ⟨hlo,hhi,hu,hl⟩ := hI k hk
    exact ⟨by omega,hu,hhi,hl⟩
  have h₂ : I.card ≤ q.c*(2*s) := by
    have hsub : I ⊆ Icc 1 (q.c*(2*s)) := by
      intro k hk
      obtain ⟨hlo,hhi,_⟩ := hI k hk
      exact mem_Icc.mpr ⟨by omega,hhi⟩
    simpa using card_le_card hsub
  have h₃ := h₁.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₂) _)
  calc
    _ ≤ ∑ k ∈ I, ((hits q C D k).card : ℝ) / ((q.c:ℝ) * s) := by
      refine sum_le_sum fun k hk => div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact_mod_cast (hI k hk).1.le
    _ ≤ ((q.c:ℝ)*(2*s)*(q.r*q.b) + 4*(2*s*(1+(q.limit:ℝ)))*D.card) / (q.c*s) := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h₃
    _ = cost q D := by
      unfold cost
      have hcn : (q.c:ℝ) ≠ 0 := by positivity
      have hsn : (s:ℝ) ≠ 0 := by positivity
      field_simp

theorem count_of_harmonic {q : Scale} {C : ℕ → Prop} {D I : Finset ℕ}
    (hc : 0 < q.c) (hd : ∀ d ∈ D, d ∣ q.L)
    (hI : ∀ k ∈ I, q.c < k ∧ k.primeFactors.card ≤ q.u ∧ Nat.Coprime k q.L)
    (hcap : I.card ≤ q.b.choose q.t) (J : ℕ) (hj : ∀ k ∈ I, k ≤ q.c*2^J)
    (hm : J * cost q D < ∑ k ∈ I, ((hits q C D k).card : ℝ) / k) :
    Count q C := by
  by_contra hf
  let f := fun k : ℕ => ((hits q C D k).card : ℝ) / k
  have hbound (j : ℕ) :
      ∑ k ∈ I.filter (fun k => k ≤ q.c*2^j), f k ≤ j * cost q D := by
    induction j with
    | zero =>
      have hh : I.filter (fun k => k ≤ q.c*2^0) = ∅ := by
        apply filter_eq_empty_iff.mpr
        exact fun k hk => by simpa using (hI k hk).1.not_ge
      rw [hh]
      simp
    | succ j ih =>
      let I' := I.filter fun k => k ≤ q.c*2^(j+1)
      have hle : I'.filter (fun k => k ≤ q.c*2^j) ⊆ I.filter (fun k => k ≤ q.c*2^j) :=
        filter_subset_filter _ (filter_subset _ _)
      have hL := (sum_le_sum_of_subset_of_nonneg hle
          (fun k _ _ => show 0 ≤ f k by unfold f; positivity)).trans ih
      have hR : ∑ k ∈ I'.filter (fun k => ¬ k ≤ q.c*2^j), f k ≤ cost q D := by
        refine cost_one_band hf hc hd
          ((card_filter_le _ _).trans ((card_filter_le _ _).trans hcap)) (s := 2^j)
          (by positivity) ?_
        intro k hk
        obtain ⟨hk',hn⟩ := mem_filter.mp hk
        obtain ⟨hki,hu⟩ := mem_filter.mp hk'
        exact ⟨lt_of_not_ge hn, by simpa only [pow_succ'] using hu, (hI k hki).2⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← sum_filter_add_sum_filter_not
        (s := I') (fun k => k ≤ q.c*2^j)]
      exact add_le_add hL hR
  have hz := hbound J
  rw [filter_true_of_mem hj] at hz
  exact hm.not_ge hz

end Mixed

/-! ## Transfer -/

namespace MixedTransfer

open Finset

/-- Separate the progression by whether the quotient (p − 1) / d is
coprime to L. An overlapping sum over prime divisors of L bounds the
discarded mass, and the remaining terms are bounded harmonically. -/
theorem transfer {d c L N : ℕ} (hd : 0 < d) (hl : 0 < L)
    (P : Finset ℕ) (w : ℕ → ℝ) (U : ℝ) (hU : 0 < U)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ U / p)
    (hp : ∀ p ∈ P, d * c + 1 < p ∧ p ≤ N) :
    (∑ p ∈ P.filter (fun p => p ≡ 1 [MOD d]), w p) ≤
    (∑ q ∈ L.primeFactors, ∑ p ∈ P.filter (fun p => p ≡ 1 [MOD d * q]), w p) +
    U / d * ∑ k ∈ (Ioc c N).filter (fun k => k.Coprime L ∧ d * k + 1 ∈ P), (1 : ℝ) / k := by
  let G := (Ioc c N).filter (fun k => k.Coprime L ∧ d * k + 1 ∈ P)
  let f := fun k : ℕ => d * k + 1
  have hbound : (∑ p ∈ P.filter (fun p => p ∈ G.image f), w p) ≤
      U / d * ∑ k ∈ G, (1 : ℝ) / k := by
    have he : P.filter (fun p => p ∈ G.image f) = G.image f := by
      ext p
      rw [mem_filter, and_iff_right_iff_imp]
      intro h
      obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hk).2.2
    have hf : Function.Injective f := by
      intro a b h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)
    rw [he, sum_image hf.injOn, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le c) (mem_Ioc.mp (mem_filter.mp hk).1).1
    calc
      w (f k) ≤ U / (f k : ℝ) := (hw _ (mem_filter.mp hk).2.2).2
      _ ≤ U / ((d : ℝ) * (k : ℝ)) := by
        apply div_le_div_of_nonneg_left hU.le (by positivity)
        unfold f
        push_cast
        exact le_add_of_nonneg_right zero_le_one
      _ = U / d * ((1 : ℝ) / k) := by rw [div_mul_div_comm, mul_one]
  refine le_trans ?_ (add_le_add le_rfl hbound)
  simp only [sum_filter]
  rw [sum_comm (s := L.primeFactors), ← sum_add_distrib]
  refine sum_le_sum fun p hP => ?_
  have hnonneg (q : ℕ) (_ : q ∈ L.primeFactors) :
      0 ≤ if p ≡ 1 [MOD d * q] then w p else 0 := by
    split
    · exact (hw p hP).1
    · exact le_rfl
  have hg : 0 ≤ if p ∈ G.image f then w p else 0 := by
    split
    · exact (hw p hP).1
    · exact le_rfl
  split
  · rename_i hm
    obtain ⟨hlo, hhi⟩ := hp p hP
    obtain ⟨k, he⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ p by omega)).mp hm.symm
    rw [add_comm] at he
    by_cases hc : k.Coprime L
    · have hk : k ∈ G := by
        have hck : c < k := (Nat.mul_lt_mul_left hd).mp (by omega)
        have hkn : k ≤ N := (Nat.le_mul_of_pos_left k hd).trans (by omega)
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hck, hkn⟩, hc, he ▸ hP⟩
      rw [if_pos (mem_image.mpr ⟨k, hk, he.symm⟩ : p ∈ G.image f)]
      exact le_add_of_nonneg_left (sum_nonneg hnonneg)
    · obtain ⟨q, hq, hqk, hqL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hq' := hq.mem_primeFactors hqL hl.ne'
      have hmod : p ≡ 1 [MOD d * q] := by
        apply Nat.ModEq.symm
        rw [Nat.modEq_iff_dvd' (show 1 ≤ p by omega), he, Nat.add_sub_cancel]
        exact Nat.mul_dvd_mul_left d hqk
      have hle := single_le_sum hnonneg hq'
      rw [if_pos hmod] at hle
      exact hle.trans (le_add_of_nonneg_right hg)
  · exact add_nonneg (sum_nonneg hnonneg) hg

end MixedTransfer

/-! ## HarmonicDiscard -/

namespace MixedHarmonic

open Finset

/-- Each distinct prime factor contributes at least two options for a divisor. -/
private theorem divisor_bound {k : ℕ} (hk : k ≠ 0) :
    2 ^ k.primeFactors.card ≤ k.divisorsAntidiagonal.card := by
  rw [← Nat.map_div_right_divisors, card_map, Nat.card_divisors hk, ← prod_const]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro p hp
  have h : k.factorization p ≠ 0 := by
    rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
  omega

/-- The pairs of positive integers with product in S lie in the square [1,N]².
The sum of 1/(ab) over the square factors as a product of harmonic sums. -/
private theorem convolution {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    (∑ k ∈ S, ∑ x ∈ k.divisorsAntidiagonal, (1 : ℝ) / x.1 * (1 / x.2)) ≤
      (∑ k ∈ Icc 1 N, (1 : ℝ) / k) ^ 2 := by
  have hd : Set.PairwiseDisjoint (↑S) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun x ha hb => hab ?_
    exact (Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1
  have hs : S.biUnion Nat.divisorsAntidiagonal ⊆ Icc 1 N ×ˢ Icc 1 N := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := mem_biUnion.mp hx
    have hdiv : ∀ d ∈ k.divisors, d ∈ Icc 1 N := fun d h => mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors h, (Nat.divisor_le h).trans (mem_Icc.mp (hS hk)).2⟩
    exact mem_product.mpr ⟨hdiv _ (Nat.fst_mem_divisors_of_mem_antidiagonal hx),
      hdiv _ (Nat.snd_mem_divisors_of_mem_antidiagonal hx)⟩
  rw [← sum_biUnion hd, sq, sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)

/-- Harmonic weight of integers with more than u distinct prime factors. -/
theorem discard (N u : ℕ) :
    (∑ k ∈ (Finset.Icc 1 N).filter (fun k => u < k.primeFactors.card), (1 : ℝ) / k) ≤
      ((∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k) ^ 2) / 2 ^ u := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ u)).mpr
  rw [sum_mul]
  refine le_trans ?_ (convolution (filter_subset (fun k : ℕ => u < k.primeFactors.card) (Icc 1 N)))
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk, hu⟩ := mem_filter.mp hk
  have hk0 : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hk).1
  have hcard : (2 : ℝ) ^ u ≤ k.divisorsAntidiagonal.card := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hu.le).trans (divisor_bound hk0)
  calc
    (1 : ℝ) / k * 2 ^ u ≤ 1 / k * k.divisorsAntidiagonal.card :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ∑ _ ∈ k.divisorsAntidiagonal, (1 : ℝ) / k := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      rw [div_mul_div_comm, one_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1]

end MixedHarmonic

/-! ## Weighted -/

namespace Mixed
open Finset
open scoped Classical

noncomputable def loss (N u : ℕ) : ℝ :=
  ((∑ k ∈ Icc 1 N, (1 : ℝ) / k)^2) / 2^u

noncomputable def prog (P : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => p ≡ 1 [MOD d]), w p

theorem count_of_progressions {q : Scale} {C : ℕ → Prop} {D P : Finset ℕ}
    {N J : ℕ} {w : ℕ → ℝ} {U δ : ℝ}
    (hc : 0 < q.c) (hd : ∀ d ∈ D, d ∣ q.L)
    (hcap : N ≤ q.b.choose q.t) (hj : N ≤ q.c*2^J)
    (hU : 0 < U) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ U / p)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ q.X^2 ∧ p.Coprime q.L ∧ C p)
    (hb : ∀ d ∈ D, ∀ p ∈ P, d*q.c+1 < p ∧ p ≤ N)
    (hprog : ∀ d ∈ D, (∑ l ∈ q.L.primeFactors, prog P w (d*l)) +
      U / d * (δ + loss N q.u) ≤ prog P w d)
    (hcost : J * cost q D < D.card * δ) : Count q C := by
  let I := (Ioc q.c N).filter fun k => k.primeFactors.card ≤ q.u ∧ k.Coprime q.L
  have hI : ∀ k ∈ I, q.c < k ∧ k.primeFactors.card ≤ q.u ∧ k.Coprime q.L :=
    fun k hk => ⟨(mem_Ioc.mp (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩
  have hh : I.card ≤ N := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    omega
  refine count_of_harmonic hc hd hI (hh.trans hcap) J
    (fun k hk => (mem_Ioc.mp (mem_filter.mp hk).1).2.trans hj) (hcost.trans_le ?_)
  let f (d k : ℕ) := if d*k+1 ∈ P then (1:ℝ)/k else 0
  have hl (d : ℕ) (hdi : d ∈ D) : δ ≤ ∑ k ∈ I, f d k := by
    have hd' := Nat.pos_of_dvd_of_pos (hd d hdi) q.Lpos
    have hi := (hprog d hdi).trans
      (MixedTransfer.transfer hd' q.Lpos P w U hU hw (hb d hdi))
    let S := (Ioc q.c N).filter fun k => k.Coprime q.L ∧ d*k+1 ∈ P
    have h₁ : δ + loss N q.u ≤ ∑ k ∈ S, (1:ℝ)/k :=
      le_of_mul_le_mul_left (le_of_add_le_add_left hi) (by positivity : 0 < U / (d:ℝ))
    rw [← sum_filter_add_sum_filter_not (s := S) (fun k => k.primeFactors.card ≤ q.u)] at h₁
    have h₂ : (∑ k ∈ S.filter (fun k => ¬ k.primeFactors.card ≤ q.u), (1:ℝ)/k) ≤
        loss N q.u := by
      refine le_trans ?_ (MixedHarmonic.discard N q.u)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hk₁).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hhi⟩,by omega⟩
    have h₃ : (∑ k ∈ S.filter (fun k => k.primeFactors.card ≤ q.u), (1:ℝ)/k) ≤
        ∑ k ∈ I, f d k := by
      unfold f
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
      obtain ⟨hk₃,hk₄,hk₅⟩ := mem_filter.mp hk₁
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk₃,hk₂,hk₄⟩,hk₅⟩
    exact le_of_add_le_add_right (h₁.trans (add_le_add h₃ h₂))
  calc
    _ = ∑ _d ∈ D, δ := by simp
    _ ≤ ∑ d ∈ D, ∑ k ∈ I, f d k := sum_le_sum hl
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      unfold f
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
      intro d hdi
      obtain ⟨hmem,hp'⟩ := mem_filter.mp hdi
      exact mem_filter.mpr ⟨hmem,hp _ hp'⟩

end Mixed

/-! ## PhiLoss -/

namespace Mixed

open Finset

/-- The progression at modulus d q loses at least a factor q − 1
in the totient denominator, including when q already divides d. -/
theorem phi_loss (L d : ℕ) (R G : ℝ) (hd : 0 < d) (hR : 0 < R) (hG : 0 < G)
    (h : (∑ q ∈ L.primeFactors, 1 / ((q : ℝ) - 1)) ≤ 1 / (16 * G)) :
    (∑ q ∈ L.primeFactors, 2 * R / ((Nat.totient (d * q) : ℕ) : ℝ)) ≤
      R / (8 * G * (Nat.totient d : ℝ)) := by
  have hφ : 0 < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  calc
    _ ≤ 2 * R / (Nat.totient d : ℝ) * ∑ q ∈ L.primeFactors, 1 / ((q : ℝ) - 1) := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      have hprime := Nat.prime_of_mem_primeFactors hq
      have hq1 : 1 < (q : ℝ) := by exact_mod_cast hprime.one_lt
      rw [div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hφ (sub_pos.mpr hq1))
      have ht := Nat.totient_super_multiplicative d q
      rw [Nat.totient_prime hprime] at ht
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hprime.pos, ← Nat.cast_mul]
      exact_mod_cast ht
    _ ≤ 2 * R / (Nat.totient d : ℝ) * (1 / (16 * G)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = R / (8 * G * (Nat.totient d : ℝ)) := by field_simp; ring

/-- The lower mass for a class pays both the losses at auxiliary
prime factors and the claimed harmonic lower bound. -/
theorem harmonic_lower {G R δ : ℝ} {d : ℕ} (hG : 0 < G) (hR : 0 < R) (hd : 0 < d)
    (hδ : δ ≤ 1 / (16 * G * R)) :
    R / (8 * G * (Nat.totient d : ℝ)) + 2 * R ^ 2 / d * δ ≤
      R / (Nat.totient d : ℝ) / (4 * G) := by
  have hφ : 0 < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hle : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have hsmall : 2 * R ^ 2 / d * δ ≤ R / (8 * G * (Nat.totient d : ℝ)) := by
    calc
      _ ≤ 2 * R ^ 2 / d * (1 / (16 * G * R)) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = R / (8 * G * (d : ℝ)) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left hR.le (by positivity)
        (mul_le_mul_of_nonneg_left hle (by positivity))
  refine le_trans (add_le_add le_rfl hsmall) ?_
  exact le_of_eq (by field_simp; ring)

end Mixed

/-! ## Window -/

namespace Mixed
open NumberField Finset MixedFrob OMA.S_mo_75480
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Finite data common to both prime classes. -/
structure Window (K : Type) [Field K] [NumberField K] (m : ℕ) where
  q : Scale
  D : Finset ℕ
  P : Finset ℕ
  J : ℕ
  R : ℝ
  δ : ℝ
  w : ℕ → ℝ
  g : ℕ → Gal(K/ℚ)
  hc : 0 < q.c
  hd : ∀ d ∈ D, d ∣ q.L
  hcap : q.X^2 ≤ q.b.choose q.t
  hj : q.X^2 ≤ q.c*2^J
  hR : 0 < R
  hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 2*R^2 / p
  hp : ∀ p ∈ P, p.Prime ∧ p ≤ q.X^2 ∧ p.Coprime q.L ∧ m < p
  hb : ∀ d ∈ D, ∀ p ∈ P, d*q.c+1 < p
  hf : ∀ p ∈ P, ∃ (𝔭 : Ideal (𝓞 K)) (_ : 𝔭.IsMaximal),
    𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ (g p) 𝔭
  hsmall : (∑ l ∈ q.L.primeFactors, 1 / ((l : ℝ) - 1)) ≤
    1 / (16 * (Nat.card Gal(K/ℚ) : ℝ))
  hloss : δ + loss (q.X^2) q.u ≤ 1 / (16 * (Nat.card Gal(K/ℚ) : ℝ) * R)
  hcost : J * cost q D < D.card * δ

variable {m : ℕ} (B : Window K m)

noncomputable def traceWeight (σ : Gal(K/ℚ)) (p : ℕ) : ℝ :=
  fixedCount (Subgroup.zpowers σ) (B.g p) * B.w p

def Precise (v : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, d ∣ B.q.L^2 → |prog B.P v d - B.R / (Nat.totient d : ℝ)| ≤
    (B.R / (Nat.totient d : ℝ)) / 6

theorem window_count (σ : Gal(K/ℚ)) (hσ : Even (orderOf σ))
    (h0 : Precise B B.w) (h1 : Precise B (traceWeight B σ))
    (h2 : Precise B (traceWeight B (σ^2))) : Count B.q (FrobSet m σ) := by
  let C := FrobSet m σ
  let G : ℝ := Nat.card Gal(K/ℚ)
  have hG : 0 < G := by unfold G; exact_mod_cast (Nat.card_pos (α := Gal(K/ℚ)))
  have hR := B.hR
  refine count_of_progressions (P := B.P.filter C) (w := B.w) (U := 2 * B.R^2)
    B.hc B.hd B.hcap B.hj (by positivity) (fun p hp => B.hw p (mem_filter.mp hp).1)
    ?_ ?_ ?_ B.hcost
  · intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃,_⟩ := B.hp p h
    exact ⟨h₁,h₂,h₃,he⟩
  · intro d hd p hp
    exact ⟨B.hb d hd p (mem_filter.mp hp).1,(B.hp p (mem_filter.mp hp).1).2.1⟩
  intro d hd
  have hdiv := B.hd d hd
  have hd' := Nat.pos_of_dvd_of_pos hdiv B.q.Lpos
  have hs : (∑ l ∈ B.q.L.primeFactors, prog (B.P.filter C) B.w (d*l)) ≤
      B.R / (8 * G * (Nat.totient d : ℝ)) := by
    refine le_trans ?_ (phi_loss _ _ _ _ hd' hR hG B.hsmall)
    apply sum_le_sum
    intro l hl
    have hdv : d*l ∣ B.q.L^2 := by
      rw [sq]
      exact Nat.mul_dvd_mul hdiv (Nat.dvd_of_mem_primeFactors hl)
    have hsub : prog (B.P.filter C) B.w (d*l) ≤ prog B.P B.w (d*l) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) ?_
      exact fun p hp _ => (B.hw p (mem_filter.mp hp).1).1
    have ha := (abs_le.mp (h0 _ hdv)).2
    rw [mul_div_assoc]
    linarith [show 0 ≤ B.R / (Nat.totient (d*l) : ℝ) by positivity]
  refine (add_le_add_left hs _).trans ((harmonic_lower hG hR hd' B.hloss).trans ?_)
  have hdv : d ∣ B.q.L^2 := by rw [sq]; exact dvd_mul_of_dvd_left hdiv _
  have hz := MixedTaylor.lower_weight
    (a := fun p => (fixedCount (Subgroup.zpowers σ) (B.g p) : ℝ))
    (b := fun p => (fixedCount (Subgroup.zpowers (σ^2)) (B.g p) : ℝ))
    (P := B.P.filter (fun p => p ≡ 1 [MOD d])) (w := B.w)
    (h1 _ hdv) (h2 _ hdv) C hG (fun p hp => (B.hw p (mem_filter.mp hp).1).1)
  have hw : ∀ p ∈ B.P.filter (fun p => p ≡ 1 [MOD d]),
      weight σ (B.g p) ≤ if C p then G else 0 := by
    intro p hp
    split
    · exact weight_le _ _
    · rename_i hn
      apply le_of_not_gt
      intro hpos
      obtain ⟨τ,u,hu,he⟩ := (weight_pos_iff hσ _).mp hpos
      have hp' := (mem_filter.mp hp).1
      obtain ⟨𝔭,h𝔭,hz',hf⟩ := B.hf p hp'
      exact hn ⟨(B.hp p hp').2.2.2,𝔭,h𝔭,hz',u,τ,hu,he ▸ hf⟩
  unfold prog
  have hfilt : (B.P.filter C).filter (fun p => p ≡ 1 [MOD d]) =
      (B.P.filter (fun p => p ≡ 1 [MOD d])).filter C := by
    ext p
    simp [and_assoc, and_left_comm, and_comm]
  rw [hfilt]
  exact hz hw (by linarith)

/-- A formulation involving only averages on rational progressions and
traces of permutation representations, with no lower bound on any
individual Frobenius class as an input. -/
def TraceDistribution : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (m : ℕ)
    (σ : Bool → Gal(K/ℚ)), (∀ i, Even (orderOf (σ i))) →
    ∃ B : Window K m, Precise B B.w ∧
      ∀ i, Precise B (traceWeight B (σ i)) ∧ Precise B (traceWeight B (σ i ^ 2))

theorem of_trace_distribution (h : TraceDistribution) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m := by
  apply of_distribution
  intro K hK hn hg m σ he
  obtain ⟨B,h0,h1⟩ := h K m σ he
  exact ⟨B.q, fun i => window_count B _ (he i) h0 (h1 i).1 (h1 i).2⟩

end Mixed

/-! ## PrimeWeight -/

namespace Mixed

open MixedTaylor

/-- The weight W in (5.2), with X = exp(R²). -/
noncomputable def primeWeight (R p : ℕ) : ℝ :=
  Real.log p / p * window R (Real.log p / R)

lemma window_le_one (R : ℕ) {t : ℝ} (ht : 0 ≤ t) : window R t ≤ 1 := by
  unfold window
  rw [mul_div_assoc, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t), mul_one]
  exact Real.pow_div_factorial_le_exp t ht R

/-- On the retained prime interval the weight is bounded above by 2 R²/p. -/
theorem primeWeight_bounds {R p : ℕ} (hR : 1 ≤ R) (hp : p.Prime)
    (h : (p : ℝ) ≤ Real.exp (2 * (R : ℝ)^2)) :
    0 ≤ primeWeight R p ∧ primeWeight R p ≤ 2*(R : ℝ)^2 / p := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hR₀ : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hl := Real.log_nonneg hp₁
  have ht := div_nonneg hl hR₀.le
  have hu : Real.log p ≤ 2 * (R : ℝ)^2 := (Real.log_le_iff_le_exp hp₀).mpr h
  exact ⟨mul_nonneg (div_nonneg hl hp₀.le) (window_nonneg R ht),
    (mul_le_of_le_one_right (div_nonneg hl hp₀.le) (window_le_one R ht)).trans
      (div_le_div_of_nonneg_right hu hp₀.le)⟩

end Mixed

/-! ## TaylorProgressions -/

/-!
# From an exceptional character to uniform arithmetic progressions
-/

namespace Mixed
open Finset MixedTaylor MixedExceptional

/-- The individual field estimate in (5.3). For the principal character the
series u and v use unrestricted weights. For all other characters they use
the twist at the common level F. The prime q can be deleted from the set of
auxiliary primes for all divisors at once. -/
theorem field_progressions {ι : Type*} {R F : ℕ} [NeZero F] {C T Z A err : ℝ}
    {L : DirichletCharacter ℂ F → ℂ} (e : EulerData F ι Z L)
    (hC : 2 ≤ C) (hT : C ^ 3 < T) (hZ : Z ≤ C * T ^ 12)
    (hL : ∀ χ ≠ (1 : DirichletCharacter ℂ F), ‖L χ‖ ≤ C * T)
    (hR : 1 ≤ R) (hA : 2 ≤ A) (hAT : T ^ 10 ≤ A)
    (hsmall : 2 * (R : ℝ)⁻¹ * (8 * A ^ 3) ^ 2 ≤ 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Coprime F) (w : ℕ → ℝ)
    (u v : DirichletCharacter ℂ F → ℕ → ℂ)
    (hclose : ∀ χ ≠ (1 : DirichletCharacter ℂ F), ‖L χ - u χ 0‖ ≤ (C - 1) / T ^ 10)
    (hrec : ∀ χ, Recurrence (u χ) (v χ))
    (h₀ : A⁻¹ ≤ ‖cleared ((R : ℝ)⁻¹ : ℝ) (u 1) 0‖)
    (hu : ∀ χ j, ‖(if χ = 1 then cleared ((R : ℝ)⁻¹ : ℝ) (u χ) else u χ) j‖ ≤ A ^ (j + 1))
    (htrunc : ∀ χ, ‖((R : ℂ)⁻¹) ^ R * v χ R - twisted P w χ‖ ≤ err) :
    ∃ q : ℕ, q.Prime ∧ ∀ d : ℕ, d ∣ F → ¬ q ∣ d →
      |prog P w d - (R : ℝ) / d.totient| ≤ err + (1 / 2 : ℝ) ^ R := by
  obtain ⟨χ₀, _, hnon⟩ := e.exceptional (fun χ => u χ 0) hC hT hZ hL hclose
  obtain ⟨q, hq, _, hgood⟩ := avoid_exception χ₀
  have hT₀ : 0 < T := lt_trans (pow_pos (by linarith : 0 < C) 3) hT
  let data (χ : DirichletCharacter ℂ F) (hχ : χ ≠ 1 → χ ≠ χ₀) :
      Coefficients (R : ℝ)⁻¹ A (decide (χ = 1)) := {
    u := u χ
    v := v χ
    rec_eq := hrec χ
    h₀ := by
      by_cases hc : χ = 1
      · subst χ
        simpa using h₀
      · simpa [hc] using (inv_anti₀ (pow_pos hT₀ 10) hAT).trans (hnon χ hc (hχ hc))
    hu := fun i => by simpa using hu χ i }
  refine ⟨q, hq, ?_⟩
  intro d hd hdq
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos F)).ne'⟩
  have he : (P.filter fun p : ℕ => (p : ZMod d) = 1) =
      P.filter fun p => p ≡ 1 [MOD d] := by
    ext p
    rw [mem_filter, mem_filter, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  have h := progression_lift hd hR hA hsmall P (fun p hp => (ZMod.isUnit_iff_coprime p F).mpr
    (hP p hp)) w χ₀ (hgood hd hdq) data (fun χ _ => htrunc χ)
  rw [he] at h
  exact h

/-- Subtract degree-one counts before restricting to the desired Frobenius
set. This gives the first estimate in (5.4) for any retained modulus. -/
theorem class_progression {P : Finset ℕ} {R ε G : ℝ} {d : ℕ} {w a b : ℕ → ℝ}
    (C : ℕ → Prop) [DecidablePred C] (hG : 0 < G)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hs : ∀ p ∈ P, a p - b p / 2 ≤ if C p then G else 0)
    (ha : |prog P (fun p => a p * w p) d - R / d.totient| ≤ ε)
    (hb : |prog P (fun p => b p * w p) d - R / d.totient| ≤ ε)
    (he : 6 * ε ≤ R / d.totient) :
    R / d.totient / (4 * G) ≤ prog (P.filter C) w d := by
  unfold prog
  rw [filter_comm]
  exact lower_weight ha hb C hG (fun p hp => hw p (mem_filter.mp hp).1)
    (fun p hp => hs p (mem_filter.mp hp).1) he

/-- The upper estimate in (5.4) also bounds the mass restricted to C. -/
theorem class_upper {P : Finset ℕ} {R ε : ℝ} {d : ℕ} {w : ℕ → ℝ}
    (C : ℕ → Prop) [DecidablePred C]
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (ha : |prog P w d - R / d.totient| ≤ ε)
    (he : 6 * ε ≤ R / d.totient) :
    prog (P.filter C) w d ≤ 2 * R / d.totient := by
  have hs : prog (P.filter C) w d ≤ prog P w d := by
    unfold prog
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) ?_
    exact fun p hp _ => hw p (mem_filter.mp hp).1
  rw [mul_div_assoc]
  linarith [(abs_le.mp ha).2, (abs_nonneg _).trans ha]

/-- Delete at most one auxiliary prime for each field. The result uses
the relative error required by the window argument, simultaneously for
all divisors of the square of the retained product. -/
theorem simultaneous_progressions {ι : Type*} [Fintype ι] {F : ℕ} {Q₀ P : Finset ℕ}
    {R : ℝ} (hR : 0 < R) (hQ : ∀ q ∈ Q₀, Nat.Prime q) (hF : F = (∏ q ∈ Q₀, q)^2)
    (w : ι → ℕ → ℝ) (ε : ι → ℝ) (herr : ∀ i, ε i ≤ R / F / 6)
    (h : ∀ i, ∃ q : ℕ, q.Prime ∧ ∀ d : ℕ, d ∣ F → ¬ q ∣ d →
      |prog P (w i) d - R / d.totient| ≤ ε i) :
    ∃ Q : Finset ℕ, Q ⊆ Q₀ ∧ Q₀.card ≤ Q.card + Fintype.card ι ∧
      ∀ i d, d ∣ (∏ q ∈ Q, q)^2 →
        |prog P (w i) d - R / d.totient| ≤ (R / d.totient) / 6 := by
  classical
  choose q hq hd using h
  let S := (univ : Finset ι).image q
  let Q := Q₀ \ S
  have hsub : Q ⊆ Q₀ := sdiff_subset
  have hcard : S.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
  refine ⟨Q, hsub, card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hcard _), ?_⟩
  intro i d hdQ
  have hdF : d ∣ F := hF.symm ▸ hdQ.trans
    (pow_dvd_pow_of_dvd (prod_dvd_prod_of_subset _ _ id hsub) 2)
  have hq' : ¬ q i ∣ d := by
    intro hdiv
    have hmem := (hq i).dvd_of_dvd_pow (hdiv.trans hdQ)
    obtain ⟨l, hl, hdvd⟩ := ((hq i).prime.dvd_finsetProd_iff id).mp hmem
    have he : q i = l := (Nat.prime_dvd_prime_iff_eq (hq i) (hQ l (hsub hl))).mp hdvd
    exact (mem_sdiff.mp hl).2 (mem_image.mpr ⟨i, mem_univ _, he⟩)
  have hF₀ : 0 < F := by
    rw [hF]
    exact pow_pos (prod_pos fun l hl => (hQ l hl).pos) _
  have hd₀ : 0 < d.totient := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hdF hF₀)
  have hle : d.totient ≤ F := (Nat.totient_le d).trans (Nat.le_of_dvd hF₀ hdF)
  exact ((hd i d hdF hq').trans (herr i)).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hR.le
      (Nat.cast_pos.mpr hd₀) (Nat.cast_le.mpr hle)) (by norm_num))

end Mixed

/-! ## FieldData -/

namespace Mixed
open MixedTaylor MixedExceptional
open scoped Classical

/-- Analytic input for a single field.  For an ordinary number field E,
index the Euler data by prime ideal powers and take w to be the product
of the degree-one count a_E and the weight W.  The series u and v use
the unrestricted weight in place of the principal twist. -/
structure FieldData (F R : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) where
  ne : F ≠ 0
  ι : Type
  C : ℝ
  T : ℝ
  Z : ℝ
  A : ℝ
  err : ℝ
  L : DirichletCharacter ℂ F → ℂ
  e : EulerData F ι Z L
  hC : 2 ≤ C
  hT : C ^ 3 < T
  hZ : Z ≤ C * T ^ 12
  hL : ∀ χ ≠ (1 : DirichletCharacter ℂ F), ‖L χ‖ ≤ C * T
  hR : 1 ≤ R
  hA : 2 ≤ A
  hAT : T ^ 10 ≤ A
  hsmall : 2 * (R : ℝ)⁻¹ * (8 * A ^ 3) ^ 2 ≤ 1
  hP : ∀ p ∈ P, p.Coprime F
  u : DirichletCharacter ℂ F → ℕ → ℂ
  v : DirichletCharacter ℂ F → ℕ → ℂ
  hclose : ∀ χ ≠ (1 : DirichletCharacter ℂ F), ‖L χ - u χ 0‖ ≤ (C - 1) / T ^ 10
  hrec : ∀ χ, Recurrence (u χ) (v χ)
  h₀ : A⁻¹ ≤ ‖cleared ((R : ℝ)⁻¹ : ℝ) (u 1) 0‖
  hu : ∀ χ j, ‖(if χ = 1 then cleared ((R : ℝ)⁻¹ : ℝ) (u χ) else u χ) j‖ ≤ A ^ (j + 1)
  htrunc : ∀ χ, ‖((R : ℂ)⁻¹) ^ R * v χ R - twisted P w χ‖ ≤ err
  herr : err + (1 / 2 : ℝ) ^ R ≤ (R : ℝ) / F / 6

/-- One prime exclusion suffices for all divisors of the common modulus. -/
theorem FieldData.bound {F R : ℕ} {P : Finset ℕ} {w : ℕ → ℝ}
    (b : FieldData F R P w) :
    ∃ q : ℕ, q.Prime ∧ ∀ d : ℕ, d ∣ F → ¬ q ∣ d →
      |prog P w d - (R : ℝ) / d.totient| ≤ (R : ℝ) / F / 6 := by
  let : NeZero F := ⟨b.ne⟩
  obtain ⟨q,hq,hd⟩ := field_progressions b.e b.hC b.hT b.hZ b.hL b.hR b.hA b.hAT
    b.hsmall P b.hP w b.u b.v b.hclose b.hrec b.h₀ (fun χ j => by by_cases hh : χ = 1 <;> simpa [hh] using b.hu χ j) b.htrunc
  exact ⟨q,hq,fun d hdF hqd => (hd d hdF hqd).trans b.herr⟩

end Mixed

/-! ## Raw -/

namespace Mixed
open NumberField Finset MixedFrob
open scoped Classical

noncomputable def band (R : ℕ) : Finset ℕ :=
  (Icc 1 ⌊Real.exp (2 * (R:ℝ)^2)⌋₊).filter fun p =>
    p.Prime ∧ Real.exp ((R:ℝ)^2 / 2) ≤ (p:ℝ)

theorem in_band {p R : ℕ} (hp : p ∈ band R) :
    p.Prime ∧ Real.exp ((R:ℝ)^2/2) ≤ p ∧ (p:ℝ) ≤ Real.exp (2*(R:ℝ)^2) := by
  obtain ⟨h,hp',hle⟩ := mem_filter.mp hp
  exact ⟨hp',hle,(Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp h).2⟩

def level (Q : Finset ℕ) := (∏ q ∈ Q, q)^2

def Family (B R : ℕ) (Q : Finset ℕ) : Prop :=
  B ≤ R ∧ (∀ q ∈ Q, q.Prime ∧ B < q) ∧
    (level Q : ℝ) ≤ Real.exp ((Real.log R)^8)

noncomputable def degreeWeight (E : Type) [Field E] [NumberField E] (R p : ℕ) : ℝ :=
  (Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = p} : ℝ) * primeWeight R p

/-- Weighted prime-ideal estimate, allowing a single omitted prime at each level. -/
def IdealEstimate : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], ∃ B : ℕ, ∀ (R : ℕ) (Q : Finset ℕ),
    Family B R Q → ∃ l : ℕ, l.Prime ∧ ∀ d : ℕ, d ∣ level Q → ¬ l ∣ d →
      |prog (band R) (degreeWeight E R) d - (R:ℝ) / d.totient| ≤ (R:ℝ) / level Q / 6

/-- The elementary parameters independent of any number field. -/
structure Fit (G R : ℕ) (Q : Finset ℕ) where
  q : Scale
  D : Finset ℕ
  J : ℕ
  δ : ℝ
  hL : q.L = ∏ l ∈ Q, l
  hc : 0 < q.c
  hd : ∀ d ∈ D, d ∣ q.L
  hcap : q.X^2 ≤ q.b.choose q.t
  hj : q.X^2 ≤ q.c*2^J
  hx : Real.exp (2*(R:ℝ)^2) ≤ (q.X:ℝ)^2
  hb : ((q.L*q.c+1:ℕ):ℝ) < Real.exp ((R:ℝ)^2/2)
  hsmall : (∑ l ∈ q.L.primeFactors, 1 / ((l : ℝ) - 1)) ≤ 1 / (16 * (G:ℝ))
  hloss : δ + loss (q.X^2) q.u ≤ 1 / (16 * (G:ℝ) * R)
  hcost : J * cost q D < D.card * δ

def ParameterSupply : Prop :=
  ∀ B G : ℕ, 0 < G → ∃ (R : ℕ) (Q₀ : Finset ℕ), 1 ≤ R ∧ Family B R Q₀ ∧
    (B:ℝ) < Real.exp ((R:ℝ)^2/2) ∧
    ∀ Q ⊆ Q₀, Q₀.card ≤ Q.card + 5 → Nonempty (Fit G R Q)

theorem Family.mono {A B R : ℕ} {Q : Finset ℕ} (h : Family B R Q) (hab : A ≤ B) :
    Family A R Q := ⟨hab.trans h.1, fun q hq => ⟨(h.2.1 q hq).1,hab.trans_lt
      (h.2.1 q hq).2⟩,h.2.2⟩

theorem fixed_top {G : Type} [Group G] [Finite G] (g : G) :
    fixedCount ⊤ g = 1 := by
  have hh := card_conjugators (⊤ : Subgroup G) g
  have he : conjugators (⊤ : Subgroup G) g = Set.univ := by ext; simp [conjugators]
  rw [he, Set.ncard_univ, Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv] at hh
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hh.symm.trans (one_mul _).symm)

end Mixed

/-! ## System -/

namespace Mixed
open NumberField Finset MixedFrob OMA.S_mo_75480
open scoped Classical

def CoefficientSupply : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], ∃ B : ℕ, ∀ (R : ℕ) (Q : Finset ℕ),
    Family B R Q → Nonempty (FieldData (level Q) R (band R) (degreeWeight E R))

theorem ideal_estimate (h : CoefficientSupply) : IdealEstimate := by
  intro E hE hN
  obtain ⟨B,hB⟩ := h E
  exact ⟨B,fun R Q hf => (hB R Q hf).some.bound⟩

private abbrev Index5 := Option (Bool × Bool)

variable {K : Type} [Field K] [NumberField K]

private def groups5 (σ : Bool → Gal(K/ℚ)) : Index5 → Subgroup Gal(K/ℚ)
  | none => ⊤
  | some (i,false) => Subgroup.zpowers (σ i)
  | some (i,true) => Subgroup.zpowers (σ i ^ 2)

private theorem precise_congr {m : ℕ} (B : Window K m) {f g : ℕ → ℝ}
    (h : ∀ p ∈ B.P, f p = g p) (hf : Precise B f) : Precise B g := by
  intro d hd
  have he : prog B.P g d = prog B.P f d :=
    sum_congr rfl fun p hp => (h p (mem_filter.mp hp).1).symm
  rw [he]
  exact hf d hd

theorem trace_of_ideal (h : IdealEstimate) (hpar : ParameterSupply) : TraceDistribution := by
  intro K hK hn hg m σ _
  let H := groups5 σ
  let E := fun i => (FixedPoints.intermediateField (H i) : IntermediateField ℚ K)
  choose A hA using fun i => h (E i)
  obtain ⟨B,hB⟩ := eventual_degree_one K
  let T := max (max B m) (univ.sup A)
  obtain ⟨R,Q₀,hR,hFam,hT,hfit⟩ := hpar T (Nat.card Gal(K/ℚ)) Nat.card_pos
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hfam (i : Index5) : Family (A i) R Q₀ :=
    hFam.mono ((le_sup (f := A) (mem_univ i)).trans (le_max_right _ _))
  obtain ⟨Q,hQ,hnum,hw⟩ := simultaneous_progressions (P := band R) (F := level Q₀)
    hR' (fun q hq => (hFam.2.1 q hq).1) rfl (fun i => degreeWeight (E i) R)
    (fun _ => (R:ℝ) / level Q₀ / 6) (fun _ => le_rfl) (fun i => hA i R Q₀ (hfam i))
  have hfive : Fintype.card Index5 = 5 := by simp [Index5]
  rw [hfive] at hnum
  obtain ⟨f⟩ := hfit Q hQ hnum
  have ht (p : ℕ) (hp : p ∈ band R) : B < p ∧ m < p := by
    have hz : T < p := Nat.cast_lt.mp (hT.trans_le (in_band hp).2.1)
    unfold T at hz
    omega
  have hgood (p : ℕ) (hp : p ∈ band R) := hB p (in_band hp).1 (ht p hp).1
  choose! P hP g hgg using hgood
  have hl (p : ℕ) (hp : p ∈ band R) : f.q.L*f.q.c+1 < p :=
    Nat.cast_lt.mp (f.hb.trans_le (in_band hp).2.1)
  let W : Window K m := {
    q := f.q
    D := f.D
    P := band R
    J := f.J
    R := R
    δ := f.δ
    w := primeWeight R
    g := g
    hc := f.hc
    hd := f.hd
    hcap := f.hcap
    hj := f.hj
    hR := hR'
    hw := fun _ hp => primeWeight_bounds hR (in_band hp).1 (in_band hp).2.2
    hp := fun p hp => by
      have hpl := hl p hp
      have hlp : f.q.L < p := lt_of_le_of_lt
        ((Nat.le_mul_of_pos_right _ f.hc).trans (Nat.le_succ _)) hpl
      refine ⟨(in_band hp).1, ?_, ?_, (ht p hp).2⟩
      · exact_mod_cast ((in_band hp).2.2.trans f.hx)
      · exact (in_band hp).1.coprime_iff_not_dvd.mpr
          (fun hd => hlp.not_ge (Nat.le_of_dvd f.q.Lpos hd))
    hb := fun d hd p hp => lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_dvd f.q.Lpos (f.hd d hd))) _)
      (hl p hp)
    hf := fun p hp => ⟨P p,hP p hp,(hgg p hp).1,(hgg p hp).2.1⟩
    hsmall := f.hsmall
    hloss := f.hloss
    hcost := f.hcost }
  have hap (i : Index5) : Precise W
      (fun p => (fixedCount (H i) (g p) : ℝ) * primeWeight R p) := by
    refine precise_congr W (f := degreeWeight (E i) R) ?_ ?_
    · intro p hp
      rw [(hgg p hp).2.2.2 (H i)]
      rfl
    · intro d hd
      change d ∣ f.q.L^2 at hd
      rw [f.hL] at hd
      exact hw i d hd
  refine ⟨W,?_,fun i => ⟨hap (some (i,false)),hap (some (i,true))⟩⟩
  refine precise_congr W ?_ (hap none)
  intro p _
  change (fixedCount ⊤ (g p) : ℝ) * primeWeight R p = primeWeight R p
  rw [fixed_top, Nat.cast_one, one_mul]

theorem of_estimates (h : IdealEstimate) (hpar : ParameterSupply) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  of_trace_distribution (trace_of_ideal h hpar)

theorem of_coefficients (h : CoefficientSupply) (hpar : ParameterSupply) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  of_estimates (ideal_estimate h) hpar

end Mixed

/-! ## Smooth -/

namespace Mixed

open Finset

/-- Every prime power dividing the least common multiple of the shifted
primes divides one of those shifts. There are at most y distinct primes. -/
theorem smooth_lcm_le (Q : Finset ℕ) {Y y : ℕ} (hY : 2 ≤ Y)
    (hq : ∀ q ∈ Q, q.Prime) (hbound : ∀ q ∈ Q, q ≤ Y)
    (hsmooth : ∀ q ∈ Q, ∀ p ∈ (q - 1).primeFactors, p ≤ y) :
    Q.lcm (fun q => q - 1) ≤ Y ^ y := by
  let e := Q.lcm (fun q => q - 1)
  have hn : ∀ q ∈ Q, q - 1 ≠ 0 :=
    fun q h => (Nat.sub_pos_of_lt (hq q h).one_lt).ne'
  have he : e ≠ 0 := lcm_ne_zero_iff.mpr hn
  have hf (p : ℕ) (hp : p ∈ e.primeFactors) :
      p ≤ y ∧ p ^ e.factorization p ≤ Y := by
    have hne : Q.Nonempty := by
      by_contra! h
      simp [e, h] at hp
    obtain ⟨q, hqQ, hmax⟩ := Q.exists_mem_eq_sup hne (fun q => (q - 1).factorization p)
    have heq : e.factorization p = (q - 1).factorization p :=
      (factorization_lcm (f := fun q => q - 1) hn p).trans hmax
    have hp' : p ∈ (q - 1).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, ← heq]
      exact Finsupp.mem_support_iff.mp (show p ∈ e.factorization.support from hp)
    refine ⟨hsmooth q hqQ p hp', ?_⟩
    rw [heq]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (hn q hqQ)) (Nat.ordProj_dvd (q - 1) p)).trans
      ((Nat.sub_le q 1).trans (hbound q hqQ))
  have hcard : e.primeFactors.card ≤ y := by
    have hs : e.primeFactors ⊆ Icc 1 y :=
      fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, (hf p hp).1⟩
    simpa using card_le_card hs
  calc
    e = ∏ p ∈ e.primeFactors, p ^ e.factorization p := Nat.prod_primeFactors_pow_factorization he
    _ ≤ ∏ _p ∈ e.primeFactors, Y := prod_le_prod' fun p hp => (hf p hp).2
    _ = Y ^ e.primeFactors.card := prod_const _
    _ ≤ Y ^ y := Nat.pow_le_pow_right (by omega) hcard

/-- A common positive exponent for the units modulo the product of the
auxiliary primes, with a bound depending on their smoothness. -/
theorem smooth_exponent (Q : Finset ℕ) {Y y : ℕ} (hY : 2 ≤ Y)
    (hq : ∀ q ∈ Q, q.Prime) (hbound : ∀ q ∈ Q, q ≤ Y)
    (hsmooth : ∀ q ∈ Q, ∀ p ∈ (q - 1).primeFactors, p ≤ y) :
    ∃ e : ℕ, 0 < e ∧ e ≤ Y ^ y ∧ ∀ x : (ZMod (∏ q ∈ Q, q))ˣ, x ^ e = 1 := by
  have hpos : Q.lcm (fun q => q - 1) ≠ 0 :=
    lcm_ne_zero_iff.mpr fun q h => (Nat.sub_pos_of_lt (hq q h).one_lt).ne'
  refine ⟨_, Nat.pos_of_ne_zero hpos, smooth_lcm_le Q hY hq hbound hsmooth, ?_⟩
  have hpair : Set.Pairwise (Q : Set ℕ) (fun a b => Nat.Coprime a b) :=
    fun a ha b hb hab => (Nat.coprime_primes (hq a ha) (hq b hb)).mpr hab
  have hd : ArithmeticFunction.carmichael (∏ q ∈ Q, q) ∣ Q.lcm (fun q => q - 1) := by
    rw [ArithmeticFunction.carmichael_finsetProd (f := fun q => q) hpair]
    apply Finset.lcm_dvd
    intro q h
    have hdiv := ArithmeticFunction.carmichael_dvd_totient q
    rw [Nat.totient_prime (hq q h)] at hdiv
    exact hdiv.trans (dvd_lcm (f := fun q => q - 1) h)
  intro x
  obtain ⟨a, ha⟩ := hd
  rw [ha, pow_mul, ArithmeticFunction.pow_carmichael, one_pow]

/-- A product of distinct primes has one divisor for each subset. -/
theorem smooth_divisors_card (Q : Finset ℕ) (hq : ∀ q ∈ Q, q.Prime) :
    (∏ q ∈ Q, q).divisors.card = 2 ^ Q.card := by
  have hs : Squarefree (∏ q ∈ Q, q) := by
    refine squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
      fun a ha => (hq a ha).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hq a ha) (hq b hb)).mpr hab)
  rw [Nat.card_divisors hs.ne_zero, Nat.primeFactors_prod hq]
  calc
    _ = ∏ _q ∈ Q, (2 : ℕ) := by
      refine prod_congr rfl fun q h => ?_
      rw [Nat.factorization_eq_one_of_squarefree hs (hq q h) (dvd_prod_of_mem (fun q => q) h)]
    _ = _ := prod_const _

end Mixed

/-! ## ScaleSize -/

namespace Mixed

/-- Size bounds for the dyadic range, the number of subset products and
the gap between different possible products. -/
theorem scale_size {R : ℕ} (hR : 100 ≤ R) :
    let X : ℕ := 2 ^ (2 * R ^ 2)
    let J := 4 * R ^ 2
    X ^ 2 ≤ (2 * J).choose J ∧ X ^ 2 = 2 ^ J ∧ (X ^ 2) ^ J < 2 ^ (J ^ 2 + 1) ∧
      Real.exp (2 * (R : ℝ) ^ 2) ≤ (X : ℝ) ^ 2 := by
  intro X J
  have hr : 0 < R := by omega
  have hj : 4 ≤ J := Nat.le_mul_of_pos_right _ (by positivity)
  have hx : X ^ 2 = 2 ^ J := by
    unfold X J
    rw [← pow_mul]
    congr 1
    ring
  refine ⟨?_, hx, ?_, ?_⟩
  · rw [hx]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < J by omega)
    calc
      J * 2 ^ J ≤ 2 ^ J * 2 ^ J := Nat.mul_le_mul_right _ J.lt_two_pow_self.le
      _ = 4 ^ J := by rw [← mul_pow, show 2 * 2 = (4 : ℕ) by decide]
      _ ≤ J * Nat.centralBinom J := (Nat.four_pow_lt_mul_centralBinom J hj).le
  · rw [hx, ← pow_mul, ← sq]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  · have hx' : (X : ℝ) ^ 2 = 2 ^ J := by exact_mod_cast hx
    rw [hx', ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    unfold J
    push_cast
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc
      _ = 4 * (R : ℝ) ^ 2 * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- The harmonic cost of discarding multipliers with many prime factors
is at most half the available budget. -/
theorem scale_loss {R G u : ℕ} (hR : 100 ≤ R) (hG : 0 < G) (hg : G ≤ R)
    (hu : R ^ 100 ≤ 2 ^ u) :
    loss ((2 ^ (2 * R ^ 2)) ^ 2) u ≤ 1 / (32 * (G : ℝ) * R) := by
  have hr : 100 ≤ (R : ℝ) := by exact_mod_cast hR
  have hgr : (G : ℝ) ≤ R := by exact_mod_cast hg
  have h32 : (32 : ℝ) ≤ R := by linarith
  let N := (2 ^ (2 * R ^ 2)) ^ 2
  have hsum : (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k) ≤ (R : ℝ) ^ 3 := by
    calc
      _ ≤ 1 + Real.log (N : ℝ) := by
        simpa only [one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log N
      _ ≤ 1 + 4 * (R : ℝ) ^ 2 := by
        unfold N
        push_cast
        rw [Real.log_pow, Real.log_pow]
        push_cast
        have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (R : ℝ))]
      _ ≤ (R : ℝ) ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (R : ℝ))]
  unfold loss
  have hr0 : 0 < R := by omega
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ ((R : ℝ) ^ 3) ^ 2 * ((R : ℝ) * R * R) := by gcongr
    _ = (R : ℝ) ^ 9 := by ring
    _ ≤ (R : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ (2 : ℝ) ^ u := by exact_mod_cast hu

end Mixed

/-! ## ScaleCost -/

namespace Mixed

/-- With the chosen range of multipliers, the cost of all dyadic
intervals is strictly smaller than the remaining total mass. -/
theorem scale_cost {R G : ℕ} {D : Finset ℕ} {q : Scale}
    (hR : 100 ≤ R) (hg : 0 < G) (hG : G ≤ R)
    (hb : q.b = 2 * (4 * R ^ 2)) (hc : R ^ 10 * (1 + q.limit) ≤ q.c)
    (hr : q.r * R ^ 10 ≤ D.card) (hD : 0 < D.card) :
    (↑(4 * R ^ 2 : ℕ) : ℝ) * cost q D < D.card * (1 / (32 * (G : ℝ) * R)) := by
  have hpos : 0 < R := by omega
  have h100 : (100 : ℝ) ≤ R := by exact_mod_cast hR
  have hgr : (G : ℝ) ≤ R := by exact_mod_cast hG
  have hr' : (q.r : ℝ) ≤ D.card / (R : ℝ) ^ 10 := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast hr
  have hc' : (R : ℝ) ^ 10 * (1 + q.limit : ℝ) ≤ q.c := by exact_mod_cast hc
  have h4 : (4 : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by nlinarith
  have hcst : 4 * (1 + q.limit : ℝ) * D.card / q.c ≤
      4 * (R : ℝ) ^ 2 * (D.card / (R : ℝ) ^ 10) := by
    calc
      _ ≤ 4 * (1 + q.limit : ℝ) * D.card / ((R : ℝ) ^ 10 * (1 + q.limit : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc'
      _ = 4 * (D.card / (R : ℝ) ^ 10) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  unfold cost
  rw [hb]
  push_cast
  calc
    _ ≤ 4 * (R : ℝ) ^ 2 * (2 * (D.card / (R : ℝ) ^ 10 * (2 * (4 * (R : ℝ) ^ 2)) +
        4 * (R : ℝ) ^ 2 * (D.card / (R : ℝ) ^ 10))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hr' (by positivity)) hcst)
        (by positivity)) (by positivity)
    _ = D.card * (96 / (R : ℝ) ^ 6) := by field_simp; ring
    _ < D.card * (1 / (32 * (R : ℝ) * R)) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have hl : (100 : ℝ) ^ 4 ≤ (R : ℝ) ^ 4 := by gcongr
      field_simp
      linarith
    _ ≤ _ := by gcongr

end Mixed

/-! ## SizeExp -/

namespace Mixed
open Finset
private theorem exp_bound {n : ℕ} (hn : 10000 ≤ n) :
    2 * (2*(n^8)^2 + 10000*n^4 + 2) ≤ (2^(4*n^2) : ℕ)^2 := by
  have hn' : 1 ≤ n := by omega
  have ha : n^4 ≤ n^16 := Nat.pow_le_pow_right hn' (by decide)
  have hb : 1 ≤ n^16 := one_le_pow₀ hn'
  calc
    _ ≤ 2^16*n^16 := by rw [← pow_mul]; norm_num; omega
    _ ≤ 2^16*(2^n)^16 := by gcongr; exact (Nat.lt_two_pow_self).le
    _ = 2^(16+n*16) := by rw [pow_add,pow_mul]
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

theorem size_exp {n B : ℕ} {Q : Finset ℕ}
    (hn : 10000 ≤ n) (hB : B ≤ n) (hz : (∏ l ∈ Q, l) < 2 ^ (2 * (n ^ 8) ^ 2)) :
    let R : ℕ := 2 ^ (4*n^2)
    (level Q : ℝ) ≤ Real.exp ((Real.log R)^8) ∧
    (B : ℝ) < Real.exp ((R:ℝ)^2/2) ∧
    ((2^(2*(n^8)^2)*2^(10000*n^4)+1 : ℕ):ℝ) < Real.exp ((R:ℝ)^2/2) := by
  intro R
  have hln : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlu : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  constructor
  · have hR : 2*(n:ℝ)^2 ≤ Real.log R := by
      unfold R
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hln (sq_nonneg (n:ℝ))]
    calc
      _ ≤ ((2:ℝ)^(2*(n^8)^2))^2 := by
        unfold level
        exact_mod_cast Nat.pow_le_pow_left hz.le 2
      _ = Real.exp ((2:ℝ)*(2*((n:ℝ)^8)^2)*Real.log 2) := by
        rw [← Real.exp_log (show 0 < ((2:ℝ)^(2*(n^8)^2))^2 by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        ring_nf
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hR 8)
        nlinarith [mul_le_mul_of_nonneg_left hlu (show 0 ≤ (n:ℝ)^16 by positivity),
          show 0 ≤ (n:ℝ)^16 by positivity]
  let k := 2*(n^8)^2 + 10000*n^4
  have hk : (↑(k+2 : ℕ):ℝ) ≤ (R:ℝ)^2/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact_mod_cast exp_bound hn
  have hk' : (↑(2^k+1 : ℕ):ℝ) < Real.exp ((R:ℝ)^2/2) := by
    have ha : 2^k+1 ≤ (2:ℕ)^(k+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^k := by positivity
      omega
    refine lt_of_le_of_lt (Nat.cast_le.mpr ha) ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow]
    refine lt_of_lt_of_le ?_ hk
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlu (show 0 ≤ (k:ℝ) by positivity)]
  constructor
  · refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) hk'
    have hs : n ≤ n^4 := by simpa using Nat.pow_le_pow_right (n := n) (by omega) (show 1 ≤ 4 by decide)
    have hh : n ≤ k := by unfold k; omega
    exact hB.trans (hh.trans ((Nat.lt_two_pow_self).le.trans (Nat.le_succ _)))
  · rw [← pow_add]
    exact hk'
end Mixed

/-! ## NatSizes -/

namespace Mixed

open Finset

/-- Bounding each factor by Y costs at most Y² binary digits in total. -/
theorem size_product {Q : Finset ℕ} {Y : ℕ} (hY : 0 < Y)
    (hq : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ Y) :
    (∏ q ∈ Q, q) < 2 ^ (2 * Y ^ 2) := by
  have hc : Q.card ≤ Y := by
    have hs : Q ⊆ Icc 1 Y := fun q h => mem_Icc.mpr (hq q h)
    simpa using card_le_card hs
  calc
    _ ≤ ∏ _q ∈ Q, Y := prod_le_prod' fun q h => (hq q h).2
    _ = Y ^ Q.card := prod_const _
    _ ≤ (2 ^ Y) ^ Y := (Nat.pow_le_pow_right hY hc).trans (Nat.pow_le_pow_left
      Y.lt_two_pow_self.le _)
    _ = 2 ^ (Y ^ 2) := by rw [← pow_mul, sq]
    _ < _ := Nat.pow_lt_pow_right (by decide : 1 < 2) (by
      have h : 0 < Y ^ 2 := by positivity
      omega)

/-- The lower cutoff c absorbs the cost of the short divisor bound. -/
theorem size_cutoff {n : ℕ} (hn : 0 < n) :
    let R := 2 ^ (4 * n ^ 2)
    R ^ 10 * (1 + ((4 * R ^ 2) ^ 2 + 2) ^ (400 * n ^ 2)) ≤
      (2 : ℕ) ^ (10000 * n ^ 4) := by
  intro R
  have hr : 0 < R := by unfold R; positivity
  have hbase : (4 * R ^ 2) ^ 2 + 2 ≤ 2 ^ (5 + (4 * n ^ 2) * 4) := by
    calc
      _ ≤ 32 * R ^ 4 := by
        have h : 0 < R ^ 4 := by positivity
        nlinarith
      _ = _ := by rw [pow_add, pow_mul 2 (4 * n ^ 2), show (2 : ℕ) ^ 5 = 32 by decide]
  let a := (5 + (4 * n ^ 2) * 4) * (400 * n ^ 2)
  have hp : ((4 * R ^ 2) ^ 2 + 2) ^ (400 * n ^ 2) ≤ 2 ^ a := by
    unfold a
    rw [pow_mul 2 (5 + (4 * n ^ 2) * 4)]
    exact Nat.pow_le_pow_left hbase _
  have he : (4 * n ^ 2) * 10 + (a + 1) ≤ 10000 * n ^ 4 := by
    have h1 : 1 ≤ n ^ 2 := by change 0 < n ^ 2; positivity
    have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by decide)
    unfold a
    linarith
  calc
    _ ≤ R ^ 10 * (2 * 2 ^ a) := Nat.mul_le_mul_left _ (by
      rw [two_mul]
      exact Nat.add_le_add (show 0 < 2 ^ a by positivity) hp)
    _ = 2 ^ ((4 * n ^ 2) * 10 + (a + 1)) := by
      rw [pow_add, pow_succ' 2 a, pow_mul 2 (4 * n ^ 2)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

/-- The power-of-two divisor budget absorbs the costs of the exponent,
the modulus length and the short divisor threshold. -/
theorem size_budget {n : ℕ} (hn : 10000 ≤ n) (y : ℕ) :
    let R := 2 ^ (4 * n ^ 2)
    let Y := n ^ 8
    let z := 2 * Y ^ 2
    let c := 2 ^ (10000 * n ^ 4)
    let u := 400 * n ^ 2
    2 * ((Y ^ y * z) * c + u) * R ^ 10 ≤ Y ^ y * 2 ^ (n ^ 7) := by
  intro R Y z c u
  have hn0 : 0 < n := by omega
  have hY : 0 < Y := by unfold Y; positivity
  have hz0 : 0 < z := by unfold z; positivity
  have h24 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn0 (by decide)
  have hu : u ≤ Y ^ y * z * c := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left c (by positivity))
    exact le_trans (show u ≤ 10000 * n ^ 4 by unfold u; omega)
      Nat.lt_two_pow_self.le
  have hz : z ≤ 2 ^ (1 + n * 16) := by
    calc
      z = 2 * n ^ 16 := by unfold z Y; rw [← pow_mul]
      _ ≤ 2 * (2 ^ n) ^ 16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n.lt_two_pow_self.le _)
      _ = 2 ^ (1 + n * 16) := by rw [pow_add, pow_one, pow_mul]
  have he : 2 + (1 + n * 16) + 10000 * n ^ 4 + (4 * n ^ 2) * 10 ≤ n ^ 7 := by
    have h3 : 100000 ≤ n ^ 3 :=
      le_trans (by decide : 100000 ≤ (10000 : ℕ) ^ 3) (Nat.pow_le_pow_left hn _)
    have h7 : 100000 * n ^ 4 ≤ n ^ 7 := by
      exact (Nat.mul_le_mul_right (n ^ 4) h3).trans_eq (by ring)
    have h14 : n ≤ n ^ 4 := Nat.le_self_pow (by decide) n
    omega
  have hprod : 4 * z * c * R ^ 10 ≤ 2 ^ (n ^ 7) := by
    calc
      _ ≤ 4 * 2 ^ (1 + n * 16) * c * R ^ 10 := by gcongr
      _ = 2 ^ (2 + (1 + n * 16) + 10000 * n ^ 4 + (4 * n ^ 2) * 10) := by
        rw [pow_add 2 _ ((4 * n ^ 2) * 10), pow_add 2 _ (10000 * n ^ 4),
          pow_add 2 2, pow_mul 2 (4 * n ^ 2), show (2 : ℕ) ^ 2 = 4 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  calc
    _ ≤ 2 * (Y ^ y * z * c + Y ^ y * z * c) * R ^ 10 := by gcongr
    _ = Y ^ y * (4 * z * c * R ^ 10) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hprod

end Mixed

/-! ## Auxiliary -/

namespace Mixed
open Finset OMA.S_mo_75480

/-- Explicit bounds on a set of smooth shifted primes before any deletions. -/
structure Auxiliary (B G : ℕ) where
  R : ℕ
  Q : Finset ℕ
  Y : ℕ
  y : ℕ
  z : ℕ
  c : ℕ
  u : ℕ
  hR : 100 ≤ R
  hG : G ≤ R
  hF : Family B R Q
  hB : (B:ℝ) < Real.exp ((R:ℝ)^2/2)
  hY : 2 ≤ Y
  hq : ∀ l ∈ Q, l ≤ Y
  hs : ∀ l ∈ Q, ∀ p ∈ (l-1).primeFactors, p ≤ y
  hz : (∏ l ∈ Q, l) < 2^z
  hc : R^10 * (1 + ((4*R^2)^2+2)^u) ≤ c
  hu : R^100 ≤ 2^u
  hb : (((2^z*c+1:ℕ):ℝ)) < Real.exp ((R:ℝ)^2/2)
  hsmall : (∑ l ∈ Q, 1 / ((l:ℝ)-1)) ≤ 1 / (16 * (G:ℝ))
  hcard : 2 * (((Y^y)*z)*c + u) * R^10 ≤ 2^(Q.card - 5)

def SmoothSupply : Prop := ∀ B G : ℕ, 0 < G → Nonempty (Auxiliary B G)

theorem parameters_of_smooth (h : SmoothSupply) : ParameterSupply := by
  intro B G hg
  obtain ⟨a⟩ := h B G hg
  have hR : 0 < a.R := lt_of_lt_of_le (by decide : 0 < 100) a.hR
  refine ⟨a.R,a.Q,hR,a.hF,a.hB,?_⟩
  intro Q hQ hcard
  have hprime (l : ℕ) (hl : l ∈ a.Q) := (a.hF.2.1 l hl).1
  have hprime' : ∀ l ∈ Q, l.Prime := fun l hl => hprime _ (hQ hl)
  let L := ∏ l ∈ Q, l
  have hl : 0 < L := prod_pos fun l hl => (hprime' l hl).pos
  obtain ⟨e,he,hle,he'⟩ := smooth_exponent Q a.hY hprime'
    (fun l hl => a.hq l (hQ hl)) (fun l hl => a.hs l (hQ hl))
  have hlz : L < 2^a.z := lt_of_le_of_lt
    (Nat.le_of_dvd (prod_pos fun l hl => (hprime l hl).pos)
      (prod_dvd_prod_of_subset _ _ id hQ)) a.hz
  have hz : 0 < a.z := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at hlz
    omega
  have hc : 0 < a.c := lt_of_lt_of_le (by positivity) a.hc
  obtain ⟨hcap,hx,hv,hExp⟩ := scale_size a.hR
  let q : Scale := {
    X := 2^(2*a.R^2)
    L := L
    e := e
    z := a.z
    r := 2*((e*a.z)*a.c+a.u)
    b := 2*(4*a.R^2)
    t := 4*a.R^2
    c := a.c
    u := a.u
    v := (4*a.R^2)^2+1
    Lpos := hl
    epos := he
    rpos := by positivity
    tpos := by positivity
    expBound := he'
    logBound := hlz
    rows := le_rfl
    logSize := hv }
  have hD : L.divisors.card = 2^Q.card := smooth_divisors_card Q hprime'
  have hr : q.r * a.R^10 ≤ L.divisors.card := by
    rw [hD]
    refine le_trans ?_ (a.hcard.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    change 2 * (e*a.z*a.c+a.u)*a.R^10 ≤ _
    gcongr
  refine ⟨⟨q,L.divisors,4*a.R^2,1/(32*(G:ℝ)*a.R),rfl,hc,
    (fun d hd => (Nat.mem_divisors.mp hd).1),hcap,?_,hExp,?_,?_,?_,?_⟩⟩
  · exact hx.trans_le (Nat.le_mul_of_pos_left _ hc)
  · refine lt_of_le_of_lt ?_ a.hb
    exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlz.le) _)
  · change (∑ l ∈ (∏ l ∈ Q, l).primeFactors, 1 / ((l:ℝ)-1)) ≤ _
    rw [Nat.primeFactors_prod hprime']
    refine le_trans ?_ a.hsmall
    refine sum_le_sum_of_subset_of_nonneg hQ ?_
    intro l hl _
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (hprime l hl).one_lt.le))
  · have hlo := scale_loss a.hR hg a.hG a.hu
    refine (add_le_add_right hlo _).trans ?_
    exact le_of_eq (by ring)
  · exact scale_cost a.hR hg a.hG rfl a.hc hr (by rw [hD]; positivity)

theorem of_smooth_and_coefficients (h : CoefficientSupply) (hs : SmoothSupply) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  of_coefficients h (parameters_of_smooth hs)

end Mixed

/-! ## Sizes -/

namespace Mixed

open Finset

/-- Concrete dyadic parameters constructed from a set of auxiliary
primes with the three required bounds on factors, reciprocals and size. -/
theorem auxiliary_of_sizes (B G n y : ℕ) (Q : Finset ℕ)
    (hn : 10000 ≤ n) (hB : B ≤ n) (hG : G ≤ n)
    (hp : ∀ l ∈ Q, l.Prime ∧ B < l ∧ l ≤ n ^ 8)
    (hs : ∀ l ∈ Q, ∀ p ∈ (l - 1).primeFactors, p ≤ y)
    (hsmall : (∑ l ∈ Q, 1 / ((l : ℝ) - 1)) ≤ 1 / (16 * (G : ℝ)))
    (hcard : (n ^ 8) ^ y * 2 ^ (n ^ 7) ≤ 2 ^ (Q.card - 5)) :
    Nonempty (Auxiliary B G) := by
  let R := 2 ^ (4 * n ^ 2)
  have hn0 : 0 < n := by omega
  have hnr : n ≤ R := by
    refine Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) ?_)
    exact (Nat.le_self_pow two_ne_zero n).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hy : 2 ≤ n ^ 8 :=
    le_trans (by omega : 2 ≤ n) (Nat.le_self_pow (by decide) n)
  have hz : (∏ l ∈ Q, l) < 2 ^ (2 * (n ^ 8) ^ 2) :=
    size_product (by positivity : 0 < n ^ 8)
      (fun l h => ⟨(hp l h).1.pos, (hp l h).2.2⟩)
  obtain ⟨hlevel, hB', hb⟩ := size_exp hn hB hz
  have hf : Family B R Q :=
    ⟨hB.trans hnr, fun l h => ⟨(hp l h).1, (hp l h).2.1⟩, hlevel⟩
  have hu : R ^ 100 ≤ 2 ^ (400 * n ^ 2) := by
    unfold R
    rw [← pow_mul, show 4 * n ^ 2 * 100 = 400 * n ^ 2 by ring]
  exact ⟨⟨R, Q, n ^ 8, y, 2 * (n ^ 8) ^ 2, 2 ^ (10000 * n ^ 4), 400 * n ^ 2,
    (le_trans (by omega : 100 ≤ n) hnr), hG.trans hnr, hf, hB', hy,
    (fun l h => (hp l h).2.2), hs, hz, size_cutoff hn0, hu, hb, hsmall,
    (size_budget hn y).trans hcard⟩⟩

end Mixed

/-! ## NormOnto -/

/-! Norms on residue rings away from the discriminant. -/

namespace MixedNorm

open NumberField Module
open scoped TensorProduct

section BaseChange

variable {O : Type*} [CommRing O] (R : Type*) [CommRing R]

private theorem lmul_change (x : O) :
    Algebra.lmul R (R ⊗[ℤ] O) (1 ⊗ₜ[ℤ] x) = (Algebra.lmul ℤ O x).baseChange R := by
  ext a
  simp [Algebra.TensorProduct.tmul_mul_tmul]

variable [Free ℤ O] [Module.Finite ℤ O]

theorem norm_change (x : O) :
    Algebra.norm R ((1 : R) ⊗ₜ[ℤ] x) = (Algebra.norm ℤ x : R) := by
  rw [Algebra.norm_apply, lmul_change, LinearMap.det_baseChange, Algebra.norm_apply,
    algebraMap_int_eq]
  rfl

private theorem trace_change (x : O) :
    Algebra.trace R (R ⊗[ℤ] O) (1 ⊗ₜ[ℤ] x) = (Algebra.trace ℤ O x : R) := by
  rw [Algebra.trace_apply, lmul_change, LinearMap.trace_baseChange, Algebra.trace_apply,
    algebraMap_int_eq]
  rfl

private theorem discr_change {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ O) :
    Algebra.discr R (b.baseChange R) = (Algebra.discr ℤ b : R) := by
  rw [Algebra.discr_def, Algebra.discr_def, show ∀ z : ℤ, (z : R) = Int.castRingHom R z from fun _ => rfl, RingHom.map_det]
  congr 1
  ext i j
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Algebra.TensorProduct.tmul_mul_tmul, trace_change]

end BaseChange

section FiniteAlgebra

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private theorem reduced_of_discr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k A) (hd : Algebra.discr k b ≠ 0) : IsReduced A := by
  rw [Algebra.discr_def, Algebra.traceMatrix_of_basis,
    ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero] at hd
  constructor
  intro x hx
  apply hd.1 x
  intro y
  rw [Algebra.traceForm_apply]
  exact (Algebra.isNilpotent_trace_of_isNilpotent
    ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

private theorem norm_prod_one (k : Type*) [Field k] {L B : Type*} [Field L] [CommRing B]
    [Algebra k L] [Algebra k B] [FiniteDimensional k L] [FiniteDimensional k B] (x : L) :
    Algebra.norm k ((x, 1) : L × B) = Algebra.norm k x := by
  have h : Algebra.lmul k (L × B) (x, 1) =
      LinearMap.prodMap (Algebra.lmul k L x) (LinearMap.id : B →ₗ[k] B) := by
    apply LinearMap.ext
    intro y
    ext <;> simp
  rw [Algebra.norm_apply, h, LinearMap.det_prodMap, LinearMap.det_id, mul_one, Algebra.norm_apply]

private noncomputable def splitAlg (k : Type*) [Field k] {ι : Type*} [DecidableEq ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)] (i : ι) :
    (∀ j, B j) ≃ₐ[k] B i × (∀ j : {j // j ≠ i}, B j) where
  __ := Equiv.piSplitAt i B
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The norm of a nonzero finite reduced algebra over a finite field is onto. -/
theorem norm_onto_reduced (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Finite k] [Finite A] [Nontrivial A] [IsReduced A] :
    Function.Surjective (Algebra.norm k (S := A)) := by
  classical
  let i : MaximalSpectrum A := Classical.arbitrary _
  let B (j : MaximalSpectrum A) := A ⧸ j.asIdeal
  have hfin (j : MaximalSpectrum A) : Finite (B j) :=
    Finite.of_surjective (Ideal.Quotient.mk j.asIdeal) Ideal.Quotient.mk_surjective
  let : Field (B i) := Ideal.Quotient.field _
  let e := ((IsArtinianRing.equivPi A).restrictScalars k).trans (splitAlg k B i)
  intro a
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective k (B i) a
  refine ⟨e.symm (x, 1), ?_⟩
  rw [Algebra.norm_eq_of_algEquiv, norm_prod_one, hx]

end FiniteAlgebra

theorem norm_onto_prime (K : Type*) [Field K] [NumberField K] {q : ℕ}
    (hq : q.Prime) (hd : ¬ (q : ℤ) ∣ NumberField.discr K) :
    Function.Surjective (fun x : 𝓞 K => (Algebra.norm ℤ x : ZMod q)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let b := RingOfIntegers.basis K
  let A := ZMod q ⊗[ℤ] 𝓞 K
  have hdisc : Algebra.discr (ZMod q) (b.baseChange (ZMod q)) ≠ 0 := by
    rw [discr_change, NumberField.discr_eq_discr, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have : IsReduced A := reduced_of_discr _ hdisc
  have : Nontrivial A := by
    have h := (b.baseChange (ZMod q)).ne_zero (Classical.arbitrary _)
    exact ⟨⟨_, _, h⟩⟩
  have : Finite A := Module.finite_of_finite (ZMod q)
  intro a
  obtain ⟨y, hy⟩ := norm_onto_reduced (ZMod q) A a
  obtain ⟨x, rfl⟩ := Algebra.TensorProduct.includeRight_surjective
    (R := ℤ) (S := ZMod q) (T := 𝓞 K) (by
      intro v
      exact ⟨v.val, by simp⟩) y
  exact ⟨x, (norm_change (ZMod q) x).symm.trans hy⟩

private theorem pow_one_add_of_sq_zero {R : Type*} [CommRing R] (n : ℕ) {x : R}
    (hx : x ^ 2 = 0) : (1 + x) ^ n = 1 + (n : R) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : R) * hx

/-- A scalar correction lifts an approximate norm through a square-zero ideal. -/
private theorem correct_norm {R : Type*} [CommRing R] {n : ℕ} {a b : R}
    (ha : IsUnit a) (hn : IsUnit (n : R)) (hab : (a - b) ^ 2 = 0) :
    ∃ t : R, b * t ^ n = a := by
  obtain ⟨ia, hia⟩ := isUnit_iff_exists_inv.mp ha
  obtain ⟨iv, hiv⟩ := isUnit_iff_exists_inv.mp hn
  have he : b * (a - b) = a * (a - b) := by linear_combination -hab
  refine ⟨1 + (a - b) * (ia * iv), ?_⟩
  rw [pow_one_add_of_sq_zero _ (by rw [mul_pow, hab, zero_mul])]
  calc
    _ = b + (b * (a - b)) * ia * ((n : R) * iv) := by ring
    _ = a := by rw [he, hiv, mul_one, mul_right_comm a, hia, one_mul]; ring

theorem norm_onto_square (K : Type*) [Field K] [NumberField K] {q a : ℕ}
    (hq : q.Prime) (hd : ¬ (q : ℤ) ∣ NumberField.discr K) (hn : finrank ℚ K < q)
    (ha : a.Coprime (q ^ 2)) :
    ∃ x : 𝓞 K, (Algebra.norm ℤ x : ZMod (q ^ 2)) = a := by
  obtain ⟨x, hx⟩ := norm_onto_prime K hq hd (a : ZMod q)
  have hdvd : (q : ℤ) ∣ (a : ℤ) - Algebra.norm ℤ x :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa using hx)
  have hsq : ((a : ZMod (q ^ 2)) - (Algebra.norm ℤ x : ZMod (q ^ 2))) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mpr
      (show ((q ^ 2 : ℕ) : ℤ) ∣ ((a : ℤ) - Algebra.norm ℤ x) ^ 2 by
        rw [Nat.cast_pow]
        exact pow_dvd_pow_of_dvd hdvd 2)
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_natCast] using h
  have hu : IsUnit ((finrank ℚ K : ℕ) : ZMod (q ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (Module.finrank_pos) hn)
  obtain ⟨t, ht⟩ := correct_norm ((ZMod.isUnit_iff_coprime _ _).mpr ha) hu hsq
  obtain ⟨s, rfl⟩ := ZMod.intCast_surjective t
  refine ⟨x * algebraMap ℤ (𝓞 K) s, ?_⟩
  rw [map_mul, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.cast_mul, Int.cast_pow]
  exact ht

private theorem norm_combo {O : Type*} [CommRing O] [Free ℤ O] [Module.Finite ℤ O]
    (m : ℕ) (x y : O) (a b : ℤ) (ha : (a : ZMod m) = 1) (hb : (b : ZMod m) = 0) :
    (Algebra.norm ℤ ((a : O) * x + (b : O) * y) : ZMod m) = (Algebra.norm ℤ x : ZMod m) := by
  rw [← norm_change, ← norm_change]
  congr 1
  let f : O →ₐ[ℤ] ZMod m ⊗[ℤ] O := Algebra.TensorProduct.includeRight
  change f ((a : O) * x + (b : O) * y) = f x
  have ha' : (a : ZMod m ⊗[ℤ] O) = 1 := by
    simpa only [map_intCast, map_one] using congrArg (algebraMap (ZMod m) (ZMod m ⊗[ℤ] O)) ha
  have hb' : (b : ZMod m ⊗[ℤ] O) = 0 := by
    simpa only [map_intCast, map_zero] using congrArg (algebraMap (ZMod m) (ZMod m ⊗[ℤ] O)) hb
  simp [ha', hb']

/-- Glue two integral norm targets using ordinary integer Bézout coefficients. -/
theorem norm_crt {O : Type*} [CommRing O] [Free ℤ O] [Module.Finite ℤ O]
    {m n a : ℕ} (hmn : m.Coprime n) {x y : O}
    (hx : (Algebra.norm ℤ x : ZMod m) = a) (hy : (Algebra.norm ℤ y : ZMod n) = a) :
    ∃ z : O, (Algebra.norm ℤ z : ZMod (m * n)) = a := by
  obtain ⟨u, v, huv⟩ := hmn.isCoprime
  have hu : ((u * m : ℤ) : ZMod m) = 0 := by simp
  have hv : ((v * n : ℤ) : ZMod n) = 0 := by simp
  have hu' : ((u * m : ℤ) : ZMod n) = 1 := by
    simpa only [Int.cast_add, hv, add_zero, Int.cast_one] using congrArg (Int.cast (R := ZMod n)) huv
  have hv' : ((v * n : ℤ) : ZMod m) = 1 := by
    simpa only [Int.cast_add, hu, zero_add, Int.cast_one] using congrArg (Int.cast (R := ZMod m)) huv
  let z := ((v * n : ℤ) : O) * x + ((u * m : ℤ) : O) * y
  have hz : (Algebra.norm ℤ z : ZMod m) = ((a : ℤ) : ZMod m) := by
    rw [Int.cast_natCast, ← hx]
    exact norm_combo m x y _ _ hv' hu
  have hz' : (Algebra.norm ℤ z : ZMod n) = ((a : ℤ) : ZMod n) := by
    dsimp [z]
    rw [Int.cast_natCast, ← hy, add_comm]
    exact norm_combo n y x _ _ hu' hv
  refine ⟨z, ?_⟩
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul]
  exact hmn.isCoprime.mul_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz)
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz')

variable (K : Type*) [Field K] [NumberField K]

/-- Products of prime squares where the correction scalar is invertible and
the residue algebra has no nonzero nilpotents. -/
def Good (s : Finset ℕ) : Prop :=
  ∀ q ∈ s, q.Prime ∧ ¬ (q : ℤ) ∣ NumberField.discr K ∧ finrank ℚ K < q

theorem norm_onto_prod (s : Finset ℕ) (hs : Good K s) {a : ℕ}
    (ha : a.Coprime (∏ q ∈ s, q ^ 2)) :
    ∃ x : 𝓞 K, (Algebra.norm ℤ x : ZMod (∏ q ∈ s, q ^ 2)) = a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨1, Subsingleton.elim _ _⟩
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq] at ha ⊢
    obtain ⟨hp, hd, hdeg⟩ := hs q (Finset.mem_insert_self _ _)
    have hs' : Good K s := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    obtain ⟨ha₁, ha₂⟩ := Nat.coprime_mul_iff_right.mp ha
    obtain ⟨x, hx⟩ := norm_onto_square K hp hd hdeg ha₁
    obtain ⟨y, hy⟩ := ih hs' ha₂
    refine norm_crt ?_ hx hy
    refine Nat.Coprime.prod_right fun r hr => ?_
    exact ((Nat.coprime_primes hp (hs' r hr).1).mpr (ne_of_mem_of_not_mem hr hq).symm).pow _ _

section Residue

variable (O : Type*) [CommRing O] (m : ℕ)

/-- The residue ring in the form used for the norm. -/
abbrev Residue := O ⧸ Ideal.span {(m : O)}

private theorem ideal_eq :
    Ideal.span {(m : O)} = (Ideal.span {(m : ℤ)}).map (algebraMap ℤ O) := by
  simp [Ideal.map_span]

noncomputable def residueEquiv : Residue O m ≃+* (ZMod m ⊗[ℤ] O) :=
  (Ideal.quotientEquivAlgOfEq ℤ (ideal_eq O m)).toRingEquiv.trans <|
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor O (Ideal.span {(m : ℤ)})).toRingEquiv.trans <|
    (Algebra.TensorProduct.congr (Int.quotientSpanNatEquivZMod m).toIntAlgEquiv
      (AlgEquiv.refl : O ≃ₐ[ℤ] O)).toRingEquiv

@[simp] theorem residueEquiv_mk (x : O) :
    residueEquiv O m (Ideal.Quotient.mk _ x) = (1 : ZMod m) ⊗ₜ[ℤ] x := by
  simp [residueEquiv, -algebraMap_int_eq]

noncomputable def residueNorm : Residue O m →* ZMod m :=
  (Algebra.norm (ZMod m)).comp (residueEquiv O m).toMonoidHom

variable [Free ℤ O] [Module.Finite ℤ O]

@[simp] theorem residueNorm_mk (x : O) :
    residueNorm O m (Ideal.Quotient.mk _ x) = (Algebra.norm ℤ x : ZMod m) := by
  change Algebra.norm (ZMod m) (residueEquiv O m _) = _
  rw [residueEquiv_mk, norm_change]

omit [Free ℤ O] in
theorem residue_finite [NeZero m] : Finite (Residue O m) := by
  have : Finite (ZMod m ⊗[ℤ] O) := Module.finite_of_finite (ZMod m)
  exact Finite.of_injective _ (residueEquiv O m).injective

theorem isUnit_norm_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Free R S] [Module.Finite R S] (x : S) :
    IsUnit (Algebra.norm R x) ↔ IsUnit x := by
  refine ⟨fun h => ?_, fun h => h.map (Algebra.norm R)⟩
  rw [Algebra.norm_apply] at h
  obtain ⟨y, hy⟩ := (LinearMap.equivOfIsUnitDet h).surjective 1
  rw [LinearMap.equivOfIsUnitDet_apply] at hy
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem isUnit_residueNorm_iff (x : Residue O m) :
    IsUnit (residueNorm O m x) ↔ IsUnit x := by
  change IsUnit (Algebra.norm (ZMod m) (residueEquiv O m x)) ↔ _
  rw [isUnit_norm_iff]
  simp only [MulEquiv.isUnit_map]

end Residue

/-- Surjectivity of the norm on the finite residue unit groups. -/
theorem units_norm_surjective (s : Finset ℕ) (hs : Good K s) :
    Function.Surjective (Units.map (residueNorm (𝓞 K) (∏ q ∈ s, q ^ 2))) := by
  let m := ∏ q ∈ s, q ^ 2
  have hm : NeZero m := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero⟩
  intro a
  obtain ⟨x, hx⟩ := norm_onto_prod K s hs (ZMod.val_coe_unit_coprime a)
  let y : Residue (𝓞 K) m := Ideal.Quotient.mk _ x
  have hy : residueNorm (𝓞 K) m y = (a : ZMod m) := by
    rw [residueNorm_mk, hx, ZMod.natCast_zmod_val]
  have hunit := (isUnit_residueNorm_iff (𝓞 K) m y).mp (hy.symm ▸ a.isUnit)
  exact ⟨hunit.unit, Units.ext hy⟩

/-- The volume contributions of all residue classes cancel for each nontrivial
Dirichlet character composed with the norm. -/
theorem sum_char_norm (s : Finset ℕ) (hs : Good K s)
    [Fintype (Residue (𝓞 K) (∏ q ∈ s, q ^ 2))]
    {χ : DirichletCharacter ℂ (∏ q ∈ s, q ^ 2)} (hχ : χ ≠ 1) :
    ∑ x : Residue (𝓞 K) (∏ q ∈ s, q ^ 2),
      χ (residueNorm (𝓞 K) (∏ q ∈ s, q ^ 2) x) = 0 := by
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
  obtain ⟨b, rfl⟩ := units_norm_surjective K s hs a
  let N := residueNorm (𝓞 K) (∏ q ∈ s, q ^ 2)
  change χ (N b) ≠ 1 at ha
  refine eq_zero_of_mul_eq_self_left ha ?_
  simpa only [Finset.mul_sum, map_mul, N] using
    b.mulLeft_bijective.sum_comp (fun x => χ (N x))

end MixedNorm

/-! ## Sieve -/

/-! A finite upper bound sieve with a factorial remainder. -/

namespace MixedSieve

open Finset

noncomputable section

variable {ι α : Type*}

/-- The subsets indexing a truncation of inclusion-exclusion at level h. -/
def terms (s : Finset ι) (h : ℕ) : Finset (Finset ι) :=
  s.powerset.filter fun t => t.card ≤ h

/-- The truncated expansion of the product of the complements. -/
def trunc (s : Finset ι) (w : ι → ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ terms s h, (-1 : ℝ) ^ t.card * ∏ i ∈ t, w i

private theorem trunc_zero (s : Finset ι) (w : ι → ℝ) : trunc s w 0 = 1 := by
  classical
  have ht : terms s 0 = {∅} := by ext; simp [terms]; grind
  simp [trunc, ht]

private theorem trunc_insert [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (w : ι → ℝ) (h : ℕ) :
    trunc (insert a s) w (h + 1) = trunc s w (h + 1) - w a * trunc s w h := by
  unfold trunc terms
  simp only [sum_filter]
  rw [sum_powerset_insert ha, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have hta : a ∉ t := fun h => ha (mem_powerset.mp ht h)
  simp only [card_insert_of_notMem hta, prod_insert hta, Nat.add_le_add_iff_right]
  split <;> ring

private theorem factorial_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x ^ (n + 1) / (n + 1).factorial + y * (x ^ n / n.factorial) ≤
      (y + x) ^ (n + 1) / (n + 1).factorial := by
  have hh := pow_add_mul_le_add_pow hx (b := y) (by positivity) (n + 1)
  rw [Nat.add_sub_cancel, add_comm x y] at hh
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  field_simp
  linarith

/-- Signed Bonferroni remainder. The proof adjoins one index at a time.
The error at level h+1 increases by the new weight times the old error at level h. -/
theorem truncation (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1)
    (h : ℕ) :
    (-1 : ℝ) ^ h * (trunc s w h - ∏ i ∈ s, (1 - w i)) ∈
      Set.Icc 0 ((∑ i ∈ s, w i) ^ (h + 1) / (h + 1).factorial) := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty => simp [trunc, terms, sum_filter]
  | @insert a s ha ih =>
    have hw' : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hw i (mem_insert_of_mem hi)
    have ha0 := (hw a (mem_insert_self ..)).1
    have hp : (∏ i ∈ s, (1 - w i)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨prod_nonneg fun i hi => sub_nonneg.mpr (hw' i hi).2,
       prod_le_one (fun i hi => sub_nonneg.mpr (hw' i hi).2)
         (fun i hi => sub_le_self _ (hw' i hi).1)⟩
    rw [prod_insert ha, sum_insert ha]
    cases h with
    | zero =>
      have ht := ih hw' 0
      simp only [trunc_zero, pow_zero, one_mul, zero_add, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one, Set.mem_Icc] at ht ⊢
      constructor
      · linarith [mul_nonneg ha0 hp.1]
      · linarith [mul_le_of_le_one_right ha0 hp.2]
    | succ h =>
      rw [trunc_insert ha]
      have hx : 0 ≤ ∑ i ∈ s, w i := sum_nonneg (fun i hi => (hw' i hi).1)
      have h1 := ih hw' (h + 1)
      have h0 := ih hw' h
      have he := add_le_add h1.2 (mul_le_mul_of_nonneg_left h0.2 ha0)
      have hl := add_nonneg h1.1 (mul_nonneg ha0 h0.1)
      have hu := he.trans (factorial_step hx ha0 (h + 1))
      rw [pow_succ (-1 : ℝ) h] at hl hu ⊢
      constructor
      · linarith only [hl]
      · linarith only [hu]

/-- Finite upper bound sieve for approximate intersection counts. -/
theorem upper_bound (s : Finset ι) (A : Finset α) {h : ℕ} (he : Even h)
    (w : ι → ℝ) (hw : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1)
    (x : α → ι → ℝ) (hx : ∀ a ∈ A, ∀ i ∈ s, x a i ∈ Set.Icc (0 : ℝ) 1)
    {X : ℝ} (hX : 0 ≤ X) (e : Finset ι → ℝ)
    (heq : ∀ t ∈ terms s h, |(∑ a ∈ A, ∏ i ∈ t, x a i) - X * ∏ i ∈ t, w i| ≤ e t) :
    (∑ a ∈ A, ∏ i ∈ s, (1 - x a i)) ≤
      X * ((∏ i ∈ s, (1 - w i)) + (∑ i ∈ s, w i) ^ (h + 1) / (h + 1).factorial) +
        ∑ t ∈ terms s h, e t := by
  have ht := (truncation s w hw h).2
  rw [he.neg_one_pow, one_mul] at ht
  calc
    _ ≤ ∑ a ∈ A, trunc s (x a) h := by
      refine sum_le_sum fun a ha => ?_
      have hh := (truncation s (x a) (hx a ha) h).1
      rwa [he.neg_one_pow, one_mul, sub_nonneg] at hh
    _ ≤ X * trunc s w h + ∑ t ∈ terms s h, e t := by
      unfold trunc
      rw [sum_comm, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun t ht' => ?_
      rw [← mul_sum]
      have hh : (-1 : ℝ) ^ t.card *
          ((∑ a ∈ A, ∏ i ∈ t, x a i) - X * ∏ i ∈ t, w i) ≤ e t := by
        apply le_trans (le_abs_self _)
        simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using heq t ht'
      linarith only [hh]
    _ ≤ _ := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hX
      linarith only [ht]

/-- The incomplete period in a count with values in [0,1] costs at most d. -/
private theorem periodic_error {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ)
    (hf : ∀ r, f r ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ r, f (d + r) = f r)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ r ∈ range d, f r = d * m) (N : ℕ) :
    |(∑ r ∈ range N, f r) - N * m| ≤ d := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : d ≤ N
    · have hi := ih (N - d) (by omega)
      have hsum : (∑ r ∈ range N, f r) = d * m + ∑ r ∈ range (N - d), f r := by
        conv_lhs => rw [← Nat.add_sub_of_le hn, sum_range_add]
        simp only [hs, hp]
      rw [hsum]
      rw [Nat.cast_sub hn] at hi
      convert hi using 2
      ring
    · have hlo := sum_nonneg (s := range N) (fun r _ => (hf r).1)
      have hup : (∑ r ∈ range N, f r) ≤ N := by
        simpa using sum_le_sum (s := range N) fun r _ => (hf r).2
      have hnd : (N : ℝ) ≤ d := by exact_mod_cast (le_of_not_ge hn)
      rw [abs_le]
      constructor
      · linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) N) hm.2]
      · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hm.1]

/-- Number of residue classes excluded at p by the pair r, ar+1. -/
def nu (a p : ℕ) : ℝ := if p ∣ a then 1 else 2

private def hit (a p : ℕ) (x : ZMod p) : ℝ :=
  if x * ((a : ZMod p) * x + 1) = 0 then 1 else 0

private theorem hit_sum (a p : ℕ) (hp : p.Prime) [NeZero p] :
    ∑ x : ZMod p, hit a p x = nu a p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : p ∣ a
  · have ha0 := (ZMod.natCast_eq_zero_iff a p).mpr ha
    simp [hit, ha0, nu, ha]
  · have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp ha
    have hset : univ.filter (fun x : ZMod p => x * ((a : ZMod p) * x + 1) = 0) =
        {0, -(a : ZMod p)⁻¹} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mul_eq_zero, add_eq_zero_iff_eq_neg,
        ← eq_inv_mul_iff_mul_eq₀ ha0, mul_neg, mul_one, mem_insert, mem_singleton]
    unfold hit
    rw [← sum_filter, hset, sum_pair (by simp [ha0])]
    norm_num [nu, ha]

private theorem complete {d : ℕ} [NeZero d] (f : ZMod d → ℝ) :
    (∑ r ∈ range d, f r) = ∑ x : ZMod d, f x := by
  refine sum_bij (fun r _ => (r : ZMod d)) (by simp) ?_ ?_ (by simp)
  · intro x hx y hy h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hx),
      ZMod.val_natCast_of_lt (mem_range.mp hy)] using congrArg ZMod.val h
  · exact fun x _ => ⟨x.val, mem_range.mpr x.val_lt, x.natCast_zmod_val⟩

/-- Factor the simultaneous exclusion count over a full period by CRT. -/
private theorem count_period (a : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (∑ r ∈ range (∏ p ∈ t, p), ∏ p ∈ t, hit a p r) = ∏ p ∈ t, nu a p := by
  have hne : ∀ p : t, NeZero p.val := fun p => ⟨(ht p p.property).ne_zero⟩
  have hd : NeZero (∏ p : t, p.val) := ⟨prod_ne_zero_iff.mpr fun p _ => (ht p p.property).ne_zero⟩
  have hc : Pairwise fun p q : t => p.val.Coprime q.val :=
    fun p q hpq => (Nat.coprime_primes (ht p p.property) (ht q q.property)).mpr
      (Subtype.coe_ne_coe.mpr hpq)
  let e := ZMod.prodEquivPi (fun p : t => p.val) hc
  let F : (∀ p : t, ZMod p.val) → ℝ := fun x => ∏ p : t, hit a p (x p)
  calc
    _ = ∑ r ∈ range (∏ p : t, p.val), F (e r) := by
      have h : (∏ p : t, p.val) = ∏ p ∈ t, p := prod_attach t id
      refine sum_congr (congrArg range h.symm) fun r _ => ?_
      simp only [F, e, map_natCast]
      exact (prod_attach t fun p => hit a p r).symm
    _ = ∑ x : ZMod (∏ p : t, p.val), F (e x) := complete (fun x => F (e x))
    _ = ∑ y, F y := e.toEquiv.sum_comp F
    _ = ∏ p : t, ∑ x : ZMod p.val, hit a p x := (Fintype.prod_sum (fun p : t => hit a p)).symm
    _ = ∏ p ∈ t, nu a p := by
      rw [← prod_attach t (nu a)]
      exact prod_congr rfl fun p _ => hit_sum a p (ht p p.property)

private theorem hit_unit (a p r : ℕ) : hit a p r ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit
  split <;> simp

private theorem ratio_unit (a p : ℕ) (hp : p.Prime) : nu a p / p ∈ Set.Icc (0 : ℝ) 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0 : ℝ) < p := by linarith
  unfold nu
  split <;> rw [Set.mem_Icc, div_le_iff₀ h0] <;> constructor <;> first | positivity | linarith

private theorem terms_bound {z : ℕ} (hz : 0 < z) (h : ℕ) :
    (∑ t ∈ terms (Nat.primesLE z) h, ((∏ p ∈ t, p : ℕ) : ℝ)) ≤
      ∑ d ∈ Icc 1 (z ^ h), (d : ℝ) := by
  let S := terms (Nat.primesLE z) h
  let d := fun t : Finset ℕ => ∏ p ∈ t, p
  have ht : ∀ t ∈ S, ∀ p ∈ t, p ≤ z ∧ p.Prime :=
    fun t ht p hp => Nat.mem_primesLE.mp (mem_powerset.mp (mem_filter.mp ht).1 hp)
  have hi : Set.InjOn d ↑S := by
    intro t ht' u hu htu
    have h1 : (d t).primeFactors = t := Nat.primeFactors_prod fun p hp => (ht t ht' p hp).2
    have h2 : (d u).primeFactors = u := Nat.primeFactors_prod fun p hp => (ht u hu p hp).2
    rw [← h1, ← h2, htu]
  have hs : S.image d ⊆ Icc 1 (z ^ h) := by
    intro n hn
    obtain ⟨t, ht', rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨prod_pos (fun p hp => (ht t ht' p hp).2.pos), ?_⟩
    calc
      _ ≤ ∏ _ ∈ t, z := prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (ht t ht' p hp).1
      _ = z ^ t.card := prod_const z
      _ ≤ _ := Nat.pow_le_pow_right hz (mem_filter.mp ht').2
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)) hs
    (fun _ _ _ => by positivity)
  rw [sum_image hi] at hh
  exact hh

private theorem intersection_Icc (a N : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    |(∑ r ∈ Icc 1 N, ∏ p ∈ t, hit a p r) - N * ∏ p ∈ t, (nu a p / p)| ≤
      ((∏ p ∈ t, p : ℕ) : ℝ) := by
  let f := fun r : ℕ => ∏ p ∈ t, hit a p r
  let d := ∏ p ∈ t, p
  have hd : 0 < d := prod_pos fun p hp => (ht p hp).pos
  have hp : ∀ r, f (d + r) = f r := by
    intro r
    refine prod_congr rfl fun p hm => ?_
    have hz : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem id hm)
    rw [Nat.cast_add, hz, zero_add]
  have eq : (∑ r ∈ Icc 1 N, f r) = ∑ r ∈ range N, f (r + 1) := by
    symm
    refine sum_bij (fun r _ => r + 1) ?_ (by intros; omega) ?_ (by simp)
    · intro r hr
      rw [mem_range] at hr
      rw [mem_Icc]
      omega
    · intro r hr
      rw [mem_Icc] at hr
      exact ⟨r - 1, mem_range.mpr (by omega), by omega⟩
  rw [eq]
  refine periodic_error hd (fun r => f (r + 1)) ?_ ?_ ?_ ?_ N
  · exact fun r => ⟨prod_nonneg (fun p _ => (hit_unit a p (r + 1)).1),
      prod_le_one (fun p _ => (hit_unit a p (r + 1)).1) (fun p _ => (hit_unit a p (r + 1)).2)⟩
  · intro r
    rw [add_assoc, hp]
  · exact ⟨prod_nonneg (fun p hp => (ratio_unit a p (ht p hp)).1),
      prod_le_one (fun p hp => (ratio_unit a p (ht p hp)).1)
        (fun p hp => (ratio_unit a p (ht p hp)).2)⟩
  · have hh : (∑ r ∈ range d, f (r + 1)) = ∑ r ∈ range d, f r := by
      have hh := (sum_range_succ' f d).symm.trans (sum_range_succ f d)
      have hh' : f d = f 0 := by simpa using hp 0
      rwa [hh', add_left_inj] at hh
    rw [hh]
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [count_period a t ht, prod_div_distrib, ← Nat.cast_prod, mul_div_cancel₀ _ hd0]

/-- Both elements of the linear prime pair exceed the sieving threshold. -/
def pairs (a N z : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun r => r.Prime ∧ z < r ∧ (a * r + 1).Prime ∧ z < a * r + 1

/-- The finite estimate (6.2), with error constant one. -/
theorem pair_count (a N : ℕ) {z h : ℕ} (hz : 0 < z) (he : Even h) :
    ((pairs a N z).card : ℝ) ≤
      N * ((∏ p ∈ Nat.primesLE z, (1 - nu a p / p)) +
        (∑ p ∈ Nat.primesLE z, nu a p / p) ^ (h + 1) / (h + 1).factorial) +
      ∑ d ∈ Icc 1 (z ^ h), (d : ℝ) := by
  let S := Nat.primesLE z
  let x := fun r p : ℕ => hit a p r
  have hone : ∀ r ∈ pairs a N z, (∏ p ∈ S, (1 - x r p)) = 1 := by
    intro r hr
    obtain ⟨_, hr, hl, hq, hl'⟩ := mem_filter.mp hr
    refine prod_eq_one fun p hp => ?_
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    have hn : ¬ p ∣ r * (a * r + 1) := by
      rw [hpr.dvd_mul, hr.dvd_iff_eq hpr.ne_one, hq.dvd_iff_eq hpr.ne_one]
      omega
    have hm : (r : ZMod p) * ((a : ZMod p) * r + 1) ≠ 0 := by
      simpa using mt (ZMod.natCast_eq_zero_iff (r * (a * r + 1)) p).mp hn
    simp [x, hit, hm]
  have hu := upper_bound S (Icc 1 N) he (fun p => nu a p / p)
    (fun p hp => ratio_unit a p (Nat.mem_primesLE.mp hp).2) x
    (fun r _ p _ => hit_unit a p r) (Nat.cast_nonneg (α := ℝ) N)
    (fun t => ((∏ p ∈ t, p : ℕ) : ℝ))
    (fun t ht => intersection_Icc a N t
      (fun p hp => (Nat.mem_primesLE.mp (mem_powerset.mp (mem_filter.mp ht).1 hp)).2))
  calc
    _ = ∑ r ∈ pairs a N z, ∏ p ∈ S, (1 - x r p) := by
      rw [sum_congr rfl hone]
      simp
    _ ≤ ∑ r ∈ Icc 1 N, ∏ p ∈ S, (1 - x r p) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ =>
        prod_nonneg fun p _ => sub_nonneg.mpr (hit_unit a p r).2
    _ ≤ _ := hu.trans (add_le_add le_rfl (terms_bound hz h))

end

end MixedSieve

/-! ## PartialSummation -/

/-!
# Partial summation for twisted logarithmic moments
We work in the variable t = log u, so the counting functions are evaluated
on the open range log(NI) < t. The use of open endpoints gives the same
integrals as the closed convention.
-/

namespace MixedPartial
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kernel (s : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  t ^ j * Real.exp (-(s * t)) / (j.factorial : ℝ)

def diff (s : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  s * kernel s j t - (if j = 0 then 0 else kernel s (j-1) t)

private lemma kernel_int {s : ℝ} (hs : 0 < s) (j : ℕ) :
    IntegrableOn (kernel s j) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < (j : ℝ)) zero_lt_one hs
  simpa only [kernel, Real.rpow_one, Real.rpow_natCast, neg_mul]
    using! h.div_const (j.factorial : ℝ)

theorem kernel_integral {s : ℝ} (hs : 0 < s) (j : ℕ) :
    ∫ t in Ioi (0:ℝ), kernel s j t = s⁻¹ ^ (j + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (j : ℝ) + 1) hs
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, one_div,
      ← Nat.cast_succ, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast] at h
  unfold kernel
  rw [integral_div, h, mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero j)]

private lemma diff_int {s : ℝ} (hs : 0 < s) (j : ℕ) :
    IntegrableOn (diff s j) (Ioi 0) := by
  unfold diff
  apply ((kernel_int hs j).const_mul s).sub
  split
  · exact integrable_zero _ _ _
  · exact kernel_int hs _

private lemma kernel_zero {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Tendsto (kernel s j) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j s hs
  simpa only [kernel, Real.rpow_natCast, neg_mul, zero_div] using! h.div_const (j.factorial : ℝ)

private lemma derivative (s : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (kernel s j) (- diff s j t) t := by
  have h := (((hasDerivAt_id' t).pow j).mul
    ((hasDerivAt_id' t).const_mul s).neg.exp).div_const (j.factorial : ℝ)
  convert! h using 1
  unfold diff kernel
  cases j with
  | zero => simp [mul_comm]
  | succ j =>
    simp only [Pi.pow_apply, Pi.neg_apply, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
    ring

theorem diff_integral {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (j : ℕ) :
    ∫ t in Ioi x, diff s j t = kernel s j x := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
    (fun t _ => derivative s j t) ((diff_int hs j).neg.mono_set (Ioi_subset_Ioi hx))
    (kernel_zero hs j)
  rwa [integral_neg, zero_sub, neg_inj] at h

private def major (C s b : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  C * (s * kernel b j t + kernel b (j-1) t)

private lemma major_int (C s : ℝ) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    IntegrableOn (major C s b j) (Ioi 0) :=
  (((kernel_int hb j).const_mul s).add (kernel_int hb (j-1))).const_mul C

private lemma kernel_mul (s b t : ℝ) (j : ℕ) :
    Real.exp ((s-b)*t) * kernel s j t = kernel b j t := by
  unfold kernel
  rw [← mul_div_assoc, mul_left_comm, ← Real.exp_add]
  ring_nf

private lemma major_bound {C b t s : ℝ} {a : ℂ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ha : ‖a‖ ≤ C * Real.exp ((s-b)*t)) (j : ℕ) :
    ‖a * (diff s j t : ℂ)‖ ≤ major C s b j t := by
  have hk (n : ℕ) : 0 ≤ kernel s n t := by unfold kernel; positivity
  have hd : |diff s j t| ≤ s * kernel s j t + kernel s (j-1) t := by
    unfold diff
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_of_nonneg (mul_nonneg hs (hk j))).le
    · split
      · rw [abs_zero]
        exact hk _
      · exact (abs_of_nonneg (hk _)).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul ha hd (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc, mul_add, mul_left_comm (Real.exp _), kernel_mul, kernel_mul]
  exact le_rfl

/-- A saving of b in the logarithmic count yields a bound uniform in the
moment j.  No bound on an absolute sum of the twisted weights is needed. -/
theorem regular_bound {C b s : ℝ} (hC : 1 ≤ C) (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hb : 0 < b) (hb' : b ≤ 1) {A : ℝ → ℂ}
    (hA : ∀ t : ℝ, 0 < t → ‖A t‖ ≤ C * Real.exp ((1-b)*t)) (j : ℕ) :
    ‖∫ t in Ioi (0:ℝ), A t * (diff s j t : ℂ)‖ ≤ (3*C*b⁻¹) ^ (j+1) := by
  have hC₀ : 0 ≤ C := by linarith
  refine (norm_integral_le_of_norm_le (major_int C s hb j) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact major_bound hC₀ (by linarith) (le_of_lt ht)
      ((hA t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht))) hC₀)) j
  unfold major
  rw [integral_const_mul, integral_add ((kernel_int hb j).const_mul s) (kernel_int hb _),
      integral_const_mul, kernel_integral hb, kernel_integral hb, mul_pow (3*C)]
  have h1 : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr hb'
  have h2 : b⁻¹ ^ (j-1+1) ≤ b⁻¹ ^ (j+1) := pow_le_pow_right₀ h1 (by omega)
  have h3 : 3*C ≤ (3*C)^(j+1) := le_self_pow₀ (by linarith) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (by positivity))
  rw [mul_assoc, mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hC₀
  nlinarith [show 0 ≤ b⁻¹ ^ (j+1) by positivity]


section Counting

variable {ι : Type*} [Countable ι] {l : ι → ℝ} {w : ι → ℂ} {A : ℝ → ℂ}

/-- Partial summation with a uniform bound for finite subsums. On ideal
indices, l is the logarithm of the norm, and the finite bound follows
from an O(u) upper bound for the ordinary ideal counting function. -/
theorem partial_summation {s D : ℝ} (hs : 1 < s) (hD : 0 ≤ D)
    (hl : ∀ i, 0 ≤ l i)
    (hcount : ∀ t : ℝ, 0 < t → HasSum (fun i => if l i < t then w i else 0) (A t))
    (hsub : ∀ U : Finset ι, ∀ t : ℝ, 0 < t →
      ‖∑ i ∈ U, (if l i < t then w i else 0)‖ ≤ D * Real.exp t)
    (j : ℕ) :
    HasSum (fun i => w i * (kernel s j (l i) : ℂ))
      (∫ t in Ioi (0:ℝ), A t * (diff s j t : ℂ)) ∧
    IntegrableOn (fun t => A t * (diff s j t : ℂ)) (Ioi 0) := by
  have hs' : 0 < s := by linarith
  let f (i : ι) (t : ℝ) : ℂ :=
    (Ioi (l i)).indicator (fun u => w i * (diff s j u : ℂ)) t
  have hf (i : ι) : IntegrableOn (f i) (Ioi 0) :=
    ((diff_int hs' j).ofReal.const_mul (w i)).indicator measurableSet_Ioi
  have he (i : ι) : ∫ t in Ioi (0:ℝ), f i t = w i * (kernel s j (l i) : ℂ) := by
    unfold f
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
      (Ioi_subset_Ioi (hl i)), integral_const_mul, integral_complex_ofReal, diff_integral hs' (hl i)]
  have he' (U : Finset ι) (t : ℝ) : ∑ i ∈ U, f i t =
      (∑ i ∈ U, (if l i < t then w i else 0)) * (diff s j t : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, Set.indicator, ite_mul]
  have hc (U : Finset ι) : ∑ i ∈ U, (w i * (kernel s j (l i) : ℂ)) =
      ∫ t in Ioi (0:ℝ), ∑ i ∈ U, f i t := by
    rw [integral_finsetSum U (fun i _ => hf i)]
    exact Finset.sum_congr rfl fun i _ => (he i).symm
  have hm := fun U : Finset ι =>
    (integrable_finsetSum U (fun i _ => hf i)).aestronglyMeasurable
  have hmaj (U : Finset ι) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖∑ i ∈ U, f i t‖ ≤ major D s (s-1) j t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [he']
    refine major_bound hD hs'.le (le_of_lt ht) ?_ _
    simpa using hsub U t ht
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun U : Finset ι => ∑ i ∈ U, f i t) atTop
        (𝓝 (A t * (diff s j t : ℂ))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simp_rw [he']
    exact (hcount t ht).mul_const _
  constructor
  · change Tendsto (fun U : Finset ι => ∑ i ∈ U, (w i * (kernel s j (l i) : ℂ)))
      atTop (𝓝 _)
    simp_rw [hc]
    exact tendsto_integral_filter_of_dominated_convergence (major D s (s-1) j)
      (.of_forall hm) (.of_forall hmaj) (major_int D s (sub_pos.mpr hs) j) hlim
  · refine (major_int D s (sub_pos.mpr hs) j).mono'
      (aestronglyMeasurable_of_tendsto_ae _ hm hlim) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hb := le_of_tendsto_of_tendsto' (hcount t ht).norm
      (tendsto_const_nhds (x := D * Real.exp t)) (fun U => hsub U t ht)
    refine major_bound hD hs'.le (le_of_lt ht) ?_ _
    simpa using hb

/-- The twisted estimate (3.2), directly from two counting estimates. -/
theorem twisted_bound {C b s D : ℝ} (hC : 1 ≤ C) (hs : 1 < s) (hs' : s ≤ 2)
    (hb : 0 < b) (hb' : b ≤ 1) (hD : 0 ≤ D) (hl : ∀ i, 0 ≤ l i)
    (hcount : ∀ t : ℝ, 0 < t → HasSum (fun i => if l i < t then w i else 0) (A t))
    (hsub : ∀ U : Finset ι, ∀ t : ℝ, 0 < t →
      ‖∑ i ∈ U, (if l i < t then w i else 0)‖ ≤ D * Real.exp t)
    (hA : ∀ t : ℝ, 0 < t → ‖A t‖ ≤ C * Real.exp ((1-b)*t)) (j : ℕ) :
    ‖∑' i, w i * (kernel s j (l i) : ℂ)‖ ≤ (3*C*b⁻¹) ^ (j+1) := by
  rw [(partial_summation hs hD hl hcount hsub j).1.tsum_eq]
  exact regular_bound hC hs.le hs' hb hb' hA j


private lemma main_term {s : ℝ} (hs : 1 < s) (κ : ℂ) (j : ℕ) :
    IntegrableOn (fun t => (κ * (Real.exp t : ℂ)) * (diff s j t : ℂ)) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), (κ * (Real.exp t : ℂ)) * (diff s j t : ℂ) =
      κ * ((s-1 : ℝ) : ℂ)⁻¹ ^ (j+1) + (if j = 0 then κ else 0) := by
  have hb := sub_pos.mpr hs
  have he (n : ℕ) (t : ℝ) : Real.exp t * kernel s n t = kernel (s-1) n t := by
    simpa using kernel_mul s (s-1) t n
  have hd (t : ℝ) : Real.exp t * diff s j t =
      s * kernel (s-1) j t - (if j = 0 then 0 else kernel (s-1) (j-1) t) := by
    unfold diff
    rw [mul_sub, mul_left_comm, he, mul_ite, mul_zero, he]
  have hdb : IntegrableOn (fun t => Real.exp t * diff s j t) (Ioi 0) := by
    simp_rw [hd]
    apply ((kernel_int hb j).const_mul s).sub
    split
    · exact integrable_zero _ _ _
    · exact kernel_int hb _
  simp_rw [mul_assoc, ← Complex.ofReal_mul]
  refine ⟨hdb.ofReal.const_mul _, ?_⟩
  rw [integral_const_mul, integral_complex_ofReal]
  simp_rw [hd]
  cases j with
  | zero =>
    simp only [if_true, sub_zero]
    rw [integral_const_mul, kernel_integral hb]
    push_cast
    have hn : (s : ℂ) - 1 ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    ring
  | succ j =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    rw [integral_sub ((kernel_int hb _).const_mul s) (kernel_int hb _), integral_const_mul,
      kernel_integral hb, kernel_integral hb]
    push_cast
    have hn : (s : ℂ) - 1 ≠ 0 := by exact_mod_cast hb.ne'
    rw [pow_succ _ (j+1)]
    field_simp
    ring


/-- Subtract the principal volume term explicitly. In (3.3) the regular
part includes κ only at index 0. -/
theorem principal_bound {C b s D : ℝ} {κ : ℂ} (hC : 1 ≤ C) (hs : 1 < s) (hs' : s ≤ 2)
    (hb : 0 < b) (hb' : b ≤ 1) (hD : 0 ≤ D) (hl : ∀ i, 0 ≤ l i)
    (hcount : ∀ t : ℝ, 0 < t → HasSum (fun i => if l i < t then w i else 0) (A t))
    (hsub : ∀ U : Finset ι, ∀ t : ℝ, 0 < t →
      ‖∑ i ∈ U, (if l i < t then w i else 0)‖ ≤ D * Real.exp t)
    (hA : ∀ t : ℝ, 0 < t → ‖A t - κ * Real.exp t‖ ≤ C * Real.exp ((1-b)*t)) (j : ℕ) :
    ‖(∑' i, w i * (kernel s j (l i) : ℂ)) -
      (κ * ((s-1 : ℝ) : ℂ)⁻¹ ^ (j+1) + (if j = 0 then κ else 0))‖ ≤ (3*C*b⁻¹) ^ (j+1) := by
  obtain ⟨h,hint⟩ := partial_summation hs hD hl hcount hsub j
  obtain ⟨hm,he⟩ := main_term hs κ j
  rw [h.tsum_eq, ← he, ← integral_sub hint hm]
  simp_rw [← sub_mul]
  exact regular_bound hC hs.le hs' hb hb' (A := fun t => A t - κ * Real.exp t) hA j

end Counting

end
end MixedPartial

/-! ## IdealMangoldt -/

/-! The von Mangoldt divisor identity for nonzero integral ideals. -/

namespace MixedTaylor
open NumberField UniqueFactorizationMonoid Finset
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K]

/-- Logarithm of the absolute norm, viewed in the complex numbers. -/
noncomputable def idealLog (I : (Ideal (𝓞 K))⁰) : ℂ :=
  (Real.log (Ideal.absNorm I.val : ℝ) : ℂ)

theorem idealLog_mul (I J : (Ideal (𝓞 K))⁰) : idealLog (I * J) = idealLog I + idealLog J := by
  have hi : (Ideal.absNorm I.val : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
  have hj : (Ideal.absNorm J.val : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  unfold idealLog
  rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, Real.log_mul hi hj, Complex.ofReal_add]

/-- A prime base and a positive integral exponent describe a prime power. -/
def PrimeBase (I : (Ideal (𝓞 K))⁰) (P : Ideal (𝓞 K)) : Prop :=
  Prime P ∧ ∃ n : ℕ, I.val = P ^ (n + 1)

private theorem unique_base {P Q : Ideal (𝓞 K)} {n m : ℕ}
    (hp : Prime P) (hq : Prime Q) (he : P ^ (n + 1) = Q ^ (m + 1)) : P = Q := by
  have h₁ : P ∣ Q := hp.dvd_of_dvd_pow (he ▸ dvd_pow_self P (Nat.succ_ne_zero n))
  have h₂ : Q ∣ P := hq.dvd_of_dvd_pow (he.symm ▸ dvd_pow_self Q (Nat.succ_ne_zero m))
  exact le_antisymm (Ideal.dvd_iff_le.mp h₂) (Ideal.dvd_iff_le.mp h₁)

/-- The ideal von Mangoldt function is supported on positive powers of
prime ideals and assigns to each the logarithm of the prime ideal norm. -/
noncomputable def idealMangoldt (I : (Ideal (𝓞 K))⁰) : ℂ :=
  if h : ∃ P, PrimeBase I P then (Real.log (Ideal.absNorm h.choose : ℝ) : ℂ) else 0

theorem idealMangoldt_prime_pow {I : (Ideal (𝓞 K))⁰} {P : Ideal (𝓞 K)}
    (hp : Prime P) {n : ℕ} (he : I.val = P ^ (n + 1)) :
    idealMangoldt I = (Real.log (Ideal.absNorm P : ℝ) : ℂ) := by
  have h : ∃ Q, PrimeBase I Q := ⟨P, hp, n, he⟩
  obtain ⟨hq, m, hm⟩ := h.choose_spec
  rw [idealMangoldt, dif_pos h, unique_base hq hp (hm.symm.trans he)]

private theorem log_factors (I : (Ideal (𝓞 K))⁰) :
    (∑ P ∈ (normalizedFactors I.val).toFinset, (normalizedFactors I.val).count P •
      (Real.log (Ideal.absNorm P : ℝ) : ℂ)) = idealLog I := by
  let S := normalizedFactors I.val
  have hfac : (∏ P ∈ S.toFinset, P ^ S.count P) = I.val := by
    rw [← prod_multiset_count]
    exact associated_iff_eq.mp (prod_normalizedFactors (nonZeroDivisors.ne_zero I.prop))
  have hne (P : Ideal (𝓞 K)) (hp : P ∈ S.toFinset) :
      (Ideal.absNorm (P ^ S.count P) : ℝ) ≠ 0 := by
    have hP := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ hP.ne_zero)))
  unfold idealLog
  conv_rhs => rw [← hfac, map_prod, Nat.cast_prod, Real.log_prod hne, Complex.ofReal_sum]
  apply sum_congr rfl
  intro P hp
  rw [map_pow, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    nsmul_eq_mul]

private theorem prime_power_divides {I : (Ideal (𝓞 K))⁰} {P : Ideal (𝓞 K)}
    (hp : Prime P) {n : ℕ} :
    P ^ (n + 1) ∣ I.val ↔ n < (normalizedFactors I.val).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hp.irreducible
    (nonZeroDivisors.ne_zero I.prop), normalize_eq]
  exact_mod_cast Nat.succ_le_iff

/-- Summing over all multiplicative decompositions counts each prime's
logarithm once for each occurrence of that prime in the factorization. -/
theorem idealMangoldt_sum (I : (Ideal (𝓞 K))⁰) :
    HasSum (fun z : {z : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ // z.1 * z.2 = I} =>
      idealMangoldt z.val.2) (idealLog I) := by
  let S := normalizedFactors I.val
  let J := Σ P : ↥S.toFinset, Fin (S.count P.val)
  let F := {z : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ // z.1 * z.2 = I}
  have hprime (P : ↥S.toFinset) : Prime P.val :=
    prime_of_normalized_factor _ (Multiset.mem_toFinset.mp P.property)
  let Y := fun j : J => (⟨j.fst.val ^ (j.snd.val + 1),
    mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (hprime j.fst).ne_zero)⟩ :
      (Ideal (𝓞 K))⁰)
  have hdiv (j : J) : Y j ∣ I :=
    nonZeroDivisors_dvd_iff_dvd_coe.mpr ((prime_power_divides (hprime j.fst)).mpr j.snd.isLt)
  choose X hX using hdiv
  let f : J → F := fun j => ⟨(X j, Y j), (mul_comm _ _).trans (hX j).symm⟩
  have hin : Function.Injective f := by
    rintro ⟨P, n⟩ ⟨Q, m⟩ he
    have he' : P.val ^ (n.val + 1) = Q.val ^ (m.val + 1) :=
      congrArg (fun z : F => z.val.2.val) he
    have hpq : P = Q := Subtype.ext (unique_base (hprime P) (hprime Q) he')
    subst Q
    have he'' := congrArg (emultiplicity P.val) he'
    rw [emultiplicity_pow_self_of_prime (hprime P),
        emultiplicity_pow_self_of_prime (hprime P)] at he''
    have hn : n.val + 1 = m.val + 1 := by exact_mod_cast he''
    have hnm : n = m := Fin.ext (Nat.succ.inj hn)
    subst m
    rfl
  let V := fun z : F => idealMangoldt z.val.2
  have hsupp (z : F) (hz : z ∉ Set.range f) : V z = 0 := by
    refine dif_neg ?_
    rintro ⟨P, hp, n, hn⟩
    have hd : P ^ (n + 1) ∣ I.val := by
      rw [← hn]
      exact ⟨z.val.1.val, (congrArg Subtype.val z.property).symm.trans (mul_comm _ _)⟩
    have hlt : n < S.count P := (prime_power_divides hp).mp hd
    have hmem : P ∈ S.toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt hlt))
    let j : J := ⟨⟨P, hmem⟩, ⟨n, hlt⟩⟩
    have h₂ : (f j).val.2 = z.val.2 := Subtype.ext hn.symm
    apply hz
    refine ⟨j, Subtype.ext (Prod.ext ?_ h₂)⟩
    apply Subtype.ext
    apply mul_right_cancel₀ (nonZeroDivisors.ne_zero z.val.2.property)
    change ((f j).val.1 * z.val.2).val = (z.val.1 * z.val.2).val
    rw [z.property, ← h₂, (f j).property]
  change HasSum V (idealLog I)
  rw [← hin.hasSum_iff hsupp]
  have hsum : (∑ j : J, (V ∘ f) j) = idealLog I := by
    rw [Fintype.sum_sigma, ← log_factors I]
    change (∑ P : ↥S.toFinset, ∑ n : Fin (S.count P.val), (V ∘ f) ⟨P, n⟩) =
      ∑ P ∈ S.toFinset, S.count P • (Real.log (Ideal.absNorm P : ℝ) : ℂ)
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro P _
    have hterm (n : Fin (S.count P.val)) :
        (V ∘ f) ⟨P, n⟩ = (Real.log (Ideal.absNorm P.val : ℝ) : ℂ) :=
      idealMangoldt_prime_pow (hprime P) (n := n.val) rfl
    simp only [hterm, sum_const, card_univ, Fintype.card_fin]
  rw [← hsum]
  exact hasSum_fintype _

end MixedTaylor

/-! ## IdealMangoldtBound -/

namespace MixedTaylor
open NumberField
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K]

theorem norm_idealMangoldt_le (I : (Ideal (𝓞 K))⁰) :
    ‖idealMangoldt I‖ ≤ Real.log (Ideal.absNorm I.val : ℝ) := by
  have hi := Ideal.absNorm_pos_of_nonZeroDivisors I
  unfold idealMangoldt
  split_ifs with h
  · obtain ⟨hp, n, hn⟩ := h.choose_spec
    have hpos := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero)
    have hd : Ideal.absNorm h.choose ∣ Ideal.absNorm I.val :=
      map_dvd Ideal.absNorm (hn.symm ▸ dvd_pow_self h.choose (Nat.succ_ne_zero n))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.log_nonneg (by exact_mod_cast hpos : 1 ≤ (Ideal.absNorm h.choose : ℝ)))]
    exact Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast Nat.le_of_dvd hi hd)
  · rw [norm_zero]
    exact Real.log_nonneg (by exact_mod_cast hi)

/-- Nonvanishing implies a positive power of a nonzero prime ideal. -/
theorem prime_power_of_idealMangoldt_ne_zero {I : (Ideal (𝓞 K))⁰}
    (h : idealMangoldt I ≠ 0) :
    ∃ P : Ideal (𝓞 K), Prime P ∧ ∃ n : ℕ, I.val = P ^ (n + 1) := by
  by_contra h₀
  exact h (dif_neg h₀)

end MixedTaylor

/-! ## SieveFactors -/

namespace MixedSieve

open Finset Real

noncomputable section

private def rpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

/-- A finite Euler product at exponent one bounds the harmonic sum from below. -/
theorem harmonic_product (z : ℕ) :
    (harmonic z : ℝ) ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hprime : ∀ {p : ℕ}, p.Prime → ‖rpowHom (-1) p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ (-1 : ℝ)‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hprime (z + 1)).2
  have hh : HasSum ((Nat.smoothNumbers (z + 1)).indicator (fun n : ℕ => (n : ℝ)⁻¹))
      (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)⁻¹) := by
    apply hasSum_subtype_iff_indicator.mp
    simpa [Function.comp_def, rpowHom, Real.rpow_neg_one, Nat.primesLE] using hs
  rw [← hh.tsum_eq]
  refine le_trans ?_ (hh.summable.sum_le_tsum (Icc 1 z) ?_)
  · simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply le_of_eq
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt h1 (Nat.lt_succ_of_le h2))]
  · intro n _
    exact Set.indicator_nonneg (fun n _ => by positivity) n

/-- The elementary integral bound for the zeta series to the right of one. -/
private theorem zeta_bound {s : ℝ} (hs : s < -1) :
    (∑' n : ℕ, (n : ℝ) ^ s) ≤ 1 + -1 / (s + 1) := by
  have h0 : s < 0 := by linarith
  have ha : AntitoneOn (fun x : ℝ => x ^ s) (Set.Ici ((1 : ℕ) : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx) hxy h0.le
  have ht := ha.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
    (fun x hx => Real.rpow_nonneg (le_trans (by norm_num) (le_of_lt hx)) _)
  rw [integral_Ioi_rpow_of_lt hs (by norm_num), Nat.cast_one, Real.one_rpow] at ht
  rw [← (Real.summable_nat_rpow.mpr hs).sum_add_tsum_nat_add 2]
  simpa only [sum_range_succ, sum_range_zero, Nat.cast_zero, Real.zero_rpow h0.ne,
    Nat.cast_one, Real.one_rpow, zero_add, Nat.add_assoc] using add_le_add_right ht 1

private theorem euler_product_bound (z : ℕ) {s : ℝ} (hs : s < -1) :
    (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ s)⁻¹) ≤ 1 + -1 / (s + 1) := by
  have hsum : Summable (rpowHom s) := Real.summable_nat_rpow.mpr hs
  rw [show (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ s)⁻¹) =
      ∏ p ∈ Nat.primesBelow (z + 1), (1 - rpowHom s p)⁻¹ from rfl,
    EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hsum]
  exact (hsum.tsum_subtype_le _ _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) s)).trans
    (zeta_bound hs)

/-- The reciprocal sum over the sieving primes, via exponent 1 + 1/log z. -/
theorem prime_reciprocal (z : ℕ) :
    (∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹) ≤ exp 1 * log (1 + log z) := by
  by_cases hz : 1 < z
  · have hz' : 1 < (z : ℝ) := by exact_mod_cast hz
    have hl := Real.log_pos hz'
    let s := -1 - (log z)⁻¹
    have hs : s < -1 := sub_lt_self _ (inv_pos.mpr hl)
    have hp : ∀ p ∈ Nat.primesLE z, 0 < 1 - (p : ℝ) ^ s := by
      intro p hp
      have hp' := (Nat.mem_primesLE.mp hp).2.one_lt
      exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast hp') (by linarith))
    have hprod := euler_product_bound z hs
    have he : -1 / (s + 1) = log z := by
      rw [show s + 1 = -(log z)⁻¹ by unfold s; ring]
      field_simp
    rw [he] at hprod
    have hlog := Real.log_le_log (prod_pos fun p h => inv_pos.mpr (hp p h)) hprod
    rw [Real.log_prod (fun p h => (inv_pos.mpr (hp p h)).ne')] at hlog
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (exp_pos 1).le)
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    obtain ⟨hpz, hpr⟩ := Nat.mem_primesLE.mp h
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    calc
      (p : ℝ)⁻¹ ≤ exp 1 * (p : ℝ) ^ s := by
        rw [← Real.rpow_neg_one, Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0,
          ← Real.exp_add, Real.exp_le_exp]
        have hle : log p / log z ≤ 1 := (div_le_one₀ hl).mpr
          (Real.log_le_log hp0 (by exact_mod_cast hpz))
        rw [div_eq_mul_inv] at hle
        unfold s
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos 1).le
        rw [Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (hp p h)]
  · interval_cases z <;> simp

private theorem log_nonneg_nat (a : ℕ) : 0 ≤ log (a : ℝ) := by
  rcases eq_zero_or_pos a with rfl | ha
  · simp
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ a from ha))

/-- Upper bound for B, uniform in the multiplier a. -/
theorem mass_bound (a z : ℕ) :
    (∑ p ∈ Nat.primesLE z, nu a p / p) ≤ 6 * log (1 + log z) := by
  have hh := Real.log_nonneg (show 1 ≤ 1 + log z by linarith [log_nonneg_nat z])
  calc
    _ ≤ 2 * ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold nu
      split <;> norm_num
    _ ≤ 2 * (exp 1 * log (1 + log z)) :=
      mul_le_mul_of_nonneg_left (prime_reciprocal z) (by norm_num)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hh]

private theorem prime_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private theorem correction_bound (a : ℕ) :
    (∏ p ∈ Nat.primesLE a, (1 - (p : ℝ)⁻¹)⁻¹) ≤ (1 + log a) ^ 6 := by
  have hpos : ∀ p ∈ Nat.primesLE a, 0 < (1 - (p : ℝ)⁻¹)⁻¹ :=
    fun _ hp => inv_pos.mpr (prime_factor_pos (Nat.mem_primesLE.mp hp).2)
  have ha := log_nonneg_nat a
  have hh := Real.log_nonneg (show 1 ≤ 1 + log a by linarith)
  apply (Real.log_le_log_iff (prod_pos hpos) (by positivity)).mp
  rw [Real.log_prod (fun p hp => (hpos p hp).ne'), Real.log_pow]
  calc
    _ ≤ 2 * ∑ p ∈ Nat.primesLE a, (p : ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hu : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      refine (Real.log_le_sub_one_of_pos (hpos p hp)).trans ?_
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (prime_factor_pos hpr)]
      nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
    _ ≤ 2 * (exp 1 * log (1 + log a)) :=
      mul_le_mul_of_nonneg_left (prime_reciprocal a) (by norm_num)
    _ ≤ _ := by
      norm_num
      linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hh]

private theorem pair_factor_nonneg (a : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ 1 - nu a p / p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [sub_nonneg, div_le_one₀ (by linarith : 0 < (p : ℝ))]
  unfold nu
  split <;> linarith

private theorem pair_factor (a : ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - nu a p / p) * ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 ≤
      if p ∣ a then (1 - (p : ℝ)⁻¹)⁻¹ else 1 := by
  have hc := prime_factor_pos hp
  unfold nu
  split
  · rw [one_div, sq, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · rw [div_eq_mul_inv, inv_pow, ← div_eq_mul_inv, div_le_one₀ (by positivity)]
    nlinarith [sq_nonneg (p : ℝ)⁻¹]

/-- The factor at a prime dividing a costs at most one correction factor.
Bounding all such factors by the Euler product up to a gives the stated loss. -/
theorem product_bound {a z : ℕ} (ha : 0 < a) (hz : 1 < z) :
    (∏ p ∈ Nat.primesLE z, (1 - nu a p / p)) ≤ (1 + log a) ^ 6 / (log z) ^ 2 := by
  have hl : 0 < log (z : ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hsub : (Nat.primesLE z).filter (fun p => p ∣ a) ⊆ Nat.primesLE a := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd ha hd, (Nat.mem_primesLE.mp hp).2⟩
  have hlog : log (z : ℝ) ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hh := log_le_harmonic_floor z (Nat.cast_nonneg z)
    rw [Nat.floor_natCast] at hh
    exact hh.trans (harmonic_product z)
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  calc
    _ ≤ (∏ p ∈ Nat.primesLE z, (1 - nu a p / p)) *
        (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlog 2)
        (prod_nonneg fun _ hp => pair_factor_nonneg a (Nat.mem_primesLE.mp hp).2)
    _ ≤ ∏ p ∈ Nat.primesLE z with p ∣ a, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [← prod_pow, ← prod_mul_distrib, prod_filter]
      exact prod_le_prod (fun _ hp => mul_nonneg
        (pair_factor_nonneg a (Nat.mem_primesLE.mp hp).2) (sq_nonneg _))
        (fun _ hp => pair_factor a (Nat.mem_primesLE.mp hp).2)
    _ ≤ ∏ p ∈ Nat.primesLE a, (1 - (p : ℝ)⁻¹)⁻¹ := by
      refine prod_le_prod_of_subset_of_one_le hsub ?_ ?_
      · exact fun p hp => (inv_pos.mpr (prime_factor_pos (Nat.mem_primesLE.mp (hsub hp)).2)).le
      · exact fun p hp _ => (one_le_inv₀ (prime_factor_pos (Nat.mem_primesLE.mp hp).2)).mpr
          (sub_le_self _ (by positivity))
    _ ≤ _ := correction_bound a

/-- Explicit pair sieve bound without any sums or products over primes. -/
theorem pair_estimate {a z h : ℕ} (N : ℕ) (ha : 0 < a) (hz : 1 < z) (he : Even h) :
    ((pairs a N z).card : ℝ) ≤
      N * ((1 + log a) ^ 6 / (log z) ^ 2 +
        (6 * log (1 + log z)) ^ (h + 1) / (h + 1).factorial) + (z : ℝ) ^ (2 * h) := by
  refine (pair_count a N (by omega : 0 < z) he).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left (add_le_add (product_bound ha hz) ?_) (by positivity)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ (mass_bound a z) _) (by positivity)
    refine sum_nonneg fun p _ => ?_
    unfold nu
    split <;> positivity
  · calc
      _ ≤ ∑ _ ∈ Icc 1 (z ^ h), ((z ^ h : ℕ) : ℝ) :=
        sum_le_sum fun _ hd => Nat.cast_le.mpr (mem_Icc.mp hd).2
      _ = (z : ℝ) ^ (2 * h) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_pow,
          mul_comm 2 h, pow_mul, sq]

end

end MixedSieve

/-! ## Cheb -/

namespace Mixed

open Filter Finset Real

/-- A convenient explicit lower bound at the eighth-power scale.
At that scale the square-root and logarithmic errors are small. -/
private theorem theta_eighth {n : ℕ} (hn : 100 ≤ n) :
    (n : ℝ) ^ 8 / 4 ≤ Chebyshev.theta (↑(n ^ 8 : ℕ)) := by
  have h : 100 ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) := by linarith
  have h1 : 1 ≤ (n : ℝ) := by linarith
  have h5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast Nat.le_self_pow (by decide : 5 ≠ 0) n
  have h8 : 100 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := by
    have h3 : 100 ≤ (n : ℝ) ^ 3 :=
      h.trans (by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) n)
    exact (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (n : ℝ) ^ 5)).trans_eq (by ring)
  have hl : log (n : ℝ) ≤ n := by linarith [log_le_sub_one_of_pos h0]
  have hl' : log ((n : ℝ) ^ 8 + 1) ≤ 9 * n := by
    calc
      _ ≤ log ((n : ℝ) ^ 9) := by
        apply log_le_log (by positivity)
        rw [pow_succ (n : ℝ) 8]
        have h8' : 1 ≤ (n : ℝ) ^ 8 := one_le_pow₀ h1
        nlinarith
      _ ≤ _ := by rw [Real.log_pow]; norm_num; linarith
  have hs : √((n : ℝ) ^ 8) = (n : ℝ) ^ 4 := by
    rw [show (n : ℝ) ^ 8 = ((n : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hθ := Chebyshev.theta_ge (n ^ 8)
  rw [Nat.cast_pow, hs, Real.log_pow, Nat.cast_ofNat] at hθ
  rw [Nat.cast_pow]
  have hlog : (1 : ℝ) / 2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hθ, h5, h8, hl',
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n : ℝ) ^ 4),
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (n : ℝ) ^ 8)]

/-- A lower bound on the number of primes in (n⁸ / 100, n⁸]. -/
theorem interval_prime_bound {n : ℕ} (hn : 100 ≤ n) :
    (n : ℝ) ^ 8 / (100 * Real.log n) ≤
      (((Ioc (n ^ 8 / 100) (n ^ 8)).filter Nat.Prime).card : ℝ) := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < log (n : ℝ) := log_pos hn1
  have hl := theta_eighth hn
  have hu : Chebyshev.theta (↑(n ^ 8 / 100 : ℕ)) ≤ 2 * ((n : ℝ) ^ 8 / 100) := by
    apply (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
    have h4 : log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have hdiv : (↑(n ^ 8 / 100 : ℕ) : ℝ) ≤ (n : ℝ) ^ 8 / 100 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
      exact_mod_cast Nat.div_mul_le_self (n ^ 8) 100
    exact mul_le_mul h4 hdiv (by positivity) (by norm_num)
  let P := (Ioc (n ^ 8 / 100) (n ^ 8)).filter Nat.Prime
  have hsub := Nat.primesLE_mono (Nat.div_le_self (n ^ 8) 100)
  have he : Nat.primesLE (n ^ 8) \ Nat.primesLE (n ^ 8 / 100) = P := by
    apply Finset.ext
    intro p
    constructor
    · intro h
      obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp ha
      have hlt : n ^ 8 / 100 < p :=
        lt_of_not_ge (fun h' => hb (Nat.mem_primesLE.mpr ⟨h', hp⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hle⟩, hp⟩
    · intro h
      obtain ⟨ha, hp⟩ := Finset.mem_filter.mp h
      obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp ha
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hp⟩,
        fun h' => hlt.not_ge (Nat.mem_primesLE.mp h').1⟩
  have hdiff : Chebyshev.theta (↑(n ^ 8 : ℕ)) - Chebyshev.theta (↑(n ^ 8 / 100 : ℕ)) ≤
      (P.card : ℝ) * (8 * log n) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
      ← sum_sdiff_eq_sub hsub, he]
    calc
      _ ≤ ∑ _p ∈ P, 8 * log (n : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hh := (mem_Ioc.mp (mem_filter.mp hp).1).2
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
        have hle : (p : ℝ) ≤ (n : ℝ) ^ 8 := by exact_mod_cast hh
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hp0 hle
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  apply (div_le_iff₀ (by positivity : 0 < 100 * log (n : ℝ))).mpr
  change (n : ℝ) ^ 8 ≤ (P.card : ℝ) * (100 * log n)
  linarith only [hl, hu, hdiff, show 0 ≤ (n : ℝ) ^ 8 by positivity]

theorem many_interval_primes :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 8 / (100 * Real.log n) ≤
      (((Ioc (n ^ 8 / 100) (n ^ 8)).filter Nat.Prime).card : ℝ) := by
  filter_upwards [eventually_ge_atTop 100] with n hn
  exact interval_prime_bound hn

theorem enough_primes :
    ∀ᶠ t : ℕ in atTop,
      let k : ℕ := 2 ^ t
      let n : ℕ := 2 ^ k
      n ^ 8 ≤ 100 * k * ((Ioc (n ^ 8 / 100) (n ^ 8)).filter Nat.Prime).card := by
  filter_upwards [eventually_ge_atTop 100] with t ht
  let k : ℕ := 2 ^ t
  let n : ℕ := 2 ^ k
  let P := (Ioc (n ^ 8 / 100) (n ^ 8)).filter Nat.Prime
  have hk : 100 ≤ k := ht.trans t.lt_two_pow_self.le
  have hn : 100 ≤ n := hk.trans k.lt_two_pow_self.le
  have hpos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog : log (n : ℝ) ≤ k := by
    unfold n
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hmain : (n : ℝ) ^ 8 ≤ 100 * (k : ℝ) * P.card := by
    calc
      _ ≤ (P.card : ℝ) * (100 * log n) :=
        (div_le_iff₀ (by positivity : 0 < 100 * log n)).mp (interval_prime_bound hn)
      _ ≤ (P.card : ℝ) * (100 * (k : ℝ)) := by gcongr
      _ = _ := mul_comm _ _
  change n ^ 8 ≤ 100 * k * P.card
  exact_mod_cast hmain

theorem enough_growth : ∀ᶠ t : ℕ in atTop, (10 : ℕ) ^ 18 * t ^ 10 ≤ 2 ^ t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 10 ^ 18))]
    with t ht
  have ht' : (t : ℝ) ^ 10 / 2 ^ t < 1 / 10 ^ 18 := ht
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at ht'
  exact_mod_cast ht'.le

end Mixed

/-! ## SieveEst -/

namespace MixedSieve

open Real

private theorem factorial_tail {t k : ℕ} (hk : k = 2 ^ t)
    {b : ℝ} (hb : 0 ≤ b) (hbt : b ≤ 12 * t) :
    b ^ (400 * t + 1) / (400 * t + 1).factorial ≤ 1 / (k : ℝ) ^ 2 := by
  have hk0 : 0 < k := by rw [hk]; positivity
  have hem : exp (2 * b) ≤ (2 : ℝ) ^ (48 * t) := by
    rw [← Real.exp_log (by positivity : 0 < (2 : ℝ) ^ (48 * t)), Real.log_pow, Real.exp_le_exp]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t)
      (show 0 ≤ log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
  have hpow : (2 : ℝ) ^ (48 * t) * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (400 * t + 1) := by
    rw [hk, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)^2)).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ (400 * t + 1))).mp
  rw [← mul_assoc, ← mul_div_assoc, ← mul_pow, mul_one]
  exact (mul_le_mul_of_nonneg_right
    ((Real.pow_div_factorial_le_exp (2 * b) (by positivity) (400 * t + 1)).trans hem)
    (sq_nonneg (k : ℝ))).trans hpow

private theorem logs_bound {t k u a : ℕ} (ht : 10 ≤ t) (hk : k = 2 ^ t) (hu : u ≤ k)
    (hku : k ≤ u * (2000 * t)) (ha : 0 < a) (ha' : a ≤ k ^ 4) :
    (1 + log (a : ℝ)) ≤ 5 * t ∧
      k ≤ log ((2 : ℝ) ^ u) * (4000 * t) ∧
      6 * log (1 + log ((2 : ℝ) ^ u)) ≤ 12 * t := by
  have ht' : 10 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 := Nat.cast_nonneg (α := ℝ) t
  have hu0 := Nat.cast_nonneg (α := ℝ) u
  have hklog : log (k : ℝ) ≤ t := by
    rw [hk, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith [Real.log_two_lt_d9]
  have hu' : log ((2 : ℝ) ^ u) ≤ (k : ℝ) := by
    rw [Real.log_pow]
    exact le_trans (by nlinarith [Real.log_two_lt_d9] : (u : ℝ) * log 2 ≤ u)
      (Nat.cast_le.mpr hu)
  refine ⟨?_, ?_, ?_⟩
  · have haR : (a : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast ha'
    have hh := Real.log_le_log (by positivity) haR
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  · have hh : (k : ℝ) ≤ (u : ℝ) * (2000 * t) := by exact_mod_cast hku
    rw [Real.log_pow]
    nlinarith [mul_nonneg (mul_nonneg hu0 ht0)
      (show 0 ≤ log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
  · have hk0 : 0 < k := by rw [hk]; positivity
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk0)
    have hu1 : 0 ≤ log ((2 : ℝ) ^ u) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have hh := Real.log_le_log (by positivity : 0 < 1 + log ((2 : ℝ) ^ u))
      (show 1 + log ((2 : ℝ) ^ u) ≤ 2 * (k : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    linarith [Real.log_two_lt_d9]

/-- Numerical specialization of the pair sieve at the double-exponential scale. -/
theorem numeric_pairs (t k n a N : ℕ) (ht : 10 ≤ t) (hk : k = 2 ^ t) (hn : n = 2 ^ k)
    (hl : 2000 * t ≤ k) (ha : 0 < a) (ha' : a ≤ k ^ 4) :
    ((pairs a N (2 ^ (k / (1000 * t)))).card : ℝ) ≤
      (N : ℝ) * (10 ^ 12 * (t : ℝ) ^ 8 / (k : ℝ) ^ 2) + (n : ℝ) ^ 2 := by
  let u := k / (1000 * t)
  have hk0 : 0 < k := by omega
  have hdu : u * (1000 * t) ≤ k := by
    rw [mul_comm]
    exact Nat.mul_div_le k (1000 * t)
  have hku : k ≤ u * (2000 * t) := by
    have hdiv : 1000 * t * u + k % (1000 * t) = k := Nat.div_add_mod k (1000 * t)
    have hr := Nat.mod_lt k (by omega : 0 < 1000 * t)
    nlinarith
  have hu0 : 0 < u := Nat.div_pos (by omega) (by omega)
  have hz : 1 < 2 ^ u := one_lt_pow₀ (by norm_num) hu0.ne'
  have hlog : 0 < log ((2 : ℝ) ^ u) := Real.log_pos (by exact_mod_cast hz)
  have ha1 : 0 ≤ log (a : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a from ha))
  obtain ⟨hla, hlk, hlb⟩ := logs_bound ht hk (Nat.div_le_self _ _) hku ha ha'
  refine (pair_estimate N ha hz (show Even (400 * t) from Even.mul_right (by decide) t)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)) ?_
  · have hprod : (1 + log (a : ℝ)) ^ 6 / log ((2 : ℝ) ^ u) ^ 2 ≤
        250000000000 * (t : ℝ) ^ 8 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ (5 * (t : ℝ)) ^ 6 * (log ((2 : ℝ) ^ u) * (4000 * t)) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hla _) (pow_le_pow_left₀
            (Nat.cast_nonneg k) hlk _) (by positivity) (by positivity)
        _ = _ := by ring
    have hb : 0 ≤ 6 * log (1 + log ((2 : ℝ) ^ u)) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    refine (add_le_add hprod (factorial_tail hk hb hlb)).trans ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    linarith [one_le_pow₀ (n := 8) ht1]
  · have hsmall : u * (400 * t) ≤ k := (Nat.mul_le_mul_left u (by omega)).trans hdu
    rw [hn, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end MixedSieve

/-! ## Shifted -/

namespace Mixed
open Finset OMA.S_mo_75480
open scoped Classical

/-- Shifted primes in a dyadic interval and the prescribed large factors. -/
def interval (n : ℕ) := (Ioc (n^8 / 100) (n^8)).filter Nat.Prime

def badPair (n k l : ℕ) : Prop :=
  ∃ p ∈ (l-1).primeFactors, n^8 / k^4 < p

noncomputable def excluded (n k : ℕ) :=
  (interval n).filter fun l => badPair n k l

private theorem card_needed {n k : ℕ} (hk : 10000 ≤ k) (hn : 1000*k ≤ n) (hnk : n ≤ 2^k) :
    (n^8)^(n^8/k^4) * 2^(n^7) ≤ (2:ℕ)^(n^8/(200*k)-5) := by
  let y := n^8 / k^4
  have h₁ : 6400*k^2 ≤ k^4 := by
    rw [show k^4 = k^2*k^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h₂ : 6400*k^2*y ≤ n^8 :=
    (Nat.mul_le_mul_right _ h₁).trans (Nat.mul_div_le _ _)
  have h₃ : 1000*k*n^7 ≤ n^8 := by
    exact (Nat.mul_le_mul_right (n^7) hn).trans_eq (by ring)
  have h₄ : 10 ≤ n^7 := le_trans (show 10 ≤ n by omega) (Nat.le_self_pow (by decide) n)
  have h₅ := Nat.mul_le_mul_left k h₄
  have ht : 200*k * (k*8*y+n^7+5) ≤ n^8 := by
    nlinarith
  have ht' := (Nat.le_div_iff_mul_le (show 0 < 200*k by omega)).mpr
    (by rw [mul_comm]; exact ht : (k*8*y+n^7+5)*(200*k) ≤ n^8)
  calc
    _ ≤ ((2^k)^8)^y * 2^(n^7) := by gcongr
    _ = 2^(k*8*y+n^7) := by rw [pow_add,pow_mul,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem small_sum {G n k : ℕ} {Q : Finset ℕ}
    (hg : 0 < G) (hk : 16*G ≤ k) (hn : 10000 ≤ n)
    (hQ : Q ⊆ interval n) (hcard : Q.card = n^8 / (200*k)) :
    (∑ l ∈ Q, 1 / ((l:ℝ)-1)) ≤ 1 / (16*(G:ℝ)) := by
  have hn' : 0 < n := by omega
  have hg' : 0 < (G:ℝ) := by positivity
  have hb : (Q.card:ℝ)*200*(16*G) ≤ (n:ℝ)^8 := by
    have h₁ : Q.card*(200*(16*G)) ≤ n^8 := by
      rw [hcard]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)).trans (by rw [mul_comm]; exact Nat.mul_div_le _ _)
    rw [mul_assoc]
    exact_mod_cast h₁
  calc
    _ ≤ ∑ _l ∈ Q, (200:ℝ)/(n:ℝ)^8 := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨hle,hp⟩ := mem_filter.mp (hQ hl)
      have hlo := (mem_Ioc.mp hle).1
      have hh := hp.two_le
      have hx : (n:ℝ)^8 ≤ 200*((l:ℝ)-1) := by
        have hz : n^8 + 200 ≤ 200*l := by omega
        have hz' : (n:ℝ)^8 + 200 ≤ 200*(l:ℝ) := by exact_mod_cast hz
        linarith
      have hpos : 0 < (l:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
      exact (div_le_div_iff₀ hpos (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem smooth_of_card {B G n k : ℕ} (hg : 0 < G)
    (hk : 10000 ≤ k) (hB : B ≤ k) (hG : 16*G ≤ k) (hn : 1000*k ≤ n)
    (hnk : n ≤ 2^k)
    (h₁ : n^8 ≤ 100*k*(interval n).card)
    (h₂ : 200*k*(excluded n k).card ≤ n^8) :
    Nonempty (Auxiliary B G) := by
  let A := (interval n).filter fun l => ¬ badPair n k l
  have he : (excluded n k).card + A.card = (interval n).card :=
    card_filter_add_card_filter_not _
  have hsize : n^8/(200*k) ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 200*k by omega)
    refine (Nat.mul_div_le _ _).trans ?_
    rw [← he] at h₁
    nlinarith
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq hsize
  have hsub : Q ⊆ interval n := hQ.trans (filter_subset _ _)
  refine auxiliary_of_sizes B G n (n^8/k^4) Q (by omega) (by omega) (by omega)
    ?_ ?_ (small_sum hg hG (by omega) hsub hq) ?_
  · intro l hl
    obtain ⟨hs,hp⟩ := mem_filter.mp (hsub hl)
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hs
    have hpow : n ≤ n^8 := Nat.le_self_pow (by decide) n
    exact ⟨hp,by omega,hhi⟩
  · intro l hl p hp
    exact le_of_not_gt fun hh => (mem_filter.mp (hQ hl)).2 ⟨p,hp,hh⟩
  · rw [hq]
    exact card_needed hk hn hnk

end Mixed

/-! ## PairSum -/

namespace Mixed
open Finset MixedSieve

private theorem logsum {k t : ℕ} (h : k = 2^t) (ht : 1 ≤ t) :
    (∑ a ∈ Icc 1 (k^4), (1:ℝ)/a) ≤ 5*(t:ℝ) := by
  calc
    _ ≤ 1 + Real.log ((k^4:ℕ):ℝ) := by
      simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log (k^4)
    _ ≤ _ := by
      rw [h]
      push_cast
      rw [Real.log_pow,Real.log_pow]
      push_cast
      have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
      nlinarith [Real.log_two_lt_d9]

theorem pair_sum {k t n z : ℕ} (ht : 10 ≤ t) (hk : k = 2^t) (hn : n = 2^k)
    (hg : 10^18*t^10 ≤ k)
    (hp : ∀ a ∈ Icc 1 (k^4), ((pairs a (n^8/a) z).card : ℝ) ≤
      (↑(n^8/a:ℕ):ℝ) * (10^12*(t:ℝ)^8/(k:ℝ)^2) + (n:ℝ)^2) :
    200*k * (∑ a ∈ Icc 1 (k^4), (pairs a (n^8/a) z).card) ≤ n^8 := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hk' : 0 < (k:ℝ) := by rw [hk]; positivity
  have hn' : 0 < (n:ℝ) := by rw [hn]; positivity
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (hn ▸ (Nat.lt_two_pow_self (n := k)).le : k ≤ n)
  have hg' : 10^18*(t:ℝ)^10 ≤ k := by exact_mod_cast hg
  have hpk : 400 ≤ (k:ℝ) := by linarith [one_le_pow₀ ht' (n := 10)]
  let x : ℝ := 10^12*(t:ℝ)^8/k^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : (∑ a ∈ Icc 1 (k^4), ((pairs a (n^8/a) z).card : ℝ)) ≤
      5 * t * ((n:ℝ)^8*x) + (k:ℝ)^4*(n:ℝ)^2 := by
    calc
      _ ≤ ∑ a ∈ Icc 1 (k^4), ((1:ℝ)/a * ((n:ℝ)^8*x) + (n:ℝ)^2) := by
        refine sum_le_sum fun a ha => (hp a ha).trans (add_le_add_left ?_ _)
        rw [← mul_assoc,one_div,inv_mul_eq_div]
        apply mul_le_mul_of_nonneg_right _ hx
        have ha' := (mem_Icc.mp ha).1
        rw [le_div_iff₀ (by positivity : 0 < (a:ℝ))]
        rw [mul_comm]
        exact_mod_cast Nat.mul_div_le (n^8) a
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
        simp only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (logsum hk (by omega)) (by positivity)) _
  have h₁ : 200 * (k:ℝ) * (5*t*((n:ℝ)^8*x)) ≤ (n:ℝ)^8 / 2 := by
    have hc : 2*200*5*10^12*(t:ℝ)^9 ≤ k := by
      linarith [pow_le_pow_right₀ ht' (show 9 ≤ 10 by decide),
        show 0 ≤ (t:ℝ)^9 by positivity]
    unfold x
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (n:ℝ)^8 by positivity)]
  have h₂ : 200 * (k:ℝ) * ((k:ℝ)^4*(n:ℝ)^2) ≤ (n:ℝ)^8 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc
      _ = 400*(k:ℝ)^5*(n:ℝ)^2 := by ring
      _ ≤ (n:ℝ)*n^5*n^2 := by gcongr; exact hpk.trans hkn
      _ = _ := by ring
  have hsum := (mul_le_mul_of_nonneg_left hu (show 0 ≤ 200*(k:ℝ) by positivity))
  rw [mul_add] at hsum
  have hfinal := hsum.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))
  exact_mod_cast hfinal
end Mixed

/-! ## Cover -/

namespace Mixed
open Finset MixedSieve
open scoped Classical

theorem cover_pairs {n k z : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hz : z ≤ n) :
    (excluded n k).card ≤ ∑ a ∈ Icc 1 (k^4), (pairs a (n^8/a) z).card := by
  let T (a : ℕ) := (pairs a (n^8/a) z).image fun r => a*r+1
  have hsub : excluded n k ⊆ (Icc 1 (k^4)).biUnion T := by
    intro l hl
    obtain ⟨hl',p,hp,hlt⟩ := mem_filter.mp hl
    obtain ⟨hi,hq⟩ := mem_filter.mp hl'
    have hhi := (mem_Ioc.mp hi).2
    obtain ⟨hp₁,hp₂,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨a,ha⟩ := hp₂
    have he : a*p+1 = l := by rw [mul_comm,← ha]; exact Nat.sub_add_cancel hq.one_lt.le
    have ha' : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul,zero_add] at he; exact hq.ne_one he.symm
    have h₁ : n^8 < p*k^4 := (Nat.div_lt_iff_lt_mul (by positivity)).mp hlt
    have ha₁ : a ≤ k^4 := by
      by_contra! h
      have hm : p*k^4 ≤ a*p := by rw [mul_comm]; exact Nat.mul_le_mul_right p h.le
      omega
    have hpz : z < p := by
      by_contra! h
      have hnn : 0 < n := hk.trans_le hkn
      have hm : p*k^4 ≤ n^8 := calc
        _ ≤ n*n^4 := by gcongr; exact h.trans hz
        _ = n^5 := by ring
        _ ≤ n^8 := Nat.pow_le_pow_right hnn (by decide)
      omega
    have hlz : z < l := hpz.trans_le ((Nat.le_mul_of_pos_left _ ha').trans (by omega))
    have hp₃ : p ≤ n^8/a := (Nat.le_div_iff_mul_le ha').mpr (by rw [mul_comm]; omega)
    exact mem_biUnion.mpr ⟨a,mem_Icc.mpr ⟨ha',ha₁⟩,mem_image.mpr
      ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₁.pos,hp₃⟩,hp₁,hpz,he.symm ▸ hq,he.symm ▸ hlz⟩,he⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun _ _ => card_image_le
end Mixed

/-! ## Supply -/

namespace Mixed
open Filter Finset MixedSieve OMA.S_mo_75480

private theorem two_step {k n : ℕ} (hk : 24 ≤ k) (hn : n = 2^k) :
    1000*k ≤ n := by
  rw [hn]
  clear hn
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem smooth_supply : SmoothSupply := by
  intro B G hg
  obtain ⟨t, ht, htB, htG, hgrowth, hprimes⟩ := ((eventually_ge_atTop 10000).and
    ((eventually_ge_atTop B).and ((eventually_ge_atTop (16*G)).and
      (enough_growth.and enough_primes)))).exists
  let k : ℕ := 2^t
  let n : ℕ := 2^k
  let z : ℕ := 2^(k/(1000*t))
  have htk : t ≤ k := t.lt_two_pow_self.le
  have hl : 2000*t ≤ k := by
    have hpow : t ≤ t^10 := Nat.le_self_pow (by decide) t
    change 10^18 * t^10 ≤ k at hgrowth
    omega
  have hz : z ≤ n := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hk : 10000 ≤ k := ht.trans htk
  have hn : 1000*k ≤ n := two_step (by omega) rfl
  refine smooth_of_card hg hk (htB.trans htk) (htG.trans htk) hn le_rfl hprimes ?_
  have hc := cover_pairs (n := n) (k := k) (by omega) (by omega) hz
  refine (Nat.mul_le_mul_left _ hc).trans (pair_sum (t := t) (by omega) rfl rfl hgrowth ?_)
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  exact numeric_pairs t k n a (n^8/a) (by omega) rfl rfl hl h₁ h₂

/-- The analytic input, for one number field and one level at a time,
is enough. The smooth shifted prime supply is proved internally. -/
theorem of_ideal_estimate (h : IdealEstimate) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  of_estimates h (parameters_of_smooth smooth_supply)

theorem of_coefficient_supply (h : CoefficientSupply) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  of_ideal_estimate (ideal_estimate h)

end Mixed

/-! ## IdealPartial -/

namespace MixedPartial
noncomputable section
open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem ideal_countable : Countable (Ideal (𝓞 K))⁰ := by
  let S (n : ℕ) := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.val ≤ n}
  have (n : ℕ) : Finite (S n) := Ideal.finite_setOfPred_absNorm_le₀ n
  let f (I : (Ideal (𝓞 K))⁰) : Σ n : ℕ, S n := ⟨Ideal.absNorm I.val, I, le_rfl⟩
  exact Function.Injective.countable (f := f) (fun _ _ he =>
    congrArg (fun z : Σ n : ℕ, S n => z.2.val) he)

def logNorm (I : (Ideal (𝓞 K))⁰) : ℝ := Real.log (Ideal.absNorm I.val : ℝ)

lemma logNorm_nonneg (I : (Ideal (𝓞 K))⁰) : 0 ≤ logNorm I :=
  Real.log_nonneg (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I)

private theorem logNorm_finite (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    {I : (Ideal (𝓞 K))⁰ | logNorm I < t}.Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le₀ ⌈Real.exp t⌉₊).subset ?_
  intro I hI
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  exact Nat.cast_le (α := ℝ) |>.mp (((Real.log_lt_iff_lt_exp hpos).mp hI).le.trans
    (Nat.le_ceil _))

/-- All nonzero integral ideals with norm strictly smaller than exp(t). -/
def idealsBelow (K : Type*) [Field K] [NumberField K] (t : ℝ) : Finset (Ideal (𝓞 K))⁰ :=
  (logNorm_finite K t).toFinset

theorem mem_idealsBelow {t : ℝ} {I : (Ideal (𝓞 K))⁰} :
    I ∈ idealsBelow K t ↔ logNorm I < t :=
  (logNorm_finite K t).mem_toFinset

def count (w : (Ideal (𝓞 K))⁰ → ℂ) (t : ℝ) : ℂ := ∑ I ∈ idealsBelow K t, w I

lemma count_hasSum (w : (Ideal (𝓞 K))⁰ → ℂ) (t : ℝ) :
    HasSum (fun I => if logNorm I < t then w I else 0) (count w t) := by
  have hs : ∀ I ∉ idealsBelow K t, (if logNorm I < t then w I else 0) = 0 :=
    fun I h => if_neg (mt mem_idealsBelow.mpr h)
  have he : count w t = ∑ I ∈ idealsBelow K t, (if logNorm I < t then w I else 0) :=
    Finset.sum_congr rfl fun I h => (if_pos (mem_idealsBelow.mp h)).symm
  rw [he]
  exact hasSum_sum_of_ne_finset_zero hs

lemma count_subsum {w : (Ideal (𝓞 K))⁰ → ℂ} (hw : ∀ I, ‖w I‖ ≤ 1)
    (S : Finset (Ideal (𝓞 K))⁰) (t : ℝ) :
    ‖∑ I ∈ S, (if logNorm I < t then w I else 0)‖ ≤ (idealsBelow K t).card := by
  rw [← Finset.sum_filter]
  have hsub : S.filter (fun I => logNorm I < t) ⊆ idealsBelow K t :=
    fun _ h => mem_idealsBelow.mpr (Finset.mem_filter.mp h).2
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hw i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- From a lattice error with a large prefactor obtain the smaller uniform
saving 1/U.  For degree n one may take ρ = 1/n, a = n log F and
U = 2 n² T with T at least log F. -/
theorem interpolate_count {D ρ a U t x : ℝ} (hD : 0 ≤ D) (hU : 1 ≤ U)
    (hr : 2 ≤ ρ*U) (ha : 2*a ≤ ρ*U) (hx : x ≤ D * Real.exp t)
    (hx' : U ≤ t → x ≤ D * Real.exp (a + (1-ρ)*t)) :
    x ≤ D * Real.exp 1 * Real.exp ((1-U⁻¹)*t) := by
  have hu : 0 < U := by linarith
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total t U with h | h
  · refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD)
    have hh : U⁻¹*t ≤ 1 := (inv_mul_le_iff₀ hu).mpr (by simpa using h)
    linarith
  · refine (hx' h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD)
    have hρ : 2 * U⁻¹ ≤ ρ := by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hu).mpr hr
    have hρ' : 0 ≤ ρ := by have := inv_pos.mpr hu; linarith
    nlinarith [mul_le_mul_of_nonneg_right hρ (by linarith : 0 ≤ t),
      mul_le_mul_of_nonneg_left h hρ']

/-- Equation (3.2) over actual ideals, conditional on the two lattice bounds. -/
theorem twisted_ideal {D ρ a U s : ℝ} (hD : 1 ≤ D) (hU : 1 ≤ U)
    (hr : 2 ≤ ρ*U) (ha : 2*a ≤ ρ*U) (hs : 1 < s) (hs' : s ≤ 2)
    {w : (Ideal (𝓞 K))⁰ → ℂ} (hw : ∀ I, ‖w I‖ ≤ 1)
    (hplain : ∀ t : ℝ, 0 < t → ((idealsBelow K t).card : ℝ) ≤ D * Real.exp t)
    (htwist : ∀ t : ℝ, U ≤ t → ‖count w t‖ ≤ D * Real.exp (a + (1-ρ)*t)) (j : ℕ) :
    ‖∑' I, w I * (kernel s j (logNorm I) : ℂ)‖ ≤ (3*(D*Real.exp 1)*U) ^ (j+1) := by
  let : Countable (Ideal (𝓞 K))⁰ := ideal_countable
  have hu : 0 < U := by linarith
  have hd : 1 ≤ D * Real.exp 1 := one_le_mul_of_one_le_of_one_le hD
    (Real.one_le_exp_iff.mpr zero_le_one)
  have hb (S : Finset (Ideal (𝓞 K))⁰) (t : ℝ) (ht : 0 < t) :=
    (count_subsum hw S t).trans (hplain t ht)
  have hc (t : ℝ) (ht : 0 < t) : ‖count w t‖ ≤ D * Real.exp t := by
    have e : (∑ I ∈ idealsBelow K t, (if logNorm I < t then w I else 0)) = count w t :=
      Finset.sum_congr rfl fun _ h => if_pos (mem_idealsBelow.mp h)
    exact e ▸ hb (idealsBelow K t) t ht
  simpa only [inv_inv] using twisted_bound hd hs hs' (inv_pos.mpr hu)
    ((inv_le_one₀ hu).mpr hU) (zero_le_one.trans hD) logNorm_nonneg
    (fun t _ => count_hasSum w t) hb
    (fun t ht => interpolate_count (zero_le_one.trans hD) hU hr ha (hc t ht) (htwist t)) j

/-- Equation (3.3) over actual ideals, assuming the ordinary lattice estimate. -/
theorem principal_ideal (K : Type*) [Field K] [NumberField K] {C b s : ℝ} {κ : ℂ}
    (hC : 1 ≤ C) (hs : 1 < s) (hs' : s ≤ 2) (hb : 0 < b) (hb' : b ≤ 1)
    (hA : ∀ t : ℝ, 0 < t →
      ‖((idealsBelow K t).card : ℂ) - κ * Real.exp t‖ ≤ C * Real.exp ((1-b)*t)) (j : ℕ) :
    ‖(∑' I : (Ideal (𝓞 K))⁰, (kernel s j (logNorm I) : ℂ)) -
      (κ * ((s-1 : ℝ) : ℂ)⁻¹ ^ (j+1) + (if j = 0 then κ else 0))‖ ≤ (3*C*b⁻¹) ^ (j+1) := by
  let : Countable (Ideal (𝓞 K))⁰ := ideal_countable
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hplain (t : ℝ) (ht : 0 < t) : ((idealsBelow K t).card : ℝ) ≤
      (C + ‖κ‖) * Real.exp t := by
    rw [add_mul, ← Complex.norm_natCast, ← Complex.norm_of_nonneg (Real.exp_pos t).le,
      ← norm_mul]
    have h := norm_sub_norm_le ((idealsBelow K t).card : ℂ) (κ * Real.exp t)
    rw [Complex.norm_of_nonneg (Real.exp_pos t).le]
    have h' := (hA t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show (1-b)*t ≤ t by nlinarith)) hC₀)
    exact (sub_le_iff_le_add.mp (h.trans h'))
  have hcount (t : ℝ) (_ : 0 < t) : HasSum
      (fun I : (Ideal (𝓞 K))⁰ => if logNorm I < t then (1 : ℂ) else 0)
      ((idealsBelow K t).card : ℂ) := by
    simpa [count] using count_hasSum (K := K) (fun _ => 1) t
  have hw (I : (Ideal (𝓞 K))⁰) : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  simpa only [one_mul] using principal_bound (w := fun _ => 1)
    (A := fun t => ((idealsBelow K t).card : ℂ)) hC hs hs' hb hb'
    (add_nonneg hC₀ (norm_nonneg κ)) logNorm_nonneg hcount
    (fun S t ht => (count_subsum (w := fun _ => 1) hw S t).trans (hplain t ht)) hA j


/-- The elementary O(u) estimate for all t > 0 follows already from
Mathlib's asymptotic count for nonzero ideals. -/
theorem plain_ideal (K : Type*) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ, 0 < t → ((idealsBelow K t).card : ℝ) ≤ D * Real.exp t := by
  let H := NumberField.dedekindZeta_residue K + 1
  have he := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).eventually_le_const (lt_add_one _)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 he
  refine ⟨max 1 H * max 1 M, one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro t ht
  let y := max (Real.exp t) M
  have hy : 0 < y := lt_of_lt_of_le (Real.exp_pos t) (le_max_left _ _)
  let S := {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm I.val : ℝ) ≤ y}
  have : Finite S := by
    refine (Ideal.finite_setOfPred_absNorm_le₀ ⌊y⌋₊).subset ?_
    exact fun I h => (Nat.le_floor_iff hy.le).mpr h
  let f : (idealsBelow K t) → S := fun I => ⟨I.val, by
    have hi := Nat.cast_pos (α := ℝ) |>.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.val)
    exact ((Real.log_lt_iff_lt_exp hi).mp (mem_idealsBelow.mp I.prop)).le.trans (le_max_left _ _)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun a : S => a.val) h)
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  have hhi : (Nat.card S : ℝ) / y ≤ H := hM y (le_max_right _ _)
  refine (Nat.cast_le.mpr hc).trans (((div_le_iff₀ hy).mp hhi).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul (le_max_right _ _) ?_ hy.le (zero_le_one.trans (le_max_left _ _))
  exact max_le (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
    ((le_max_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left _ _)) (Real.one_le_exp_iff.mpr ht.le)))

end
end MixedPartial

/-! ## CloseEstimate -/

namespace MixedPartial

open MeasureTheory Set

private theorem diff_zero (s t : ℝ) :
    diff s 0 t = s * Real.exp (-(s*t)) := by simp [diff, kernel]

private theorem diff_shift {s r t : ℝ} (hr : 1 < r) (hrs : r ≤ s) (ht : 0 ≤ t) :
    |diff s 0 t - diff r 0 t| ≤
      (s-r)*(1 + r*t) * Real.exp (-(r*t)) := by
  have hsr : 0 ≤ s-r := sub_nonneg.mpr hrs
  have h₁ : Real.exp (-(s*t)) ≤ Real.exp (-(r*t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h₂ : Real.exp (-(r*t)) - Real.exp (-(s*t)) ≤
      ((s-r)*t) * Real.exp (-(r*t)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((s-r)*t)))
      (Real.exp_pos (-(r*t))).le
    rw [← Real.exp_add, show -((s-r)*t) + -(r*t) = -(s*t) by ring] at h
    linarith
  rw [diff_zero, diff_zero, show s * Real.exp (-(s*t)) - r * Real.exp (-(r*t)) =
      (s-r)*Real.exp (-(s*t)) - r*(Real.exp (-(r*t)) - Real.exp (-(s*t))) by ring]
  have hr' : 0 ≤ r := by linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hsr (Real.exp_pos _).le),
    abs_of_nonneg (mul_nonneg hr' (sub_nonneg.mpr h₁))]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hsr)
    (mul_le_mul_of_nonneg_left h₂ hr')).trans_eq (by ring)

private lemma ker_int {b : ℝ} (hb : 0 < b) (j : ℕ) :
    IntegrableOn (kernel b j) (Ioi 0) := by
  by_contra h
  have he := kernel_integral hb j
  rw [integral_undef h] at he
  exact (ne_of_lt (show 0 < b⁻¹ ^ (j+1) by positivity)) he

/-- The shift estimate (4.1) by differencing partial summation integrals,
with no complex differentiation. -/
theorem close {ι : Type*} [Countable ι] {l : ι → ℝ} {w : ι → ℂ} {A : ℝ → ℂ}
    {D C b s r : ℝ} (hr : 1 < r) (hrs : r ≤ s) (hs : s ≤ 2)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hb : 0 < b) (hb' : b ≤ 1) (hl : ∀ i, 0 ≤ l i)
    (hcount : ∀ t : ℝ, 0 < t → HasSum (fun i => if l i < t then w i else 0) (A t))
    (hsub : ∀ U : Finset ι, ∀ t : ℝ, 0 < t →
      ‖∑ i ∈ U, (if l i < t then w i else 0)‖ ≤ D * Real.exp t)
    (hA : ∀ t : ℝ, 0 < t → ‖A t‖ ≤ C * Real.exp ((1-b)*t)) :
    ‖(∑' i, w i * (kernel s 0 (l i) : ℂ)) -
      (∑' i, w i * (kernel r 0 (l i) : ℂ))‖ ≤ (s-r)*C*(3*b⁻¹^2) := by
  obtain ⟨hs₁, hs₂⟩ := partial_summation (hr.trans_le hrs) hD hl hcount hsub 0
  obtain ⟨hr₁, hr₂⟩ := partial_summation hr hD hl hcount hsub 0
  rw [hs₁.tsum_eq, hr₁.tsum_eq, ← integral_sub hs₂ hr₂]
  have hsr := sub_nonneg.mpr hrs
  have hrr : 0 ≤ r := by linarith
  have hm : IntegrableOn (fun t => (s-r)*C * (kernel b 0 t + r*kernel b 1 t)) (Ioi 0) :=
    ((ker_int hb 0).add ((ker_int hb 1).const_mul r)).const_mul _
  refine (norm_integral_le_of_norm_le hm ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hA t ht) (diff_shift hr hrs ht'.le) (abs_nonneg _) (by positivity)).trans ?_
    simp only [kernel, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      div_one, one_mul]
    rw [show C * Real.exp ((1-b)*t) * ((s-r) * (1+r*t) * Real.exp (-(r*t))) =
          (s-r)*C * (1+r*t) * Real.exp ((1-b)*t + -(r*t)) by rw [Real.exp_add]; ring]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show (1-b)*t + -(r*t) ≤ -(b*t) by nlinarith)) (by positivity)).trans_eq ?_
    ring
  · rw [integral_const_mul, integral_add (ker_int hb 0) ((ker_int hb 1).const_mul r),
      integral_const_mul, kernel_integral hb, kernel_integral hb]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := (one_le_inv₀ hb).mpr hb'
    simp only [zero_add, pow_one, show (1:ℕ) + 1 = 2 from rfl]
    linarith [mul_le_mul_of_nonneg_right (hrs.trans hs) (sq_nonneg b⁻¹),
      le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)]

end MixedPartial

/-! ## IdealMoments -/

/-!
# Log moments of the ideal series

Absolute convergence at every real s > 1 and the divisor identity for the
ideal von Mangoldt function give the exact coefficient recurrence.
-/

namespace MixedTaylor
noncomputable section
open NumberField MixedExceptional.IdealSeries MixedPartial
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

def logNI (I : (Ideal (𝓞 K))⁰) : ℝ := Real.log (Ideal.absNorm I.val : ℝ)

theorem logNI_nonneg (I : (Ideal (𝓞 K))⁰) : 0 ≤ logNI I := by
  apply Real.log_nonneg
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I

private theorem weight_nonneg (s : ℝ) (I : (Ideal (𝓞 K))⁰) : 0 ≤ weight K s I :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem scalar_bound {x s b : ℝ} (hx : 1 ≤ x) (hb : 0 < b) (j : ℕ) :
    x ^ (-s) * (Real.log x)^j ≤
      ((j.factorial : ℝ) / b^j) * x ^ (-(s - b)) := by
  have hxp : 0 < x := by linarith
  have hf : (0:ℝ) < (j.factorial : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hb.le (Real.log_nonneg hx)) j
  rw [mul_pow, mul_comm b (Real.log x), ← Real.rpow_def_of_pos hxp] at h
  have h' := (div_le_iff₀ hf).mp h
  rw [show -(s-b) = -s + b by ring, Real.rpow_add hxp]
  calc
    _ ≤ x ^ (-s) * ((x ^ b * (j.factorial : ℝ)) / b^j) := by
      refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr ?_) (by positivity)
      exact (mul_comm _ _).trans_le h'
    _ = _ := by ring

/-- Any fixed number of log factors can be absorbed in an arbitrarily
small decrease of the exponent. -/
theorem weight_log_summable (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s)
    (j : ℕ) : Summable (fun I : (Ideal (𝓞 K))⁰ => weight K s I * logNI I ^ j) := by
  let b := (s-1)/2
  have hb : 0 < b := by unfold b; linarith
  have ht : 1 < s-b := by unfold b; linarith
  refine ((weight_summable K ht).mul_left ((j.factorial : ℝ) / b^j)).of_norm_bounded ?_
  intro I
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg s I)
    (pow_nonneg (logNI_nonneg I) _))]
  apply scalar_bound _ hb
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I

def idealCoeff (w : (Ideal (𝓞 K))⁰ → ℂ) (j : ℕ) : ℂ :=
  ∑' I, w I * (idealLog I ^ j / (j.factorial : ℂ))

def idealMangoldtCoeff (w : (Ideal (𝓞 K))⁰ → ℂ) (j : ℕ) : ℂ :=
  ∑' I, (w I * idealMangoldt I) * (idealLog I ^ j / (j.factorial : ℂ))

theorem idealCoeff_zero (w : (Ideal (𝓞 K))⁰ → ℂ) :
    idealCoeff w 0 = ∑' I, w I := by simp [idealCoeff]

/-- The same coefficient in the real kernel notation of partial summation. -/
theorem idealCoeff_kernel (f : (Ideal (𝓞 K))⁰ → ℂ) (s : ℝ) (j : ℕ) :
    idealCoeff (fun I => f I * (weight K s I : ℂ)) j =
      ∑' I, f I * (kernel s j (logNI I) : ℂ) := by
  refine tsum_congr fun I => ?_
  have hx : 0 < (Ideal.absNorm I.val : ℝ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  have he : weight K s I = Real.exp (-(s * logNI I)) := by
    change (Ideal.absNorm I.val : ℝ) ^ (-s) = _
    rw [Real.rpow_def_of_pos hx, mul_neg, mul_comm]
    rfl
  change f I * (weight K s I : ℂ) * ((logNI I : ℂ) ^ j / (j.factorial : ℂ)) = _
  rw [he, kernel]
  push_cast
  ring

variable {s : ℝ} {w : (Ideal (𝓞 K))⁰ → ℂ}

/-- Absolute convergence of the divided moments under a norm bound. -/
theorem idealCoeff_hasSum (hs : 1 < s) (hw : ∀ I, ‖w I‖ ≤ weight K s I) (j : ℕ) :
    HasSum (fun I => w I * (idealLog I ^ j / (j.factorial : ℂ))) (idealCoeff w j) := by
  apply Summable.hasSum
  refine ((weight_log_summable K hs j).div_const (j.factorial : ℝ)).of_norm_bounded ?_
  intro I
  have he : ‖idealLog I‖ = logNI I := Complex.norm_of_nonneg (logNI_nonneg I)
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hw I) (pow_nonneg (logNI_nonneg I) _)) (by positivity)

theorem idealMangoldtCoeff_hasSum (hs : 1 < s) (hw : ∀ I, ‖w I‖ ≤ weight K s I)
    (hm : ∀ I : (Ideal (𝓞 K))⁰, ‖idealMangoldt I‖ ≤ logNI I) (j : ℕ) :
    HasSum (fun I => (w I * idealMangoldt I) * (idealLog I ^ j / (j.factorial : ℂ)))
      (idealMangoldtCoeff w j) := by
  apply Summable.hasSum
  refine ((weight_log_summable K hs (j+1)).div_const (j.factorial : ℝ)).of_norm_bounded ?_
  intro I
  have he : ‖idealLog I‖ = logNI I := Complex.norm_of_nonneg (logNI_nonneg I)
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, he, ← mul_div_assoc,
    pow_succ' (logNI I), ← mul_assoc (weight K s I)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (hw I) (hm I) (norm_nonneg _) (weight_nonneg s I))
      (pow_nonneg (logNI_nonneg I) _)) (by positivity)

/-- The von Mangoldt recurrence holds for any dominated multiplicative
twist, including the unrestricted series. -/
theorem ideal_recurrence (hs : 1 < s) (hw : ∀ I, ‖w I‖ ≤ weight K s I)
    (hmul : ∀ I J, w (I*J) = w I * w J) :
    Recurrence (idealCoeff w) (idealMangoldtCoeff w) :=
  recurrence_of_divisor_sum hmul idealLog_mul idealMangoldt_sum
    (idealCoeff_hasSum hs hw) (idealMangoldtCoeff_hasSum hs hw norm_idealMangoldt_le)

def twist (K : Type*) [Field K] [NumberField K] {F : ℕ}
    (χ : DirichletCharacter ℂ F) (s : ℝ) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  χ (normMod K F I) * (weight K s I : ℂ)

theorem twist_bound {F : ℕ} (χ : DirichletCharacter ℂ F) (s : ℝ) (I : (Ideal (𝓞 K))⁰) :
    ‖twist K χ s I‖ ≤ weight K s I := by
  rw [twist, norm_mul, Complex.norm_of_nonneg (weight_nonneg s I)]
  exact mul_le_of_le_one_left (weight_nonneg s I) (χ.norm_le_one _)

/-- The twisted coefficient sequences obey the recurrence of Section 3. -/
theorem twisted_recurrence (K : Type*) [Field K] [NumberField K] {F : ℕ}
    (χ : DirichletCharacter ℂ F) (hs : 1 < s) :
    Recurrence (idealCoeff (twist K χ s)) (idealMangoldtCoeff (twist K χ s)) := by
  refine ideal_recurrence hs (twist_bound χ s) ?_
  intro I J
  simp only [twist, map_mul, Complex.ofReal_mul]
  ring

theorem untwisted_recurrence (K : Type*) [Field K] [NumberField K] (hs : 1 < s) :
    Recurrence (idealCoeff (fun I => (weight K s I : ℂ)))
      (idealMangoldtCoeff (fun I => (weight K s I : ℂ))) := by
  refine ideal_recurrence hs ?_ ?_
  · intro I
    exact (Complex.norm_of_nonneg (weight_nonneg s I)).le
  · intro I J
    rw [map_mul, Complex.ofReal_mul]

/-- The same degree-zero values give the Euler logarithm identities used
to rule out all but one exceptional character. -/
def idealEulerData (K : Type*) [Field K] [NumberField K] (F : ℕ) (hs : 1 < s) :
    MixedExceptional.EulerData F
      (IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ)
      ‖idealCoeff (fun I => (weight K s I : ℂ)) 0‖
      (fun χ => idealCoeff (twist K χ s) 0) := by
  simp only [idealCoeff_zero]
  exact convergentData K F s hs

end
end MixedTaylor

/-! ## IdealResidue -/

/-! Transfer the norm-character sum to the residue classes of an ideal. -/

namespace MixedNorm

open NumberField Module
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] (J : Ideal (𝓞 K)) (m : ℕ)

/-- Additive classes of the ideal J modulo mJ. -/
abbrev IdealResidue := J ⧸ ((m : ℤ) • (⊤ : Submodule ℤ J))

noncomputable def reduceIdeal : J →ₗ[ℤ] Residue (𝓞 K) m :=
  (Ideal.Quotient.mk _).toIntAlgHom.toLinearMap.comp (J.subtype.restrictScalars ℤ)

omit [NumberField K] in
@[simp] theorem reduceIdeal_apply (x : J) :
    reduceIdeal J m x = Ideal.Quotient.mk _ (x : 𝓞 K) := rfl

private theorem bezout_ideal (h : (Ideal.absNorm J).Coprime m) :
    ∃ c d : 𝓞 K, c ∈ J ∧ c + d * m = 1 := by
  obtain ⟨u,v,huv⟩ := h.isCoprime
  refine ⟨(u : 𝓞 K) * J.absNorm, v, J.mul_mem_left _ (Ideal.absNorm_mem J), ?_⟩
  exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) huv

theorem reduceIdeal_surjective (h : (Ideal.absNorm J).Coprime m) :
    Function.Surjective (reduceIdeal J m) := by
  obtain ⟨c, d, hc, he⟩ := bezout_ideal J m h
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨⟨a * c, J.mul_mem_left a hc⟩, ?_⟩
  rw [reduceIdeal_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨-a * d, by dsimp; linear_combination a * he⟩

theorem reduceIdeal_ker (h : (Ideal.absNorm J).Coprime m) :
    LinearMap.ker (reduceIdeal J m) = (m : ℤ) • (⊤ : Submodule ℤ J) := by
  obtain ⟨c, d, hc, he⟩ := bezout_ideal J m h
  ext x
  rw [LinearMap.mem_ker, reduceIdeal_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy⟩
    have hyJ : y ∈ J := by
      have hde : y = y * c + d * (x : 𝓞 K) := by
        rw [hy]
        linear_combination -y * he
      rw [hde]
      exact J.add_mem (J.mul_mem_left _ hc) (J.mul_mem_left _ x.property)
    refine ⟨⟨y, hyJ⟩, Submodule.mem_top, Subtype.ext ?_⟩
    change (m : ℤ) • y = (x : 𝓞 K)
    rw [zsmul_eq_mul, Int.cast_natCast, hy]
  · rintro ⟨y, _, rfl⟩
    refine ⟨y, ?_⟩
    change (m : ℤ) • (y : 𝓞 K) = _
    rw [zsmul_eq_mul, Int.cast_natCast]

/-- Inclusion gives an additive isomorphism from J/mJ to the full residue ring. -/
noncomputable def idealResidueEquiv (h : (Ideal.absNorm J).Coprime m) :
    IdealResidue J m ≃ₗ[ℤ] Residue (𝓞 K) m :=
  (Submodule.quotEquivOfEq _ _ (reduceIdeal_ker J m h).symm).trans
    ((reduceIdeal J m).quotKerEquivOfSurjective (reduceIdeal_surjective J m h))

@[simp] theorem idealResidueEquiv_mk (h : (Ideal.absNorm J).Coprime m) (x : J) :
    idealResidueEquiv J m h (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk _ (x : 𝓞 K) := rfl

theorem card_idealResidue (h : (Ideal.absNorm J).Coprime m) :
    Nat.card (IdealResidue J m) = m ^ finrank ℚ K := by
  rw [Nat.card_congr (idealResidueEquiv J m h).toEquiv]
  change Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) = _
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

theorem idealResidue_finite (h : (Ideal.absNorm J).Coprime m) [NeZero m] :
    Finite (IdealResidue J m) := by
  have := residue_finite (𝓞 K) m
  exact Finite.of_injective _ (idealResidueEquiv J m h).injective

/-- The norm of a residue class of J, using the inclusion map. -/
noncomputable def idealNorm (h : (Ideal.absNorm J).Coprime m)
    (x : IdealResidue J m) : ZMod m := residueNorm (𝓞 K) m (idealResidueEquiv J m h x)

@[simp] theorem idealNorm_mk (h : (Ideal.absNorm J).Coprime m) (x : J) :
    idealNorm J m h (Submodule.Quotient.mk x) = (Algebra.norm ℤ (x : 𝓞 K) : ZMod m) := by
  rw [idealNorm, idealResidueEquiv_mk, residueNorm_mk]

theorem sum_char_idealNorm (s : Finset ℕ) (hs : Good K s)
    (hJ : (Ideal.absNorm J).Coprime (∏ q ∈ s, q ^ 2))
    [Fintype (IdealResidue J (∏ q ∈ s, q ^ 2))]
    {χ : DirichletCharacter ℂ (∏ q ∈ s, q ^ 2)} (hχ : χ ≠ 1) :
    ∑ x : IdealResidue J (∏ q ∈ s, q ^ 2), χ (idealNorm J _ hJ x) = 0 := by
  let e := (idealResidueEquiv J _ hJ).toEquiv
  let := Fintype.ofEquiv _ e
  refine Eq.trans ?_ (sum_char_norm K s hs hχ)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end MixedNorm

/-! ## HigherError -/

/-! A uniform overcount of prime ideal powers of nonprime norm. -/

namespace MixedTaylor

open NumberField Finset
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K]

private theorem above_embedding (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    Nonempty (((Ideal.span {(p.val : ℤ)}).primesOver (𝓞 K)) ↪
      Fin (Module.finrank ℤ (𝓞 K))) := by
  let A := Ideal.span {(p.val : ℤ)}
  have hp : (p.val : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have : A.IsPrime := (Ideal.span_singleton_prime hp).mpr (Nat.prime_iff_prime_int.mp p.property)
  have : A.IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    (by rw [Ne, show A = Ideal.span {(p.val : ℤ)} from rfl, Ideal.span_singleton_eq_bot]; exact hp)
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  change Fintype.card (A.primesOver (𝓞 K)) ≤ _
  rw [← Ideal.sum_ramification_inertia_eq_finrank A (𝓞 K)]
  calc
    _ = ∑ _q : A.primesOver (𝓞 K), 1 := by simp
    _ ≤ _ := sum_le_sum fun q _ => Nat.mul_pos (q.val.ramificationIdx_pos ℤ)
      (q.val.inertiaDeg_pos ℤ)

/-- Index the nonprime norm terms on the von Mangoldt support by the
rational prime, the exponent of its norm minus two, and one of at most
the field degree many primes above that rational prime. -/
theorem higher_encoding (K : Type*) [Field K] [NumberField K] :
    ∃ f : {I : (Ideal (𝓞 K))⁰ // ¬ (Ideal.absNorm I.val).Prime ∧ idealMangoldt I ≠ 0} ↪
        Nat.Primes × ℕ × Fin (Module.finrank ℤ (𝓞 K)),
      ∀ I, Ideal.absNorm I.val.val = (f I).1.val ^ ((f I).2.1 + 2) := by
  let X := {I : (Ideal (𝓞 K))⁰ // ¬ (Ideal.absNorm I.val).Prime ∧ idealMangoldt I ≠ 0}
  let Y := fun p : Nat.Primes => ↥((Ideal.span {(p.val : ℤ)}).primesOver (𝓞 K))
  have rep (I : X) : ∃ (p : Nat.Primes) (j : ℕ) (P : Y p) (a : ℕ),
      I.val.val = P.val ^ (a + 1) ∧ Ideal.absNorm I.val.val = p.val ^ (j + 2) := by
    obtain ⟨P, hp, a, ha⟩ := prime_power_of_idealMangoldt_ne_zero I.property.2
    have hP := Ideal.isPrime_of_prime hp
    have : P.IsMaximal := hP.isMaximal hp.ne_zero
    let p : Nat.Primes := ⟨Ideal.absNorm (P.under ℤ), Nat.absNorm_under_prime P⟩
    let Q : Y p := ⟨P, hP, ⟨Int.ideal_span_absNorm_eq_self (P.under ℤ)⟩⟩
    have hn : p.val ^ (P.inertiaDeg ℤ * (a + 1)) = Ideal.absNorm I.val.val := by
      rw [ha, map_pow, pow_mul]
      exact congrArg (fun n : ℕ => n ^ (a + 1)) (Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P)
    have hpos := Nat.mul_pos (P.inertiaDeg_pos ℤ) (Nat.succ_pos a)
    have hne : P.inertiaDeg ℤ * (a + 1) ≠ 1 := by
      intro he
      rw [he, pow_one] at hn
      exact I.property.1 (hn ▸ p.property)
    refine ⟨p, P.inertiaDeg ℤ * (a + 1) - 2, Q, a, ha, ?_⟩
    have hge : 2 ≤ P.inertiaDeg ℤ * (a + 1) := Nat.lt_of_le_of_ne hpos (Ne.symm hne)
    rw [Nat.sub_add_cancel hge]
    exact hn.symm
  choose p j Q a hQ hN using rep
  let T := fun p : Nat.Primes => (above_embedding K p).some
  let f := fun I : X => (p I, j I, T (p I) (Q I))
  refine ⟨⟨f, ?_⟩, hN⟩
  intro I J he
  have eqprime : ∀ (u v : Nat.Primes) (A : Y u) (B : Y v),
      u = v → T u A = T v B → A.val = B.val := by
    intro u v A B h
    subst v
    exact fun h => congrArg Subtype.val ((T u).injective h)
  have hp := congrArg Prod.fst he
  have hq := congrArg (fun z => z.2.2) he
  have heq := eqprime (p I) (p J) (Q I) (Q J) hp hq
  have hn : Ideal.absNorm I.val.val = Ideal.absNorm J.val.val := by
    rw [hN, hN]
    exact congrArg (fun z : Nat.Primes × ℕ × Fin (Module.finrank ℤ (𝓞 K)) =>
      z.1.val ^ (z.2.1 + 2)) he
  have hlt : 1 < Ideal.absNorm (Q J).val := by
    have hneq := (Q J).property.1.ne_top
    have hpos : 0 < Ideal.absNorm (Q J).val := by
      have h := Ideal.absNorm_pos_of_nonZeroDivisors J.val
      rw [hQ, map_pow] at h
      exact Nat.pos_of_ne_zero (fun he => by rw [he, zero_pow (Nat.succ_ne_zero _)] at h; omega)
    exact lt_of_le_of_ne hpos (Ne.symm (mt Ideal.absNorm_eq_one_iff.mp hneq))
  apply Subtype.ext
  apply Subtype.ext
  rw [hQ, hQ, heq]
  rw [hQ, hQ, heq, map_pow, map_pow] at hn
  exact congrArg (fun n : ℕ => (Q J).val ^ n) ((pow_right_strictMono₀ hlt).injective hn)

end MixedTaylor

/-!
# The contribution of higher powers and primes of higher residue degree
-/

namespace MixedTaylor

open NumberField
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K]

/-- The weight left after extracting a uniform factor N(I)^(-1/4)
on the truncated window. -/
noncomputable def higherTerm (I : (Ideal (𝓞 K))⁰) : ℝ :=
  if (Ideal.absNorm I.val).Prime then 0 else
    ‖idealMangoldt I‖ / (Ideal.absNorm I.val : ℝ) ^ (3/4 : ℝ)

theorem higherTerm_nonneg (I : (Ideal (𝓞 K))⁰) : 0 ≤ higherTerm I := by
  unfold higherTerm
  split <;> positivity

private theorem higherTerm_le (I : (Ideal (𝓞 K))⁰) (p : Nat.Primes) (j : ℕ)
    (hI : Ideal.absNorm I.val = p.val ^ (j + 2)) :
    higherTerm I ≤ 8 * ((1 / (p.val : ℝ) ^ (5/4 : ℝ)) *
      ((1 / (2 : ℝ) ^ (5/8 : ℝ)) ^ j * 1)) := by
  unfold higherTerm
  split
  · positivity
  let u := (Ideal.absNorm I.val : ℝ)
  have hu : 0 < u := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hp₀ : 0 < (p.val : ℝ) := by linarith
  have hlog : ‖idealMangoldt I‖ ≤ u ^ (1/8 : ℝ) / (1/8 : ℝ) :=
    (norm_idealMangoldt_le I).trans (Real.log_le_rpow_div hu.le (by norm_num))
  have hpow : u ^ (5/8 : ℝ) = (p.val : ℝ) ^ (5/4 : ℝ) * ((p.val : ℝ) ^ (5/8 : ℝ)) ^ j := by
    dsimp [u]
    rw [hI, Nat.cast_pow, ← Real.rpow_natCast_mul hp₀.le, ← Real.rpow_mul_natCast hp₀.le,
      ← Real.rpow_add hp₀]
    push_cast
    ring_nf
  calc
    _ ≤ (u ^ (1/8 : ℝ) / (1/8 : ℝ)) / u ^ (3/4 : ℝ) :=
      div_le_div_of_nonneg_right hlog (by positivity)
    _ = 8 / u ^ (5/8 : ℝ) := by
      rw [show (3/4 : ℝ) = 1/8 + 5/8 by norm_num, Real.rpow_add hu]
      field_simp
    _ ≤ 8 / ((p.val : ℝ) ^ (5/4 : ℝ) * ((2 : ℝ) ^ (5/8 : ℝ)) ^ j) := by
      rw [hpow]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ (5/8 : ℝ))
          (Real.rpow_le_rpow (by norm_num) hp (by norm_num)) j) (by positivity))
    _ = _ := by rw [div_pow, one_pow]; ring

private theorem summable_majorant (d : ℕ) :
    Summable fun z : Nat.Primes × ℕ × Fin d =>
      8 * ((1 / (z.1.val : ℝ) ^ (5/4 : ℝ)) *
        ((1 / (2 : ℝ) ^ (5/8 : ℝ)) ^ z.2.1 * 1)) := by
  have hp : Summable (fun p : Nat.Primes => 1 / (p.val : ℝ) ^ (5/4 : ℝ)) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5/4)).comp_injective
      Nat.Primes.coe_nat_injective
  have hg : Summable (fun j : ℕ => (1 / (2 : ℝ) ^ (5/8 : ℝ)) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (by
      rw [div_lt_one (by positivity)]
      exact Real.one_lt_rpow (by norm_num) (by norm_num))
  have hf : Summable (fun _ : Fin d => (1 : ℝ)) := (hasSum_fintype _).summable
  exact (hp.mul_of_nonneg
    (hg.mul_of_nonneg hf (by intro j; change 0 ≤ (1 / (2 : ℝ) ^ (5/8 : ℝ)) ^ j; positivity)
      (fun _ => zero_le_one))
    (by intro p; change 0 ≤ 1 / (p.val : ℝ) ^ (5/4 : ℝ); positivity)
    (by intro z; change 0 ≤ (1 / (2 : ℝ) ^ (5/8 : ℝ)) ^ z.1 * 1; positivity)).mul_left 8

private theorem lower_window (R : ℕ) (hR : 0 < R) (I : (Ideal (𝓞 K))⁰)
    (hI : (R : ℝ)/2 ≤ Real.log (Ideal.absNorm I.val) / R)
    (hn : ¬(Ideal.absNorm I.val).Prime) :
    ‖idealMangoldt I‖ / (Ideal.absNorm I.val : ℝ) ≤
      Real.exp (-((R:ℝ)^2)/8) * higherTerm I := by
  let u := (Ideal.absNorm I.val : ℝ)
  have hu : 0 < u := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hl : (R : ℝ)/2 * R ≤ Real.log u := (le_div_iff₀ (Nat.cast_pos.mpr hR)).mp hI
  have he : (u ^ (1/4 : ℝ))⁻¹ ≤ Real.exp (-((R:ℝ)^2)/8) := by
    rw [Real.rpow_def_of_pos hu, ← Real.exp_neg, Real.exp_le_exp]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right he (higherTerm_nonneg I))
  rw [higherTerm, if_neg hn]
  change ‖idealMangoldt I‖ / u ≤ (u ^ (1/4 : ℝ))⁻¹ * (‖idealMangoldt I‖ / u ^ (3/4 : ℝ))
  have hr : u ^ (1/4 : ℝ) * u ^ (3/4 : ℝ) = u := by
    rw [← Real.rpow_add hu, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  apply le_of_eq
  conv_lhs => rw [← hr]
  ring

theorem higherTerm_summable (K : Type*) [Field K] [NumberField K] :
    Summable (higherTerm (K := K)) := by
  let X := {I : (Ideal (𝓞 K))⁰ // ¬ (Ideal.absNorm I.val).Prime ∧ idealMangoldt I ≠ 0}
  obtain ⟨f, hf⟩ := higher_encoding K
  have hv : Function.Injective (fun I : X => I.val) := fun _ _ => Subtype.ext
  have hz : ∀ I ∉ Set.range (fun I : X => I.val), higherTerm I = 0 := by
    intro I hn
    unfold higherTerm
    split
    · rfl
    next h =>
      have he : idealMangoldt I = 0 := by
        by_contra hne
        exact hn ⟨⟨I, h, hne⟩, rfl⟩
      rw [he, norm_zero, zero_div]
  apply (hv.summable_iff hz).mp
  exact Summable.of_nonneg_of_le (fun I => higherTerm_nonneg I.val)
    (fun I => higherTerm_le I.val (f I).1 (f I).2.1 (hf I))
    ((summable_majorant _).comp_injective f.injective)

/-- For an ideal with nonprime norm in the truncated range, the
von Mangoldt term divided by its norm admits a summable majorant of
total weight at most a field-dependent constant times exp(-R²/8). -/
theorem higher_majorant (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 0 < R →
      ∃ h : (Ideal (𝓞 K))⁰ → ℝ,
        (∀ I, 0 ≤ h I) ∧ HasSum h (Real.exp (-((R:ℝ)^2)/8) * C) ∧
        ∀ I, (R:ℝ)/2 ≤ Real.log (Ideal.absNorm I.val) / R →
          ¬(Ideal.absNorm I.val).Prime →
          ‖idealMangoldt I‖ / (Ideal.absNorm I.val : ℝ) ≤ h I := by
  refine ⟨∑' I : (Ideal (𝓞 K))⁰, higherTerm I, tsum_nonneg higherTerm_nonneg, ?_⟩
  intro R hR
  exact ⟨fun I => Real.exp (-((R:ℝ)^2)/8) * higherTerm I,
    fun I => mul_nonneg (Real.exp_pos _).le (higherTerm_nonneg I),
    (higherTerm_summable K).hasSum.mul_left _, lower_window R hR⟩

end MixedTaylor

/-! ## Growth -/

namespace Mixed

open Filter Real

/-- Any fixed power of log R is eventually at most R times an
arbitrarily small positive constant. -/
private theorem log_power_bound (m : ℕ) (C : ℝ) :
    ∀ᶠ R : ℕ in atTop, C * (log R) ^ m ≤ R := by
  have hlog : Tendsto (fun R : ℕ => log R) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hlog).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with R h hR
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  change C * ((log R) ^ m * exp (-log R)) < 1 at h
  rw [Real.exp_neg, Real.exp_log hr, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ hr, one_mul] at h
  exact h.le

/-- The logarithmic scale simultaneously satisfies the numerical
hypotheses for the coefficient recurrence and the prime interval. -/
theorem growth (C : ℝ) (hC : 2 ≤ C) :
    ∀ᶠ R : ℕ in atTop,
      let T := (Real.log R) ^ 9
      C ^ 3 < T ∧ T ^ 12 ≤ (R : ℝ) ∧
      2 * (R : ℝ)⁻¹ * (8 * (T ^ 11) ^ 3) ^ 2 ≤ 1 ∧
      C * (Real.log R) ^ 8 ≤ T ∧
      Real.exp ((Real.log R) ^ 8) < Real.exp ((R : ℝ) ^ 2 / 2) := by
  have hlog : Tendsto (fun R : ℕ => log R) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_gt_atTop (C ^ 3), hlog.eventually_ge_atTop C,
    log_power_bound (9 * 12) 1, log_power_bound (9 * 11 * 3 * 2) 128,
    log_power_bound 8 16, eventually_ge_atTop 2] with R hC3 hC' h12 h66 h8 hR
  have hr : 2 ≤ (R : ℝ) := by exact_mod_cast hR
  have hr0 : 0 < (R : ℝ) := by linarith
  have hl : 1 ≤ log R := one_le_two.trans (hC.trans hC')
  intro T
  refine ⟨?_, ?_, ?_, ?_, Real.exp_lt_exp.mpr ?_⟩
  · exact lt_of_lt_of_le hC3 (by
      simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ 9))
  · unfold T
    rw [← pow_mul]
    rwa [one_mul] at h12
  · have hpow : ((T ^ 11) ^ 3) ^ 2 = log R ^ (9 * 11 * 3 * 2) := by
      unfold T
      rw [← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_pow, hpow]
    calc
      _ = 128 * log R ^ (9 * 11 * 3 * 2) / R := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_iff₀ hr0).mpr (by rwa [one_mul])
  · unfold T
    rw [pow_succ' (log R) 8]
    exact mul_le_mul_of_nonneg_right hC' (by positivity)
  · nlinarith

private theorem geometric_decay (R : ℕ) {x : ℝ} (hx : 0 < x)
    (hl : log x ≤ -(1 / 8)) : x ^ R ≤ exp (-(R : ℝ) / 8) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg R)]

/-- The two tails and the higher-power and coefficient errors together
fit the uniform error allowance for all the auxiliary moduli. -/
theorem tail_growth (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ R : ℕ in atTop,
      let r : ℝ := R
      (Real.exp (1 / 2) / 2) ^ R * (5 * r) + (2 * Real.exp (-1)) ^ R * (5 * r) +
        Real.exp (-(r ^ 2) / 8) * D + (1 / 2 : ℝ) ^ R ≤
        r / Real.exp ((Real.log R) ^ 8) / 6 := by
  have hnat : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually_ge_atTop D, hnat.eventually_ge_atTop 1200,
    log_power_bound 8 16] with R hd hR h8
  intro r
  change D ≤ r at hd
  change 1200 ≤ r at hR
  change 16 * (log r) ^ 8 ≤ r at h8
  have hr : 1 ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  let A := exp (-r / 8)
  have ha : 0 ≤ A := (Real.exp_pos _).le
  have h1 : (exp (1 / 2) / 2) ^ R ≤ A := geometric_decay R (by positivity) (by
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
    linarith [Real.log_two_gt_d9])
  have h2 : (2 * exp (-1)) ^ R ≤ A := geometric_decay R (by positivity) (by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith [Real.log_two_lt_d9])
  have h3 : exp (-(r ^ 2) / 8) ≤ A :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h4 : (1 / 2 : ℝ) ^ R ≤ A := geometric_decay R (by positivity) (by
    rw [Real.log_div (by positivity) (by positivity), Real.log_one]
    linarith [Real.log_two_gt_d9])
  have hscaled : A * exp (log r ^ 8) * 72 ≤ 1 := by
    have h72 : 72 ≤ exp (r / 16) := by linarith [Real.add_one_le_exp (r / 16)]
    calc
      _ ≤ A * exp (log r ^ 8) * exp (r / 16) :=
        mul_le_mul_of_nonneg_left h72 (by positivity)
      _ = exp (-r / 8 + log r ^ 8 + r / 16) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_zero
  calc
    _ ≤ A * (5 * r) + A * (5 * r) + A * r + A * r := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_le_mul_of_nonneg_right h2 (by positivity))) (mul_le_mul h3 hd hD ha))
        (h4.trans (le_mul_of_one_le_right ha hr))
    _ = A * (12 * r) := by ring
    _ ≤ _ := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6), le_div_iff₀ (Real.exp_pos _)]
      change A * (12 * r) * 6 * exp (log r ^ 8) ≤ r
      linarith only [mul_le_mul_of_nonneg_right hscaled hr0]

end Mixed

/-! ## WeightTruncation -/

/-!
# Truncating the weighted von Mangoldt sum on integral ideals

The unrestricted series is used for the principal character.  The hypothesis
that the primes in the band are coprime to F ensures that this convention
leaves the retained sum unchanged.
-/

namespace MixedTaylor
noncomputable section
open NumberField Finset Mixed MixedExceptional.IdealSeries
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {F R : ℕ}

/-- The twist used before truncation. -/
def multiplier (K : Type) [Field K] [NumberField K]
    (χ : DirichletCharacter ℂ F) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  if χ = 1 then 1 else χ (normMod K F I)

lemma multiplier_norm (χ : DirichletCharacter ℂ F) (I : (Ideal (𝓞 K))⁰) :
    ‖multiplier K χ I‖ ≤ 1 := by
  unfold multiplier
  split
  · exact norm_one.le
  · exact χ.norm_le_one _

/-- The summand at argument 1+δ, after multiplication by δ^R. -/
def smoothed (R : ℕ) (δ : ℝ) (ξ : (Ideal (𝓞 K))⁰ → ℂ) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  ξ I * idealMangoldt I / (Ideal.absNorm I.val : ℂ) * (window R (δ * logNI I) : ℂ)

/-- A prime norm forces a prime ideal, so the von Mangoldt weight is log p. -/
theorem mangoldt_prime_norm {I : (Ideal (𝓞 K))⁰} (hp : (Ideal.absNorm I.val).Prime) :
    idealMangoldt I = (Real.log (Ideal.absNorm I.val : ℝ) : ℂ) := by
  have hpr : Prime I.val := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp))
  exact idealMangoldt_prime_pow hpr (n := 0) (pow_one _).symm

private theorem norm_fiber (K : Type) [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (z : ℂ) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ => if Ideal.absNorm I.val = p then z else 0)
      ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} : ℂ) * z) := by
  let X := {I : Ideal (𝓞 K) // Ideal.absNorm I = p}
  have : Finite X := (Ideal.finite_setOfPred_absNorm_le p).subset fun I h =>
    le_of_eq (show Ideal.absNorm I = p from h)
  let : Fintype X := Fintype.ofFinite _
  let f : X → (Ideal (𝓞 K))⁰ := fun I => ⟨I.val,
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp (by rw [I.property]; exact hp.pos)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun I : (Ideal (𝓞 K))⁰ => I.val) h)
  let v := fun I : (Ideal (𝓞 K))⁰ => if Ideal.absNorm I.val = p then z else 0
  have hz : ∀ I ∉ Set.range f, v I = 0 := fun I h => if_neg
    (fun he => h ⟨⟨I.val, he⟩, Subtype.ext rfl⟩)
  change HasSum v ((Nat.card X : ℂ) * z)
  rw [← hf.hasSum_iff hz, Nat.card_eq_fintype_card]
  have he (I : X) : (v ∘ f) I = z := if_pos I.property
  simpa only [he, sum_const, card_univ, nsmul_eq_mul] using hasSum_fintype (v ∘ f)

/-- The degree-one fibers of the norm map have exactly the multiplicities
appearing in the rational-prime sum. -/
theorem prime_fibers (K : Type) [Field K] [NumberField K]
    (χ : DirichletCharacter ℂ F) (R : ℕ) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ =>
        if Ideal.absNorm I.val ∈ band R then
          χ (Ideal.absNorm I.val : ZMod F) * (primeWeight R (Ideal.absNorm I.val) : ℂ)
        else 0) (twisted (band R) (degreeWeight K R) χ) := by
  let z (p : ℕ) := χ (p : ZMod F) * (primeWeight R p : ℂ)
  let f (p : ℕ) (I : (Ideal (𝓞 K))⁰) := if Ideal.absNorm I.val = p then z p else 0
  have h (p : ℕ) (hp : p ∈ band R) :
      HasSum (f p) (χ (p : ZMod F) * (degreeWeight K R p : ℂ)) := by
    have h₁ := norm_fiber K (in_band hp).1 (z p)
    unfold degreeWeight
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm]
    exact h₁
  unfold twisted
  refine (hasSum_sum h).congr_fun fun I => ?_
  simp only [f, Finset.sum_ite_eq, z]

/-- Restricting the full ideal sum to the retained prime norms gives
exactly (5.2), with no error in the change of indexing. -/
theorem retained_sum (K : Type) [Field K] [NumberField K]
    (χ : DirichletCharacter ℂ F) (hP : ∀ p ∈ band R, p.Coprime F) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ =>
        if Ideal.absNorm I.val ∈ band R then
          smoothed R (R : ℝ)⁻¹ (multiplier K χ) I else 0)
      (twisted (band R) (degreeWeight K R) χ) := by
  refine (prime_fibers K χ R).congr_fun fun I => ?_
  split
  next hp =>
    have hm : multiplier K χ I = χ (Ideal.absNorm I.val : ZMod F) := by
      unfold multiplier
      split
      next he =>
        rw [he]
        exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hP _ hp))).symm
      · rfl
    rw [smoothed, hm, mangoldt_prime_norm (in_band hp).1, inv_mul_eq_div, primeWeight,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    unfold logNI
    ring
  · rfl


private theorem weight_shift (δ : ℝ) (I : (Ideal (𝓞 K))⁰) :
    weight K (1+δ) I =
      (Ideal.absNorm I.val : ℝ)⁻¹ * Real.exp (-(δ*logNI I)) := by
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  change (Ideal.absNorm I.val : ℝ) ^ (-(1+δ)) = _
  rw [Real.rpow_def_of_pos hpos, show Real.log (Ideal.absNorm I.val : ℝ) * -(1+δ) =
    -Real.log (Ideal.absNorm I.val : ℝ) + -(δ*logNI I) by unfold logNI; ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hpos]

/-- The full sum at a positive real shift is precisely the corresponding
logarithmic coefficient multiplied by δ^R. -/
theorem smoothed_hasSum (R : ℕ) {δ : ℝ} (hδ : 0 < δ) {ξ : (Ideal (𝓞 K))⁰ → ℂ}
    (hξ : ∀ I, ‖ξ I‖ ≤ 1) :
    HasSum (smoothed R δ ξ)
      ((δ : ℂ) ^ R * idealMangoldtCoeff (fun I => ξ I * (weight K (1+δ) I : ℂ)) R) := by
  have hw (I : (Ideal (𝓞 K))⁰) :
      ‖ξ I * (weight K (1+δ) I : ℂ)‖ ≤ weight K (1+δ) I := by
    have hn : 0 ≤ weight K (1+δ) I := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [norm_mul, Complex.norm_of_nonneg hn]
    exact mul_le_of_le_one_left hn (hξ I)
  have h := idealMangoldtCoeff_hasSum (by linarith : 1 < 1+δ) hw norm_idealMangoldt_le R
  refine (h.mul_left ((δ : ℂ)^R)).congr_fun fun I => ?_
  rw [weight_shift, smoothed, window, mul_pow]
  change _ = (δ : ℂ)^R * (_ * ((logNI I : ℂ) ^ R / (R.factorial : ℂ)))
  push_cast
  ring

private theorem mangoldt_of_norm (I : (Ideal (𝓞 K))⁰) :
    (‖idealMangoldt I‖ : ℂ) = idealMangoldt I := by
  unfold idealMangoldt
  split
  next h =>
    obtain ⟨hp,_⟩ := h.choose_spec
    have hu := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero)
    rw [Complex.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hu :
      1 ≤ (Ideal.absNorm h.choose : ℝ)))]
  · simp

/-- The unrestricted series at a comparison scale is a sum of nonnegative
real weights. -/
theorem positive_hasSum (K : Type) [Field K] [NumberField K] (R : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ =>
        ‖idealMangoldt I‖ / (Ideal.absNorm I.val : ℝ) * window R (δ * logNI I))
      ((δ : ℂ) ^ R * idealMangoldtCoeff (fun I => (weight K (1+δ) I : ℂ)) R).re := by
  have h := smoothed_hasSum R hδ (K := K) (ξ := fun _ => 1) (fun _ => norm_one.le)
  simp only [one_mul] at h
  refine (Complex.hasSum_re h).congr_fun fun I => ?_
  rw [smoothed, one_mul, ← mangoldt_of_norm I, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_of_nonneg (norm_nonneg _)]

private theorem band_of_window {p R : ℕ} (hR : 1 ≤ R) (hp : p.Prime)
    (hl : (R:ℝ)/2 ≤ Real.log p / R) (hu : Real.log p / R ≤ 2 * (R:ℝ)) :
    p ∈ band R := by
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hub : (p : ℝ) ≤ Real.exp (2 * (R:ℝ)^2) :=
    (Real.log_le_iff_le_exp hpp).mp (by linarith [(div_le_iff₀ hr).mp hu])
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hub⟩,
    hp, (Real.le_log_iff_exp_le hpp).mp (by linarith [(le_div_iff₀ hr).mp hl])⟩

private theorem smoothed_norm (R : ℕ) (χ : DirichletCharacter ℂ F) (I : (Ideal (𝓞 K))⁰) :
    ‖smoothed R (R : ℝ)⁻¹ (multiplier K χ) I‖ ≤
      ‖idealMangoldt I‖ / (Ideal.absNorm I.val : ℝ) * window R (logNI I / R) := by
  have hn := window_nonneg R (div_nonneg (logNI_nonneg I) (Nat.cast_nonneg R))
  rw [smoothed, inv_mul_eq_div, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (multiplier_norm χ I)) (Nat.cast_nonneg _)) hn


/-- Full truncation for ideal coefficients. Only the two numerical
upper bounds on the unrestricted comparison masses remain as inputs.
The constant for nonprime norms depends solely on the number field. -/
theorem ideal_truncation (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R F : ℕ, 1 ≤ R → (∀ p ∈ band R, p.Coprime F) →
      ((((2 * (R : ℝ)⁻¹ : ℝ) : ℂ)) ^ R *
        idealMangoldtCoeff (fun I => (weight K (1+2 * (R : ℝ)⁻¹) I : ℂ)) R).re ≤ 3 * R →
      (((((R : ℝ)⁻¹ / 2 : ℝ) : ℂ)) ^ R *
        idealMangoldtCoeff (fun I => (weight K (1+(R : ℝ)⁻¹ / 2) I : ℂ)) R).re ≤ 3 * R →
      ∀ χ : DirichletCharacter ℂ F,
        ‖((R : ℂ)⁻¹) ^ R * idealMangoldtCoeff
          (fun I => multiplier K χ I * (weight K (1+(R : ℝ)⁻¹) I : ℂ)) R -
          twisted (band R) (degreeWeight K R) χ‖ ≤
          (Real.exp (1/2) / 2)^R * (3*R) + (2*Real.exp (-1))^R * (3*R) +
          Real.exp (-((R:ℝ)^2)/8) * C := by
  obtain ⟨C,hC,hh⟩ := higher_majorant K
  refine ⟨C,hC,?_⟩
  intro R F hR hP hs hl χ
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hδ : 0 < (R : ℝ)⁻¹ := inv_pos.mpr hr
  obtain ⟨h,hpos,hp,hbound⟩ := hh R hR
  let t (I : (Ideal (𝓞 K))⁰) := logNI I / R
  let w (I : (Ideal (𝓞 K))⁰) := ‖idealMangoldt I‖ / (Ideal.absNorm I.val : ℝ)
  have ht (I) : 0 ≤ t I := div_nonneg (logNI_nonneg I) hr.le
  have hw (I) : 0 ≤ w I := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hs' := positive_hasSum K R (show 0 < 2 * (R : ℝ)⁻¹ by positivity)
  have hl' := positive_hasSum K R (show 0 < (R : ℝ)⁻¹ / 2 by positivity)
  have hs₁ (I : (Ideal (𝓞 K))⁰) : 2 * (R : ℝ)⁻¹ * logNI I = 2 * t I := by
    rw [mul_assoc, inv_mul_eq_div]
  have hl₁ (I : (Ideal (𝓞 K))⁰) : (R : ℝ)⁻¹ / 2 * logNI I = t I / 2 := by
    rw [div_mul_eq_mul_div, inv_mul_eq_div]
  simp only [hs₁] at hs'
  simp only [hl₁] at hl'
  have hfull := smoothed_hasSum R hδ (K := K) (multiplier_norm χ)
  rw [Complex.ofReal_inv, Complex.ofReal_natCast] at hfull
  refine le_trans ?_ (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (Real.exp (1/2) / 2)^R))
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2 * Real.exp (-1))^R))) _)
  refine truncate ht hw hpos hfull (retained_sum K χ hP) hs' hl' hp ?_ ?_
  · intro I
    split
    · rw [sub_self, norm_zero]
      exact mul_nonneg (hw I) (window_nonneg R (ht I))
    · rw [sub_zero]
      exact smoothed_norm R χ I
  · intro I h₁ h₂
    split
    · rw [sub_self, norm_zero]
      exact hpos I
    next hn =>
      rw [sub_zero]
      have hnp : ¬ (Ideal.absNorm I.val).Prime :=
        fun hpr => hn (band_of_window hR hpr h₁ h₂)
      exact (smoothed_norm R χ I).trans
        ((mul_le_of_le_one_right (hw I) (window_le_one R (ht I))).trans (hbound I h₁ hnp))

end
end MixedTaylor

/-! ## Comparison -/

/-!
# Uniform comparison moments

The same unrestricted ideal series bounds all three weights in the window
argument. The coefficient estimate also applies to every intermediate shift.
-/

namespace MixedTaylor
open NumberField MixedExceptional.IdealSeries MixedPartial Filter
open scoped nonZeroDivisors Topology

/-- Pole-cleared bounds for the ordinary, untwisted series. -/
theorem principal_ideal_bound (K : Type*) [Field K] [NumberField K] {C b : ℝ} {κ : ℂ}
    (hC : 1 ≤ C) (hb : 0 < b) (hb' : b ≤ 1)
    (hcount : ∀ t : ℝ, 0 < t →
      ‖((idealsBelow K t).card : ℂ) - κ * Real.exp t‖ ≤ C * Real.exp ((1-b)*t))
    {δ B A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hB : 3*C*b⁻¹ + ‖κ‖ ≤ B) (hB' : 1 ≤ B)
    (hAB : 2 * B ≤ A) (hl : A⁻¹ + δ * B ≤ ‖κ‖) :
    A⁻¹ ≤ ‖cleared δ (idealCoeff (fun I => (weight K (1+δ) I : ℂ))) 0‖ ∧
      ∀ j, ‖cleared δ (idealCoeff (fun I => (weight K (1+δ) I : ℂ))) j‖ ≤ A ^ (j+1) := by
  let u := idealCoeff (fun I => (weight K (1+δ) I : ℂ))
  let reg := fun j => u j - κ * (δ : ℂ)⁻¹ ^ (j+1)
  have hC₀ : 0 ≤ C := by linarith
  have hCB : 0 ≤ 3*C*b⁻¹ := by positivity
  refine cleared_bound (b := reg) hδ hδ' hB' hAB (by linarith) hl
    (fun j => (add_sub_cancel ..).symm) ?_
  intro j
  have h := principal_ideal K hC (show 1 < 1+δ by linarith) (by linarith) hb hb' hcount j
  have he := idealCoeff_kernel (K := K) (fun _ => 1) (1+δ) j
  simp only [one_mul] at he
  rw [show 1+δ-1=δ by ring] at h
  unfold reg u
  rw [he]
  cases j with
  | zero =>
    simp only [if_true, zero_add, pow_one] at h ⊢
    rw [← sub_sub] at h
    exact (norm_le_norm_sub_add _ κ).trans ((add_le_add_left h _).trans hB)
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, add_zero] at h
    exact h.trans (pow_le_pow_left₀ hCB (by linarith [norm_nonneg κ]) _)

/-- Exponentially small error of the full moment throughout the comparison interval. -/
theorem comparison_ideal_error (K : Type*) [Field K] [NumberField K] {C b : ℝ} {κ : ℂ}
    (hC : 1 ≤ C) (hb : 0 < b) (hb' : b ≤ 1) (hk : κ ≠ 0)
    (hcount : ∀ t : ℝ, 0 < t →
      ‖((idealsBelow K t).card : ℂ) - κ * Real.exp t‖ ≤ C * Real.exp ((1-b)*t)) :
    ∀ᶠ R : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 2 * (R : ℝ)⁻¹ →
      ‖(δ : ℂ) ^ R * idealMangoldtCoeff (fun I => (weight K (1+δ) I : ℂ)) R -
        (δ : ℂ)⁻¹‖ ≤ (1/2 : ℝ) ^ R := by
  let B := 3*C*b⁻¹ + ‖κ‖ + 1
  let A := 2*B + (‖κ‖/2)⁻¹
  have hC₀ : 0 ≤ C := by linarith
  have hk₀ := norm_pos_iff.mpr hk
  have hB : 3*C*b⁻¹ + ‖κ‖ ≤ B := by unfold B; linarith
  have hB' : 1 ≤ B := by unfold B; linarith [show 0 ≤ 3*C*b⁻¹ by positivity]
  have hAB : 2 * B ≤ A := by unfold A; linarith [show 0 ≤ (‖κ‖/2)⁻¹ by positivity]
  have hA : 2 ≤ A := by linarith
  have hA' : A⁻¹ ≤ ‖κ‖/2 := by
    have h := inv_anti₀ (by positivity : 0 < (‖κ‖/2)⁻¹)
      (show (‖κ‖/2)⁻¹ ≤ A by unfold A; linarith)
    rwa [inv_inv] at h
  have hlim : Tendsto (fun R : ℕ => 2 * (R : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  have hlimB : Tendsto (fun R : ℕ => (2 * (R : ℝ)⁻¹) * B) atTop (𝓝 0) := by
    simpa using hlim.mul_const B
  have hlimA : Tendsto (fun R : ℕ => 2 * (2 * (R : ℝ)⁻¹) * (8 * A ^ 3) ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.const_mul 2).mul_const ((8 * A ^ 3) ^ 2)
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds zero_lt_one),
    hlimB.eventually (gt_mem_nhds (by positivity : 0 < ‖κ‖/2)),
    hlimA.eventually (gt_mem_nhds zero_lt_one)] with R hR hδ₀ hl₀ hs₀
  intro δ hδ hδ'
  have hd : δ ≤ 1 := hδ'.trans (le_of_lt hδ₀)
  have hl : A⁻¹ + δ * B ≤ ‖κ‖ := by
    have he := (mul_le_mul_of_nonneg_right hδ' (zero_le_one.trans hB')).trans (le_of_lt hl₀)
    linarith
  have hs : 2 * δ * (8 * A ^ 3) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ' (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg _)).trans (le_of_lt hs₀)
  obtain ⟨h₀, hu⟩ := principal_ideal_bound K hC hb hb' hcount hδ hd hB hB' hAB hl
  have hrec := untwisted_recurrence K (show 1 < 1+δ by linarith)
  exact (weighted_error hA hδ true hrec h₀ hu R).trans (small_error hA hδ hs hR)

/-- In particular the real comparison moments at shifts 1/(2R), 1/R and 2/R
are all bounded above by 3R. -/
theorem comparison_ideal (K : Type*) [Field K] [NumberField K] {C b : ℝ} {κ : ℂ}
    (hC : 1 ≤ C) (hb : 0 < b) (hb' : b ≤ 1) (hk : κ ≠ 0)
    (hcount : ∀ t : ℝ, 0 < t →
      ‖((idealsBelow K t).card : ℂ) - κ * Real.exp t‖ ≤ C * Real.exp ((1-b)*t)) :
    ∀ᶠ R : ℕ in atTop, ∀ δ : ℝ, (R : ℝ)⁻¹ / 2 ≤ δ → δ ≤ 2 * (R : ℝ)⁻¹ →
      ((δ : ℂ) ^ R * idealMangoldtCoeff (fun I => (weight K (1+δ) I : ℂ)) R).re ≤
        3 * (R : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, comparison_ideal_error K hC hb hb' hk hcount]
    with R hR h
  intro δ hδ hδ'
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hR₀ : 0 < (R : ℝ) := by linarith
  have hδ₀ : 0 < (R : ℝ)⁻¹ / 2 := by positivity
  have hi := inv_anti₀ hδ₀ hδ
  rw [inv_div, div_inv_eq_mul] at hi
  have he := (Complex.re_le_norm _).trans ((h δ (hδ₀.trans_le hδ) hδ').trans
    (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at he
  linarith

end MixedTaylor

/-! ## FinalTail -/

namespace Mixed
open NumberField MixedTaylor MixedPartial MixedExceptional.IdealSeries Filter

/-- The final truncation error in (5.2), uniformly over all character
levels in the allowed range.  Only the unrestricted lattice estimate
is needed to control the comparison weights. -/
theorem ready_truncation (K : Type) [Field K] [NumberField K] {D b : ℝ} {κ : ℂ}
    (hD : 1 ≤ D) (hb : 0 < b) (hb' : b ≤ 1) (hk : κ ≠ 0)
    (hcount : ∀ t : ℝ, 0 < t →
      ‖((idealsBelow K t).card : ℂ) - κ * Real.exp t‖ ≤ D * Real.exp ((1-b)*t)) :
    ∀ᶠ R : ℕ in atTop, ∀ F : ℕ, (F:ℝ) ≤ Real.exp ((Real.log R)^8) →
      0 < F → 1 ≤ R → (∀ p ∈ band R, p.Coprime F) →
      ∃ err : ℝ, err + (1/2:ℝ)^R ≤ (R:ℝ) / F / 6 ∧
      ∀ χ : DirichletCharacter ℂ F,
        ‖((R : ℂ)⁻¹) ^ R * idealMangoldtCoeff
          (fun I => multiplier K χ I * (weight K (1+(R : ℝ)⁻¹) I : ℂ)) R -
          twisted (band R) (degreeWeight K R) χ‖ ≤ err := by
  obtain ⟨C,hC,htr⟩ := ideal_truncation K
  filter_upwards [tail_growth C hC, comparison_ideal K hD hb hb' hk hcount] with R htail hcomp
  intro F hF hF₀ hR hP
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hi : (R : ℝ)⁻¹ / 2 ≤ 2 * (R : ℝ)⁻¹ := by linarith [inv_pos.mpr hr]
  refine ⟨_, ?_, htr R F hR hP (hcomp _ hi le_rfl) (hcomp _ le_rfl hi)⟩
  have h35 : 3*(R:ℝ) ≤ 5*R := by linarith
  refine le_trans ?_ (htail.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left hr.le (Nat.cast_pos.mpr hF₀) hF) (by norm_num)))
  exact add_le_add_left (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left h35 (by positivity))
    (mul_le_mul_of_nonneg_left h35 (by positivity))) _) _

end Mixed

/-! ## Counts -/

namespace Mixed
open NumberField MixedTaylor MixedPartial MixedExceptional.IdealSeries
open scoped nonZeroDivisors Classical
noncomputable section

variable (K : Type) [Field K] [NumberField K] {F : ℕ}

def charValue (χ : DirichletCharacter ℂ F) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  χ (normMod K F I)

/-- Counting estimates for a fixed number field. The variable t is
the logarithm of the upper bound on the absolute ideal norm. -/
structure Geometry where
  D : ℝ
  ρ : ℝ
  κ : ℂ
  A : ℝ
  B : ℕ
  hD : 1 ≤ D
  hρ : 0 < ρ
  hρ' : ρ ≤ 1
  hκ : 0 < ‖κ‖
  hA : 1 ≤ A
  hplain : ∀ t : ℝ, 0 < t → ((idealsBelow K t).card : ℝ) ≤ D * Real.exp t
  main : ∀ t : ℝ, 0 < t →
    ‖((idealsBelow K t).card : ℂ) - κ * Real.exp t‖ ≤ D * Real.exp ((1-ρ)*t)
  cancel : ∀ (R : ℕ) (Q : Finset ℕ), Family B R Q →
    ∀ χ : DirichletCharacter ℂ (level Q), χ ≠ 1 → ∀ t : ℝ, 0 < t →
      ‖count (charValue K χ) t‖ ≤ D * Real.exp (A * (Real.log R)^8 + (1-ρ)*t)

def GeometricEstimate : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], Nonempty (Geometry E)

variable {K} {R : ℕ} {Q : Finset ℕ} {T : ℝ} (b : Geometry K)

private theorem subsum_twist (χ : DirichletCharacter ℂ F)
    (U : Finset (Ideal (𝓞 K))⁰) (t : ℝ) (ht : 0 < t) :
    ‖∑ I ∈ U, (if logNorm I < t then charValue K χ I else 0)‖ ≤ b.D * Real.exp t :=
  (count_subsum (w := charValue K χ) (fun _ => χ.norm_le_one _) U t).trans (b.hplain t ht)

theorem char_sum (h : Family b.B R Q)
    (hT : 1 ≤ T) (ht : 2 ≤ b.ρ*T) (hA : 2*(b.A*(Real.log R)^8) ≤ b.ρ*T)
    (χ : DirichletCharacter ℂ (level Q)) (hχ : χ ≠ 1) (t : ℝ) (ht' : 0 < t) :
    ‖count (charValue K χ) t‖ ≤ b.D * Real.exp 1 * Real.exp ((1 - T⁻¹)*t) := by
  refine interpolate_count (zero_le_one.trans b.hD) hT ht hA ?_
    (fun _ => b.cancel R Q h χ hχ t ht')
  have he : (∑ I ∈ idealsBelow K t,
      (if logNorm I < t then charValue K χ I else 0)) = count (charValue K χ) t :=
    Finset.sum_congr rfl fun _ hm => if_pos (mem_idealsBelow.mp hm)
  rw [← he]
  exact subsum_twist b χ _ _ ht'

theorem twisted_moments (h : Family b.B R Q)
    (hT : 1 ≤ T) (ht : 2 ≤ b.ρ*T) (hA : 2*(b.A*(Real.log R)^8) ≤ b.ρ*T)
    (χ : DirichletCharacter ℂ (level Q)) (hχ : χ ≠ 1)
    {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) (j : ℕ) :
    ‖idealCoeff (twist K χ s) j‖ ≤ (3*(b.D*Real.exp 1)*T)^(j+1) := by
  rw [show twist K χ s = fun I => charValue K χ I * (weight K s I : ℂ) from rfl,
    idealCoeff_kernel]
  exact twisted_ideal b.hD hT ht hA hs hs' (w := charValue K χ)
    (fun _ => χ.norm_le_one _) b.hplain (fun t ht' => b.cancel R Q h χ hχ t (by linarith)) j

theorem shift_moments (h : Family b.B R Q)
    (hT : 1 ≤ T) (ht : 2 ≤ b.ρ*T) (hA : 2*(b.A*(Real.log R)^8) ≤ b.ρ*T)
    (χ : DirichletCharacter ℂ (level Q)) (hχ : χ ≠ 1)
    {s r : ℝ} (hr : 1 < r) (hrs : r ≤ s) (hs : s ≤ 2) :
    ‖idealCoeff (twist K χ s) 0 - idealCoeff (twist K χ r) 0‖ ≤
      (s-r)*(b.D*Real.exp 1)*(3*T^2) := by
  let S (n : ℕ) := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.val ≤ n}
  have (n : ℕ) : Finite (S n) := Ideal.finite_setOfPred_absNorm_le₀ n
  let f (I : (Ideal (𝓞 K))⁰) : Σ n : ℕ, S n := ⟨Ideal.absNorm I.val, I, le_rfl⟩
  let : Countable (Ideal (𝓞 K))⁰ := Function.Injective.countable (f := f) (fun _ _ he =>
    congrArg (fun z : Σ n : ℕ, S n => z.2.val) he)
  have hu : 0 < T := by linarith
  have hd := zero_le_one.trans b.hD
  rw [show twist K χ s = fun I => charValue K χ I * (weight K s I : ℂ) from rfl,
      show twist K χ r = fun I => charValue K χ I * (weight K r I : ℂ) from rfl,
      idealCoeff_kernel,idealCoeff_kernel]
  simpa only [inv_inv,logNorm,logNI] using MixedPartial.close hr hrs hs hd
    (mul_nonneg hd (Real.exp_pos _).le) (inv_pos.mpr hu) ((inv_le_one₀ hu).mpr hT)
    logNorm_nonneg (fun t _ => count_hasSum (charValue K χ) t) (subsum_twist b χ)
    (char_sum b h hT ht hA χ hχ)

def unweighted (K : Type) [Field K] [NumberField K] (s : ℝ) :=
  idealCoeff (fun I => (weight K s I : ℂ))

theorem plain_moments {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (j : ℕ) :
    ‖unweighted K (1+δ) j - (b.κ * (δ : ℂ)⁻¹^(j+1) + if j = 0 then b.κ else 0)‖ ≤
      (3*b.D*b.ρ⁻¹)^(j+1) := by
  have h := principal_ideal K b.hD (by linarith : 1 < 1+δ) (by linarith)
    b.hρ b.hρ' b.main j
  rw [add_sub_cancel_left] at h
  have he := idealCoeff_kernel (K := K) (fun _ => (1:ℂ)) (1+δ) j
  simp only [one_mul] at he
  unfold unweighted
  rw [he]
  exact h

end
end Mixed

/-! ## Factors -/

namespace Mixed
open NumberField MixedTaylor MixedPartial MixedExceptional.IdealSeries
open scoped nonZeroDivisors Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {F R : ℕ} {Q : Finset ℕ}
variable (b : Geometry K)

def Geometry.M (b : Geometry K) := 1 + 3*b.D*b.ρ⁻¹ + ‖b.κ‖

theorem M_bounds : 1 ≤ b.M ∧ 3*b.D*b.ρ⁻¹ + ‖b.κ‖ ≤ b.M ∧ ‖b.κ‖ ≤ b.M := by
  have h := b.hρ
  have hd := zero_le_one.trans b.hD
  have hx : 0 ≤ 3*b.D*b.ρ⁻¹ := by positivity
  unfold Geometry.M
  exact ⟨by linarith [norm_nonneg b.κ],by linarith,by linarith⟩

structure Large (C : ℝ) : Prop where
  hC : 2 ≤ C
  hM : 2*b.M ≤ C
  hd : 3*(b.D*Real.exp 1) ≤ C-1
  hr : 2*b.A ≤ b.ρ*C
  hκ : b.M + 1 ≤ ‖b.κ‖*C

theorem choose_C : ∃ C : ℝ, Large b C := by
  refine ⟨max (max 2 (2*b.M)) (max (3*(b.D*Real.exp 1)+1)
      (max (2*b.A/b.ρ) ((b.M+1)/‖b.κ‖))), ?_⟩
  constructor
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_sub_iff_add_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  · rw [mul_comm b.ρ,← div_le_iff₀ b.hρ]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · rw [mul_comm,← div_le_iff₀ b.hκ]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem zeta_factor {T C : ℝ} (hC : Large b C) (ht : 1 ≤ T) :
    ‖unweighted K (1+(T^12)⁻¹) 0‖ ≤ C*T^12 := by
  have ht' : 1 ≤ T^12 := one_le_pow₀ ht
  have hp : 0 < T^12 := by linarith
  have hc := plain_moments b (inv_pos.mpr hp) ((inv_le_one₀ hp).mpr ht') 0
  simp only [zero_add, pow_one, if_true, Complex.ofReal_inv, inv_inv] at hc
  have he := (norm_le_norm_sub_add _ _).trans (add_le_add hc
    (norm_add_le (b.κ * (↑(T^12) : ℂ)) b.κ))
  rw [norm_mul,Complex.norm_of_nonneg hp.le] at he
  have hm := M_bounds b
  have h₁ := mul_le_mul_of_nonneg_right hC.hM hp.le
  have h₂ := mul_le_mul_of_nonneg_right hm.2.2 hp.le
  have h₃ := mul_le_mul_of_nonneg_left ht' (zero_le_one.trans hm.1)
  linarith [hm.2.1]

theorem coprime_family (hF : 0 < F) (hl : (F:ℝ) ≤ Real.exp ((Real.log R)^8))
    (hx : Real.exp ((Real.log R)^8) < Real.exp ((R:ℝ)^2/2)) :
    ∀ p ∈ band R, p.Coprime F := by
  intro p hp
  obtain ⟨hprime,hp',_⟩ := in_band hp
  have hpf : F < p := Nat.cast_lt.mp ((hl.trans_lt hx).trans_le hp')
  exact hprime.coprime_iff_not_dvd.mpr fun hd => hpf.not_ge (Nat.le_of_dvd hF hd)

theorem family_pos {B : ℕ} (hf : Family B R Q) : 0 < level Q :=
  pow_pos (Finset.prod_pos fun l hl => (hf.2.1 l hl).1.pos) _

theorem shift_factor {C T : ℝ} (hC : Large b C) (hT : 1 ≤ T)
    {a : ℝ} (ha : a ≤ ((1+(T^12)⁻¹) - (1+(R:ℝ)⁻¹))*(b.D*Real.exp 1)*(3*T^2)) :
    a ≤ (C-1)/T^10 := by
  have hu : 0 < T := by linarith
  have hd := zero_le_one.trans b.hD
  calc
    _ ≤ (T^12)⁻¹ * (b.D * Real.exp 1) * (3*T^2) := by
      refine ha.trans ?_
      gcongr
      linarith [show 0 ≤ (R:ℝ)⁻¹ by positivity]
    _ = 3*(b.D*Real.exp 1)/T^10 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hC.hd (by positivity)

end
end Mixed

/-! ## FromGeometry -/

namespace Mixed
open NumberField MixedTaylor MixedPartial MixedExceptional.IdealSeries Filter OMA.S_mo_75480
open scoped nonZeroDivisors Classical

theorem of_geometry_coefficients (h : GeometricEstimate) : CoefficientSupply := by
  intro K hK hKN
  obtain ⟨b⟩ := h K
  obtain ⟨C,hC⟩ := choose_C b
  have ht := ready_truncation K b.hD b.hρ b.hρ' (norm_pos_iff.mp b.hκ) b.main
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((growth C hC.hC).and ht)
  refine ⟨max b.B (max 1 N), ?_⟩
  intro R Q hf
  obtain ⟨hb,hR,hRN⟩ := (show b.B ≤ R ∧ 1 ≤ R ∧ N ≤ R from by
    have hh := hf.1
    omega)
  let T := (Real.log R)^9
  obtain ⟨⟨hT,hTR,hs,hlog,hexp⟩,htail⟩ := hN R hRN
  have hC₁ : 1 ≤ C := by linarith [hC.hC]
  have hC₀ : 0 < C := zero_lt_one.trans_le hC₁
  have hCT : C ≤ T := (le_self_pow₀ hC₁ (by decide : (3:ℕ) ≠ 0)).trans hT.le
  have hT₁ := hC₁.trans hCT
  have hT₀ := hC₀.trans_le hCT
  have h₁₁ := le_self_pow₀ hT₁ (by decide : (11:ℕ) ≠ 0)
  have h₁₂ := le_self_pow₀ hT₁ (by decide : (12:ℕ) ≠ 0)
  have hT' : 2 ≤ b.ρ*T := by
    have hx := mul_le_mul_of_nonneg_left hCT b.hρ.le
    linarith [b.hA,hC.hr]
  have ha : 2*(b.A*(Real.log R)^8) ≤ b.ρ*T := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hC.hr (by positivity : 0 ≤ (Real.log R)^8)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog b.hρ.le)
  have hF := family_pos hf
  have hcop := coprime_family hF hf.2.2 hexp
  have hfamily := hf.mono (le_max_left _ _)
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hr₁ : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hi := inv_pos.mpr hr
  have hi' := (inv_le_one₀ hr).mpr hr₁
  have hη : 0 < (T^12)⁻¹ := by positivity
  have hη' := (inv_le_one₀ (by positivity : 0 < T^12)).mpr (hT₁.trans h₁₂)
  have hδ : (R:ℝ)⁻¹ ≤ (T^12)⁻¹ := inv_anti₀ (by positivity) hTR
  have hsd : 1 < 1+(R:ℝ)⁻¹ := by linarith
  have hse : 1 < 1+(T^12)⁻¹ := by linarith
  have hle : 1+(T^12)⁻¹ ≤ 2 := by linarith
  have hse' : 1+(R:ℝ)⁻¹ ≤ 1+(T^12)⁻¹ := by linarith
  have hM := M_bounds b
  have hAT : T^10 ≤ T^11 := pow_le_pow_right₀ hT₁ (by decide)
  have hb' : (T^11)⁻¹ + (R:ℝ)⁻¹*b.M ≤ ‖b.κ‖ := by
    calc
      _ ≤ C⁻¹ + C⁻¹ * b.M := add_le_add
        (inv_anti₀ hC₀ (hCT.trans h₁₁))
        (mul_le_mul_of_nonneg_right (inv_anti₀ hC₀ ((hCT.trans h₁₂).trans hTR))
          (zero_le_one.trans hM.1))
      _ = (b.M+1)/C := by ring
      _ ≤ _ := (div_le_iff₀ hC₀).mpr hC.hκ
  have hpr := principal_ideal_bound K b.hD b.hρ b.hρ' b.main hi hi' hM.2.1 hM.1
    (hC.hM.trans (hCT.trans h₁₁)) hb'
  obtain ⟨err,herr,htr⟩ := htail (level Q) hf.2.2 hF hR hcop
  let M (χ : DirichletCharacter ℂ (level Q)) (I : (Ideal (𝓞 K))⁰) :=
    multiplier K χ I * (weight K (1+(R:ℝ)⁻¹) I : ℂ)
  have he₁ : M 1 = fun I => (weight K (1+(R:ℝ)⁻¹) I : ℂ) := by
    funext I
    simp only [M,multiplier,if_true,one_mul]
  have he₂ (χ : DirichletCharacter ℂ (level Q)) (hχ : χ ≠ 1) :
      M χ = twist K χ (1+(R:ℝ)⁻¹) := by
    funext I
    simp only [M,multiplier,if_neg hχ,twist]
  have hL : 3*(b.D*Real.exp 1)*T ≤ C*T :=
    mul_le_mul_of_nonneg_right (by linarith [hC.hd]) hT₀.le
  refine ⟨{
    ne := hF.ne'
    ι := IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ
    C := C
    T := T
    Z := ‖unweighted K (1+(T^12)⁻¹) 0‖
    A := T^11
    err := err
    L := fun χ => idealCoeff (twist K χ (1+(T^12)⁻¹)) 0
    e := idealEulerData K (level Q) hse
    hC := hC.hC
    hT := hT
    hZ := zeta_factor b hC hT₁
    hL := ?_
    hR := hR
    hA := hC.hC.trans (hCT.trans h₁₁)
    hAT := hAT
    hsmall := hs
    hP := hcop
    u := fun χ => idealCoeff (M χ)
    v := fun χ => idealMangoldtCoeff (M χ)
    hclose := ?_
    hrec := ?_
    h₀ := ?_
    hu := ?_
    htrunc := htr
    herr := herr }⟩
  · intro χ hχ
    simpa using (twisted_moments b hfamily hT₁ hT' ha χ hχ hse hle 0).trans
      (by simpa using hL : (3*(b.D*Real.exp 1)*T)^(0+1) ≤ C*T)
  · intro χ hχ
    rw [he₂ χ hχ]
    exact shift_factor b hC hT₁ (shift_moments b hfamily hT₁ hT' ha χ hχ hsd hse' hle)
  · intro χ
    by_cases hχ : χ = 1
    · subst χ
      rw [he₁]
      exact untwisted_recurrence K hsd
    · rw [he₂ χ hχ]
      exact twisted_recurrence K χ hsd
  · rw [he₁]
    exact hpr.1
  · intro χ j
    split
    · subst χ
      rw [he₁]
      exact hpr.2 j
    · rename_i hχ
      rw [he₂ χ hχ]
      have ht₂ : C*T ≤ T^11 := by
        refine (mul_le_mul_of_nonneg_right hCT hT₀.le).trans ?_
        rw [← sq]
        exact pow_le_pow_right₀ hT₁ (by decide)
      exact (twisted_moments b hfamily hT₁ hT' ha χ hχ hsd (hse'.trans hle) j).trans
        (pow_le_pow_left₀ (by have hd := zero_le_one.trans b.hD; positivity)
          (hL.trans ht₂) _)

theorem of_geometry (h : GeometricEstimate) :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  of_coefficient_supply (of_geometry_coefficients h)

end Mixed

/-! ## GeoNum -/

namespace MixedCone

open Real

/-- Scaling by the norm of the representative ideal changes only the
constant in the boundary estimate, uniformly over positive moduli. -/
theorem geo_num {d : ℕ} (hd : 0 < d) {N C : ℝ} (hn : 1 ≤ N) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (t : ℝ) (_ : 0 < t) (m : ℕ) (_ : 0 < m),
      let x := Real.exp ((t + Real.log N) / (d : ℝ))
      0 < x ∧ x ^ d = Real.exp t * N ∧
        C * (1 + x / (m : ℝ)) ^ (d - 1) ≤ D * Real.exp ((1 - (d : ℝ)⁻¹) * t) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hlog := Real.log_nonneg hn
  refine ⟨C * 2 ^ (d - 1) * N, by positivity, ?_⟩
  intro t ht m hm x
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr (by positivity)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hab : 1 + x / (m : ℝ) ≤ 2 * x := by
    rw [two_mul]
    exact add_le_add hx (div_le_self (zero_le_one.trans hx) hm')
  have hxp : x ^ (d - 1) ≤ N * Real.exp ((1 - (d : ℝ)⁻¹) * t) := by
    unfold x
    rw [← Real.exp_nat_mul, Nat.cast_sub hd, Nat.cast_one]
    calc
      _ ≤ exp (log N + (1 - (d : ℝ)⁻¹) * t) := by
        apply Real.exp_le_exp.mpr
        have hq := div_nonneg hlog hd'.le
        calc
          _ = log N + (1 - (d : ℝ)⁻¹) * t - log N / (d : ℝ) := by field_simp; ring
          _ ≤ _ := sub_le_self _ hq
      _ = _ := by rw [Real.exp_add, Real.exp_log hN]
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · unfold x
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd'.ne', Real.exp_add, Real.exp_log hN]
  calc
    _ ≤ C * (2 * x) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hab _) hc.le
    _ = C * 2 ^ (d - 1) * x ^ (d - 1) := by rw [mul_pow, mul_assoc]
    _ ≤ C * 2 ^ (d - 1) * (N * exp ((1 - (d : ℝ)⁻¹) * t)) :=
      mul_le_mul_of_nonneg_left hxp (by positivity)
    _ = _ := by rw [mul_assoc (C * 2 ^ (d - 1))]

/-- Summing a uniform error over residue classes introduces at most
the exponential of d times the logarithm of the modulus bound. -/
theorem character_loss {d m : ℕ} {R : ℕ} {D ρ t : ℝ} (hD : 0 ≤ D)
    (hm : (m : ℝ) ≤ Real.exp ((Real.log R) ^ 8)) :
    (m : ℝ) ^ d * (D * Real.exp ((1 - ρ) * t)) ≤
      D * Real.exp ((d : ℝ) * (Real.log R) ^ 8 + (1 - ρ) * t) := by
  rw [Real.exp_add, Real.exp_nat_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) (Real.exp_pos _).le) hD

end MixedCone

/-! ## GeoGood -/

namespace MixedCone

open NumberField
open scoped nonZeroDivisors

/-- A fixed lower threshold excludes primes dividing either the field
discriminant or the norm of the chosen ideal representative. -/
theorem good_family {K : Type} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰) :
    ∃ B : ℕ, ∀ R Q, Mixed.Family B R Q →
      MixedNorm.Good K Q ∧ (Ideal.absNorm J.val).Coprime (Mixed.level Q) := by
  refine ⟨Module.finrank ℚ K + (NumberField.discr K).natAbs + Ideal.absNorm J.val, ?_⟩
  intro R Q h
  constructor
  · intro q hq
    obtain ⟨hp, hbig⟩ := h.2.1 q hq
    refine ⟨hp, ?_, by omega⟩
    intro hd
    have hle := Int.natAbs_le_of_dvd_ne_zero hd (NumberField.discr_ne_zero K)
    rw [Int.natAbs_natCast] at hle
    omega
  · unfold Mixed.level
    refine Nat.Coprime.pow_right _ (Nat.Coprime.prod_right fun q hq => ?_)
    obtain ⟨hp, hbig⟩ := h.2.1 q hq
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J) hd
    omega

end MixedCone

/-! ## Kappa -/

namespace MixedCone

open NumberField MixedPartial Filter
open scoped nonZeroDivisors

/-- The qualitative ideal-counting limit forces a nonzero main term
in any estimate with a positive power saving. The smaller cutoff
exp(t)/2 puts the closed counting interval inside the open one. -/
theorem kappa_pos (K : Type*) [Field K] [NumberField K] {D ρ : ℝ} {κ : ℂ}
    (hρ : 0 < ρ)
    (hmain : ∀ t : ℝ, 0 < t →
      ‖((idealsBelow K t).card : ℂ) - κ * Real.exp t‖ ≤ D * Real.exp ((1 - ρ) * t)) :
    0 < ‖κ‖ := by
  apply norm_pos_iff.mpr
  intro hk
  let c := NumberField.dedekindZeta_residue K
  have hc : 0 < c := NumberField.dedekindZeta_residue_pos K
  have hcut : Tendsto (fun t : ℝ => Real.exp t / 2) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
  have hcount := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp hcut
  have hr : Tendsto (fun t : ℝ => ρ * t) atTop atTop := tendsto_id.const_mul_atTop hρ
  have herr := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hr).const_mul D
  rw [mul_zero] at herr
  obtain ⟨t, ht, hlow, hhigh⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((hcount.eventually_const_le (show c / 2 < c by linarith)).and
       (herr.eventually_lt_const (show 0 < c / 4 by positivity)))).exists
  let S := {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm I.val : ℝ) ≤ Real.exp t / 2}
  have he := Real.exp_pos t
  let f : S → (idealsBelow K t) := fun I => ⟨I.val, by
    apply mem_idealsBelow.mpr
    have hi : 0 < (Ideal.absNorm I.val.val : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.val)
    exact (Real.log_lt_iff_lt_exp hi).mpr (I.property.trans_lt (by linarith))⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun I : (idealsBelow K t) => I.val) h)
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := (idealsBelow K t)), Fintype.card_coe] at hcard
  change c / 2 ≤ (Nat.card S : ℝ) / (Real.exp t / 2) at hlow
  have hlo := (le_div_iff₀ (by positivity : 0 < Real.exp t / 2)).mp hlow
  have hbound := hmain t ht
  rw [hk, zero_mul, sub_zero, Complex.norm_natCast] at hbound
  change D * Real.exp (-(ρ * t)) < c / 4 at hhigh
  have hup := mul_lt_mul_of_pos_right hhigh he
  rw [mul_assoc, ← Real.exp_add, show -(ρ * t) + t = (1 - ρ) * t by ring] at hup
  linarith only [hlo, Nat.cast_le (α := ℝ) |>.mpr hcard, hbound, hup]

end MixedCone

/-! ## ConeIdeals -/

/-!
# Weighted ideal counts via the fundamental cone

For a fixed nonzero integral ideal J, multiplication by J sends the ideals
in the inverse class to the principal ideals divisible by J. Each such
principal ideal has precisely torsionOrder K generators in the cone.
-/

namespace MixedCone
noncomputable section
open NumberField mixedEmbedding fundamentalCone NumberField.Units MixedPartial
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K]

def classIdeals (J : (Ideal (𝓞 K))⁰) (t : ℝ) : Finset (Ideal (𝓞 K))⁰ :=
  (idealsBelow K t).filter fun I => ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹

def coneSet (J : (Ideal (𝓞 K))⁰) (t : ℝ) : Set J.val :=
  {x | mixedEmbedding K (x : 𝓞 K) ∈ fundamentalCone K ∧
       mixedEmbedding.norm (mixedEmbedding K (x : 𝓞 K)) < Real.exp t * (Ideal.absNorm J.val : ℝ)}

private abbrev principal (J : (Ideal (𝓞 K))⁰) (t : ℝ) :=
  {I : {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal I.val} //
    J ∣ I.val ∧ (Ideal.absNorm I.val.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ)}

private def classEquiv (J : (Ideal (𝓞 K))⁰) (t : ℝ) : ↥(classIdeals J t) ≃ principal J t :=
  calc
    _ ≃ {I : {I : (Ideal (𝓞 K))⁰ // J ∣ I} //
        Submodule.IsPrincipal I.val.val ∧
        (Ideal.absNorm I.val.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ)} :=
      (Equiv.dvd J).subtypeEquiv fun I => by
        change I ∈ classIdeals J t ↔ Submodule.IsPrincipal (J*I).val ∧ _
        have hi : 0 < (Ideal.absNorm I.val : ℝ) := by
          exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
        have hj : 0 < (Ideal.absNorm J.val : ℝ) := by
          exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
        rw [classIdeals, Finset.mem_filter, mem_idealsBelow, logNorm, Real.log_lt_iff_lt_exp hi,
          eq_inv_iff_mul_eq_one, mul_comm (ClassGroup.mk0 I), ← map_mul,
          ← ClassGroup.mk0_eq_one_iff (J*I).property]
        change _ ↔ ClassGroup.mk0 (J*I) = 1 ∧
          (Ideal.absNorm (J*I).val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ)
        rw [Submonoid.coe_mul, map_mul Ideal.absNorm, Nat.cast_mul, mul_comm (Real.exp t),
          mul_lt_mul_iff_right₀ hj, and_comm]
    _ ≃ {I : (Ideal (𝓞 K))⁰ // J ∣ I ∧ Submodule.IsPrincipal I.val ∧
        (Ideal.absNorm I.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ)} :=
      Equiv.subtypeSubtypeEquivSubtypeInter (fun I => J ∣ I)
        (fun I => Submodule.IsPrincipal I.val ∧
          (Ideal.absNorm I.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ))
    _ ≃ {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal I.val ∧ J ∣ I ∧
        (Ideal.absNorm I.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ)} :=
      Equiv.subtypeEquivRight fun _ => and_left_comm
    _ ≃ _ := (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ => Submodule.IsPrincipal I.val)
      (fun I => J ∣ I ∧ (Ideal.absNorm I.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ))).symm

private def inIntegerSet {J : (Ideal (𝓞 K))⁰} {t : ℝ} (x : coneSet J t) : integerSet K :=
  ⟨mixedEmbedding K (x.val : 𝓞 K), mem_integerSet.mpr ⟨x.property.1, x.val, rfl⟩⟩

private theorem preimage_inIntegerSet {J : (Ideal (𝓞 K))⁰} {t : ℝ} (x : coneSet J t) :
    (preimageOfMemIntegerSet (inIntegerSet x) : 𝓞 K) = x.val :=
  preimageOfMemIntegerSet_mixedEmbedding _

private def toInteger (J : (Ideal (𝓞 K))⁰) (t : ℝ) :
    coneSet J t ≃ {a : integerSet K //
      (preimageOfMemIntegerSet a : 𝓞 K) ∈ J.val ∧
      mixedEmbedding.norm a.val < Real.exp t * (Ideal.absNorm J.val : ℝ)} := by
  refine Equiv.ofBijective (fun x => ⟨inIntegerSet x, ?_, x.property.2⟩) ?_
  · rw [preimage_inIntegerSet]
    exact x.val.property
  constructor
  · intro x y h
    have he : inIntegerSet x = inIntegerSet y := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    rw [← preimage_inIntegerSet x, ← preimage_inIntegerSet y, he]
  · rintro ⟨a, ha, hb⟩
    refine ⟨⟨⟨preimageOfMemIntegerSet a, ha⟩, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · change mixedEmbedding K (preimageOfMemIntegerSet a : 𝓞 K) ∈ fundamentalCone K ∧
        mixedEmbedding.norm (mixedEmbedding K (preimageOfMemIntegerSet a : 𝓞 K)) < _
      rw [mixedEmbedding_preimageOfMemIntegerSet]
      exact ⟨a.property.1, hb⟩
    · exact mixedEmbedding_preimageOfMemIntegerSet a

private def coneEquiv (J : (Ideal (𝓞 K))⁰) (t : ℝ) :
    coneSet J t ≃ principal J t × torsion K :=
  (toInteger J t).trans (((integerSetEquiv K).subtypeEquiv
    (p := fun a => (preimageOfMemIntegerSet a : 𝓞 K) ∈ J.val ∧
      mixedEmbedding.norm a.val < Real.exp t * (Ideal.absNorm J.val : ℝ))
    (q := fun z : {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal I.val} × torsion K => J ∣ z.1.val ∧
      (Ideal.absNorm z.1.val.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ)) (fun a => by
      rw [nonZeroDivisors_dvd_iff_dvd_coe (a := J), integerSetEquiv_apply_fst,
        Ideal.dvd_span_singleton, Ideal.absNorm_span_singleton, ← intNorm_coe]
      rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun I : {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal I.val} =>
          J ∣ I.val ∧ (Ideal.absNorm I.val.val : ℝ) < Real.exp t * (Ideal.absNorm J.val : ℝ))))

private theorem coneEquiv_norm {J : (Ideal (𝓞 K))⁰} {t : ℝ} (x : coneSet J t) :
    Ideal.absNorm (coneEquiv J t x).1.val.val.val =
      (Algebra.norm ℤ (x.val : 𝓞 K)).natAbs := by
  change Ideal.absNorm ((integerSetEquiv K (inIntegerSet x)).1 : Ideal (𝓞 K)) = _
  rw [integerSetEquiv_apply_fst, Ideal.absNorm_span_singleton, preimage_inIntegerSet]

theorem coneSet_finite (J : (Ideal (𝓞 K))⁰) (t : ℝ) : (coneSet J t).Finite := by
  have : Finite (principal J t) := Finite.of_equiv _ (classEquiv J t)
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (coneEquiv J t).symm)

def conePoints (J : (Ideal (𝓞 K))⁰) (t : ℝ) : Finset J.val := (coneSet_finite J t).toFinset

theorem mem_conePoints {J : (Ideal (𝓞 K))⁰} {t : ℝ} {x : J.val} :
    x ∈ conePoints J t ↔ mixedEmbedding K (x : 𝓞 K) ∈ fundamentalCone K ∧
      mixedEmbedding.norm (mixedEmbedding K (x : 𝓞 K)) < Real.exp t * (Ideal.absNorm J.val : ℝ) :=
  (coneSet_finite J t).mem_toFinset

theorem cone_norm_ne {J : (Ideal (𝓞 K))⁰} {t : ℝ} {x : J.val}
    (hx : x ∈ conePoints J t) : Algebra.norm ℤ (x : 𝓞 K) ≠ 0 := by
  have hn := norm_pos_of_mem (mem_conePoints.mp hx).1
  rw [norm_eq_norm, ← Algebra.coe_norm_int] at hn
  intro he
  rw [he] at hn
  norm_num at hn

/-- Preserve every complex-valued weight on the norm, including the character weights. -/
theorem cone_sum (J : (Ideal (𝓞 K))⁰) (t : ℝ) (w : ℕ → ℂ) :
    (∑ x ∈ conePoints J t, w (Algebra.norm ℤ (x : 𝓞 K)).natAbs) =
      (torsionOrder K : ℂ) * ∑ I ∈ classIdeals J t, w (Ideal.absNorm J.val * Ideal.absNorm I.val) := by
  let : Fintype (torsion K) := Fintype.ofFinite _
  let : Fintype (principal J t) := Fintype.ofEquiv _ (classEquiv J t)
  let e : ↥(conePoints J t) ≃ coneSet J t := Equiv.subtypeEquivRight fun _ => mem_conePoints
  let f (z : principal J t × torsion K) := w (Ideal.absNorm z.1.val.val.val)
  rw [← Finset.sum_attach, ← Finset.sum_attach (classIdeals J t)]
  calc
    _ = ∑ z : principal J t × torsion K, f z :=
      Fintype.sum_equiv (e.trans (coneEquiv J t)) _ _ fun x => by
        exact congrArg w (coneEquiv_norm (e x)).symm
    _ = ∑ z : ↥(classIdeals J t) × torsion K,
        w (Ideal.absNorm J.val * Ideal.absNorm z.1.val.val) :=
      (Fintype.sum_equiv ((classEquiv J t).prodCongr (Equiv.refl (torsion K))) _ _ fun z => by
        change w (Ideal.absNorm J.val * Ideal.absNorm z.1.val.val) =
          w (Ideal.absNorm (J.val * z.1.val.val))
        rw [map_mul]).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
        Nat.card_eq_fintype_card]
      rfl

theorem cone_sum_char {m : ℕ} (J : (Ideal (𝓞 K))⁰) (t : ℝ) (χ : DirichletCharacter ℂ m) :
    (∑ x ∈ conePoints J t, χ ((Algebra.norm ℤ (x : 𝓞 K)).natAbs : ZMod m)) =
      (torsionOrder K : ℂ) * χ (Ideal.absNorm J.val : ZMod m) *
        ∑ I ∈ classIdeals J t, χ (Ideal.absNorm I.val : ZMod m) := by
  rw [cone_sum J t (fun n => χ (n : ZMod m)), mul_assoc]
  simp only [Nat.cast_mul, map_mul, Finset.mul_sum]

theorem cone_card (J : (Ideal (𝓞 K))⁰) (t : ℝ) :
    (conePoints J t).card = torsionOrder K * (classIdeals J t).card := by
  have h := cone_sum J t (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end
end MixedCone

/-! ## Signed -/

namespace MixedCone

open NumberField NumberField.Units MixedNorm Mixed Finset Module
open scoped nonZeroDivisors Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰)

def piece (t : ℝ) (b : Bool) : Finset J.val :=
  (conePoints J t).filter fun x =>
    0 < (if b then (1:ℤ) else -1) * Algebra.norm ℤ (x : 𝓞 K)

def fibre (t : ℝ) (b : Bool) (m : ℕ) (r : IdealResidue J.val m) : Finset J.val :=
  (piece J t b).filter fun a => (Submodule.Quotient.mk a : IdealResidue J.val m) = r

/-- A discrepancy estimate for translates of the two sign regions. -/
def Density (b : Bool) : Prop :=
  ∃ D V : ℝ, 0 < D ∧ ∀ t : ℝ, 0 < t → ∀ m : ℕ, 0 < m → ∀ r : IdealResidue J.val m,
    |((fibre J t b m r).card : ℝ) - V * Real.exp t / (m : ℝ)^(finrank ℚ K)| ≤
      D * Real.exp ((1-(finrank ℚ K:ℝ)⁻¹)*t)

theorem pieces (t : ℝ) (w : J.val → ℂ) :
    (∑ x ∈ conePoints J t, w x) =
      (∑ x ∈ piece J t true, w x) + ∑ x ∈ piece J t false, w x := by
  unfold piece
  have he : ((conePoints J t).filter fun (x : J.val) => 0 < (if false then (1:ℤ) else -1) *
      Algebra.norm ℤ (x : 𝓞 K)) = (conePoints J t).filter
      (fun (x : J.val) => ¬ 0 < (if true then (1:ℤ) else -1) * Algebra.norm ℤ (x : 𝓞 K)) := by
    refine filter_congr fun x hx => ?_
    have hn := cone_norm_ne hx
    simp
    omega
  rw [he, sum_filter_add_sum_filter_not]

theorem fibre_one (t : ℝ) (b : Bool) :
    fibre J t b 1 0 = piece J t b := by
  unfold fibre
  refine filter_true_of_mem fun x _ => ?_
  rw [Submodule.Quotient.mk_eq_zero]
  simp

private theorem sign_factor {m : ℕ} (hJ : (Ideal.absNorm J.val).Coprime m)
    (b : Bool) (t : ℝ) (χ : DirichletCharacter ℂ m)
    (x : J.val) (hx : x ∈ piece J t b) :
    χ ((Algebra.norm ℤ (x : 𝓞 K)).natAbs : ZMod m) =
      χ (((if b then (1:ℤ) else -1):ℤ) : ZMod m) *
        χ (idealNorm J.val m hJ (Submodule.Quotient.mk x)) := by
  have hr := (mem_filter.mp hx).2
  let a := Algebra.norm ℤ (x : 𝓞 K)
  have ha : (a.natAbs:ℤ) = (if b then (1:ℤ) else -1)*a := by
    change 0 < (if b then (1:ℤ) else -1)*a at hr
    cases b <;> simp at hr ⊢ <;> omega
  rw [idealNorm_mk,← map_mul]
  congr 1
  simpa only [Int.cast_natCast, Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod m)) ha

private theorem weighted_fibre {m : ℕ} [Fintype (IdealResidue J.val m)] (b : Bool) (t : ℝ)
    (v : IdealResidue J.val m → ℂ) :
    (∑ x ∈ piece J t b, v (Submodule.Quotient.mk x)) =
      ∑ r, ((fibre J t b m r).card : ℂ) * v r := by
  conv_rhs =>
    arg 2
    ext r
    rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_fiberwise_of_maps_to' (s := piece J t b) (t := univ)
    (g := fun a => (Submodule.Quotient.mk a : IdealResidue J.val m))
    (fun _ _ => mem_univ _) v).symm

private theorem cancel_sum {ι : Type} [Fintype ι] (v : ι → ℂ) (r : ι → ℕ)
    (c d : ℝ) (hz : ∑ i, v i = 0) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hr : ∀ i, |(r i:ℝ)-c| ≤ d) :
    ‖∑ i, (r i:ℂ) * v i‖ ≤ (Nat.card ι:ℝ) * d := by
  have he : (∑ i, (r i:ℂ) * v i) = ∑ i, ((r i:ℂ) - c) * v i := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, d := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans ?_
      simpa using (show ‖(((r i:ℝ)-c:ℝ):ℂ)‖ ≤ d by
        rw [Complex.norm_real,Real.norm_eq_abs]; exact hr i)
    _ = _ := by simp [Nat.card_eq_fintype_card]


private theorem vanish {Q : Finset ℕ} {m : ℕ} (hm : m = ∏ q ∈ Q, q^2)
    (hQ : Good K Q) (hj : (Ideal.absNorm J.val).Coprime m)
    [Fintype (IdealResidue J.val m)] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    (∑ r : IdealResidue J.val m, χ (idealNorm J.val m hj r)) = 0 := by
  subst m
  exact sum_char_idealNorm J.val Q hQ hj hχ

theorem piece_bound (b : Bool) (h : Density J b) :
    ∃ D : ℝ, ∃ V : ℂ, 0 < D ∧
      (∀ t : ℝ, 0 < t →
        ‖((piece J t b).card:ℂ) - V*Real.exp t‖ ≤
          D*Real.exp ((1-(finrank ℚ K:ℝ)⁻¹)*t)) ∧
      (∀ (R : ℕ) (Q : Finset ℕ), Good K Q → (Ideal.absNorm J.val).Coprime (level Q) →
        0 < level Q → (level Q:ℝ) ≤ Real.exp ((Real.log R)^8) →
        ∀ χ : DirichletCharacter ℂ (level Q), χ ≠ 1 → ∀ t : ℝ, 0 < t →
        ‖∑ x ∈ piece J t b, χ ((Algebra.norm ℤ (x : 𝓞 K)).natAbs : ZMod (level Q))‖ ≤
         D*Real.exp ((finrank ℚ K:ℝ)*(Real.log R)^8 + (1-(finrank ℚ K:ℝ)⁻¹)*t)) := by
  obtain ⟨D,V,hD,hv⟩ := h
  refine ⟨D,V,hD,?_,?_⟩
  · intro t ht
    have he := hv t ht 1 one_pos 0
    rw [fibre_one, Nat.cast_one, one_pow, div_one] at he
    simpa only [Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_mul] using
      (show ‖((((piece J t b).card:ℝ) - V*Real.exp t:ℝ):ℂ)‖ ≤ _ from
        (Complex.norm_real _).trans_le (by rw [Real.norm_eq_abs];exact he))
  · intro R Q hQ hj hm hL χ hχ t ht
    let m := level Q
    let : NeZero m := ⟨hm.ne'⟩
    let : Fintype (IdealResidue J.val m) :=
      @Fintype.ofFinite _ (idealResidue_finite J.val m hj)
    let v (r : IdealResidue J.val m) := χ (idealNorm J.val m hj r)
    have hz : ∑ r, v r = 0 :=
      vanish J (by unfold level; rw [prod_pow]) hQ hj χ hχ
    have hsum := cancel_sum v (fun r => (fibre J t b m r).card)
      (V * Real.exp t / (m:ℝ)^(finrank ℚ K)) _ hz (fun r => χ.norm_le_one _)
      (hv t ht m hm)
    rw [← weighted_fibre,card_idealResidue _ _ hj, Nat.cast_pow] at hsum
    have he : (∑ x ∈ piece J t b, χ ((Algebra.norm ℤ (x : 𝓞 K)).natAbs : ZMod m)) =
        χ (((if b then (1:ℤ) else -1):ℤ) : ZMod m) *
          ∑ x ∈ piece J t b, v (Submodule.Quotient.mk x) := by
      rw [mul_sum]
      exact sum_congr rfl (sign_factor J hj b t χ)
    rw [he,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    exact hsum.trans (character_loss hD.le hL)

end
end MixedCone

/-! ## AllClasses -/

/-!
# From each ideal class to a common estimate for the field
-/

namespace MixedCone
open NumberField MixedPartial
open scoped nonZeroDivisors Classical

/-- Group the finite sum by the ideal class, indexing each class by the
inverse class of its chosen multiplier. -/
theorem sum_classIdeals {K : Type*} [Field K] [NumberField K]
    (J : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰)
    (hJ : ∀ C, ClassGroup.mk0 (J C) = C⁻¹) (w : (Ideal (𝓞 K))⁰ → ℂ) (t : ℝ) :
    MixedPartial.count w t = ∑ C, ∑ I ∈ classIdeals (J C) t, w I := by
  simp only [MixedPartial.count, classIdeals, hJ, inv_inv]
  exact (Finset.sum_fiberwise (idealsBelow K t) (fun I => ClassGroup.mk0 I) w).symm

/-- Summing estimates over the finite class group uses a common lower bound
on the auxiliary primes and preserves the exponent of the power saving. -/
theorem all_classes (K : Type) [Field K] [NumberField K]
    (h : ∀ J : (Ideal (𝓞 K))⁰, ∃ (D : ℝ) (κ : ℂ) (B : ℕ), 0 < D ∧
      (∀ t : ℝ, 0 < t → ‖((classIdeals J t).card : ℂ) - κ * Real.exp t‖ ≤
        D * Real.exp ((1-(Module.finrank ℚ K : ℝ)⁻¹)*t)) ∧
      (∀ (R : ℕ) (Q : Finset ℕ), Mixed.Family B R Q →
        ∀ χ : DirichletCharacter ℂ (Mixed.level Q), χ ≠ 1 → ∀ t : ℝ, 0 < t →
          ‖∑ I ∈ classIdeals J t, χ (Ideal.absNorm I.val : ZMod (Mixed.level Q))‖ ≤
            D * Real.exp ((Module.finrank ℚ K : ℝ)*(Real.log R)^8 +
              (1-(Module.finrank ℚ K : ℝ)⁻¹)*t))) :
    Nonempty (Mixed.Geometry K) := by
  choose J hJ using fun C : ClassGroup (𝓞 K) => ClassGroup.mk0_surjective C⁻¹
  choose D κ B hD hmain hcancel using fun C => h (J C)
  obtain ⟨D₀,hD₀,hplain⟩ := plain_ideal K
  let M := max D₀ (∑ C, D C)
  let A := (Module.finrank ℚ K : ℝ)
  have hA : 1 ≤ A := by
    unfold A
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have ha := zero_lt_one.trans_le hA
  have hρ := inv_pos.mpr ha
  have sum_bound (w : ClassGroup (𝓞 K) → ℂ) (s : ℝ)
      (hw : ∀ C, ‖w C‖ ≤ D C * Real.exp s) :
      ‖∑ C, w C‖ ≤ M * Real.exp s := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun C _ => hw C).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hm (t : ℝ) (ht : 0 < t) :
      ‖((idealsBelow K t).card : ℂ) - (∑ C, κ C) * Real.exp t‖ ≤
        M * Real.exp ((1-A⁻¹)*t) := by
    have he := sum_classIdeals J hJ (fun _ => 1) t
    simp only [MixedPartial.count, Finset.sum_const, nsmul_eq_mul, mul_one] at he
    rw [he, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact sum_bound _ _ (fun C => hmain C t ht)
  refine ⟨{
    D := M
    ρ := A⁻¹
    κ := ∑ C, κ C
    A := A
    B := Finset.univ.sup B
    hD := hD₀.trans (le_max_left _ _)
    hρ := hρ
    hρ' := (inv_le_one₀ ha).mpr hA
    hκ := kappa_pos K hρ hm
    hA := hA
    hplain := fun t ht => (hplain t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    main := hm
    cancel := ?_}⟩
  intro R Q hF χ hχ t ht
  rw [sum_classIdeals J hJ]
  refine sum_bound _ _ (fun C => ?_)
  have hB : B C ≤ Finset.univ.sup B := Finset.le_sup (Finset.mem_univ C)
  have hFC : Mixed.Family (B C) R Q :=
    ⟨hB.trans hF.1, fun q hq => ⟨(hF.2.1 q hq).1, hB.trans_lt (hF.2.1 q hq).2⟩, hF.2.2⟩
  exact hcancel C R Q hFC χ hχ t ht

end MixedCone

/-! ## Signs -/

namespace MixedCone

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Finset
open scoped Classical

noncomputable section

variable (K : Type) [Field K] [NumberField K]

/-- The signed norm on the mixed space. Each conjugate pair contributes
the squared complex absolute value. -/
def signMap (b : Bool) (x : mixedSpace K) : ℝ :=
  (if b then (1 : ℝ) else -1) * ((∏ w, x.1 w) * ∏ w, ‖x.2 w‖ ^ 2)

theorem sign_continuous (b : Bool) : Continuous (signMap K b) := by
  unfold signMap
  fun_prop

theorem sign_nonzero (b : Bool) (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    signMap K b x ≠ 0 := by
  have hh := mixedEmbedding.norm_ne_zero_iff.mp hx
  refine mul_ne_zero (by split <;> norm_num) (mul_ne_zero
    (prod_ne_zero_iff.mpr ?_) (prod_ne_zero_iff.mpr ?_))
  · intro w _
    have h := hh w.val
    rw [normAtPlace_apply_of_isReal w.property] at h
    exact norm_ne_zero_iff.mp h
  · intro w _
    have h := hh w.val
    rw [normAtPlace_apply_of_isComplex w.property] at h
    exact pow_ne_zero _ h

theorem sign_smul (b : Bool) (x : mixedSpace K) {t : ℝ} (ht : 0 < t) :
    0 < signMap K b (t • x) ↔ 0 < signMap K b x := by
  let c := (∏ _ : {w : InfinitePlace K // IsReal w}, t) *
    ∏ _ : {w : InfinitePlace K // IsComplex w}, t ^ 2
  have hc : 0 < c := mul_pos (prod_pos fun _ _ => ht) (prod_pos fun _ _ => pow_pos ht 2)
  have he : signMap K b (t • x) = c * signMap K b x := by
    simp only [signMap, c, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      _root_.norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow, prod_mul_distrib]
    ring
  rw [he, mul_pos_iff_of_pos_left hc]

private theorem fiber (w : InfinitePlace K) :
    univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext φ
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  conv_lhs => rw [← mk_embedding w, mk_eq_iff, ComplexEmbedding.conjugate, star_involutive.eq_iff]

/-- Group the embeddings by infinite place to recover the sign of the integer norm. -/
private theorem signed_norm (a : 𝓞 K) :
    ((∏ w, (mixedEmbedding K (a : K)).1 w) *
      ∏ w, ‖(mixedEmbedding K (a : K)).2 w‖ ^ 2) = (Algebra.norm ℤ a : ℝ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (a : K)
  rw [eq_ratCast, ← Algebra.coe_norm_int, Rat.cast_intCast] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, h, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
    (fun f => f a) (fun φ => φ a) (fun _ => by simp [RingHom.equivRatAlgHom_apply])]
  rw [← prod_fiberwise univ InfinitePlace.mk (fun φ => φ (a : K)),
    InfinitePlace.prod_eq_prod_mul_prod, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_prod]
  congr 1
  · refine prod_congr rfl fun w _ => ?_
    rw [fiber K, ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp w.property),
      insert_eq_of_mem (mem_singleton_self _), prod_singleton, mixedEmbedding_apply_isReal,
      embedding_of_isReal_apply]
  · refine prod_congr rfl fun w _ => ?_
    have hw : w.val.embedding ≠ ComplexEmbedding.conjugate w.val.embedding := by
      rw [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← InfinitePlace.isReal_iff]
      exact not_isReal_iff_isComplex.mpr w.property
    rw [fiber K, prod_pair hw, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj',
      mixedEmbedding_apply_isComplex, Complex.ofReal_pow]

theorem sign_integer (b : Bool) (a : 𝓞 K) :
    0 < signMap K b (mixedEmbedding K (a : K)) ↔
      0 < (if b then (1 : ℤ) else -1) * Algebra.norm ℤ a := by
  rw [signMap, signed_norm]
  cases b <;> simp

theorem scaled_mem (b : Bool) (x : mixedSpace K) {s : ℝ} (hs : 0 < s) :
    (∃ u : mixedSpace K, (u ∈ fundamentalCone K ∧ mixedEmbedding.norm u < 1 ∧
      0 < signMap K b u) ∧ s • u = x) ↔
    x ∈ fundamentalCone K ∧ mixedEmbedding.norm x < s ^ (Module.finrank ℚ K) ∧
      0 < signMap K b x := by
  have scale (u : mixedSpace K) :
      (s • u ∈ fundamentalCone K ∧ mixedEmbedding.norm (s • u) < s ^ (Module.finrank ℚ K) ∧
        0 < signMap K b (s • u)) ↔
      (u ∈ fundamentalCone K ∧ mixedEmbedding.norm u < 1 ∧ 0 < signMap K b u) := by
    rw [fundamentalCone.smul_mem_iff_mem hs.ne', mixedEmbedding.norm_smul, abs_of_pos hs,
      mul_lt_iff_lt_one_right (pow_pos hs _), sign_smul K b u hs]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (scale u).mpr hu
  · intro hx
    refine ⟨s⁻¹ • x, (scale _).mp ?_, smul_inv_smul₀ hs.ne' x⟩
    rwa [smul_inv_smul₀ hs.ne']

end

end MixedCone

/-! ## LatticeBound -/

/-! A lattice counting bound from a Lipschitz parametrization of the frontier.
The sets being counted need not be closed, open or measurable. -/

namespace MixedLattice

open MeasureTheory Set
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The point at the lower corner of the lattice cell. -/
def point (z : Fin n → ℤ) : Fin n → ℝ := fun i => z i

/-- Index of the half-open unit cell containing a point. -/
noncomputable def index (x : Fin n → ℝ) : Fin n → ℤ := fun i => ⌊x i⌋

def cell (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico (z i : ℝ) (z i + 1)

def points (s : Set (Fin n → ℝ)) : Set (Fin n → ℤ) := {z | point z ∈ s}

def boundary (s : Set (Fin n → ℝ)) : Set (Fin n → ℤ) := index '' frontier s

@[simp] theorem index_point (z : Fin n → ℤ) : index (point z) = z := by
  ext i
  simp [index, point]

theorem mem_cell {x : Fin n → ℝ} {z : Fin n → ℤ} : x ∈ cell z ↔ index x = z := by
  simp only [cell, mem_univ_pi, Set.mem_Ico, index, funext_iff, Int.floor_eq_iff]

theorem finite_indices {s : Set (Fin n → ℝ)} (hs : Bornology.IsBounded s) :
    (index '' s).Finite := by
  obtain ⟨a, ha⟩ := hs.bddBelow
  obtain ⟨b, hb⟩ := hs.bddAbove
  apply (Set.finite_Icc (index a) (index b)).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨fun i => Int.floor_mono (ha hx i), fun i => Int.floor_mono (hb hx i)⟩

theorem points_finite {s : Set (Fin n → ℝ)} (hs : Bornology.IsBounded s) :
    (points s).Finite :=
  (finite_indices hs).subset fun z hz => ⟨point z, hz, index_point z⟩

theorem boundary_finite {s : Set (Fin n → ℝ)} (hs : Bornology.IsBounded s) :
    (boundary s).Finite :=
  finite_indices (hs.closure.subset frontier_subset_closure)

/-- A connected cell that meets the set and its complement meets its frontier. -/
private theorem crossing {s : Set (Fin n → ℝ)} {z : Fin n → ℤ}
    {x y : Fin n → ℝ} (hx : x ∈ cell z) (hy : y ∈ cell z)
    (hxs : x ∈ s) (hys : y ∉ s) : z ∈ boundary s := by
  have hc : Convex ℝ (cell z) := convex_pi fun _ _ => convex_Ico _ _
  by_contra h
  have hin (w : Fin n → ℝ) (hw : w ∈ cell z) (hws : w ∈ closure s) : w ∈ interior s := by
    by_contra hw'
    exact h ⟨w, ⟨hws, hw'⟩, mem_cell.mp hw⟩
  have hsub : cell z ⊆ interior s ∪ (closure s)ᶜ := by
    intro w hw
    by_cases hw' : w ∈ closure s
    · exact Or.inl (hin w hw hw')
    · exact Or.inr hw'
  obtain ⟨w, _, hwi, hwc⟩ := hc.isPreconnected _ _ isOpen_interior isClosed_closure.isOpen_compl
    hsub ⟨x, hx, hin x hx (subset_closure hxs)⟩
      ⟨y, hy, fun hy' => hys (interior_subset (hin y hy hy'))⟩
  exact hwc (subset_closure (interior_subset hwi))

private def tiles (S : Set (Fin n → ℤ)) : Set (Fin n → ℝ) := ⋃ z ∈ S, cell z

private theorem mem_tiles {S : Set (Fin n → ℤ)} {x : Fin n → ℝ} :
    x ∈ tiles S ↔ index x ∈ S := by
  simp [tiles, mem_cell]

private theorem volume_tiles {S : Set (Fin n → ℤ)} (hS : S.Finite) :
    volume (tiles S) = S.ncard := by
  classical
  have hvol (z : Fin n → ℤ) : volume (cell z) = 1 := by
    simp [cell, volume_pi_pi, Real.volume_Ico]
  have hm (z : Fin n → ℤ) : MeasurableSet (cell z) :=
    (measurableSet_pi Set.countable_univ).mpr (Or.inl fun _ _ => measurableSet_Ico)
  have hd : Set.PairwiseDisjoint (↑hS.toFinset : Set (Fin n → ℤ)) cell := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij ((mem_cell.mp hi).symm.trans (mem_cell.mp hj))
  have he : tiles S = ⋃ z ∈ hS.toFinset, cell z := by simp [tiles]
  rw [he, measure_biUnion_finset hd (fun z _ => hm z)]
  simp [hvol, Set.ncard_eq_toFinset_card S hS]

/-- The lattice count differs from volume by at most the number of half-open
unit cells meeting the frontier. -/
theorem discrepancy {s : Set (Fin n → ℝ)} (hs : Bornology.IsBounded s) :
    |((points s).ncard : ℝ) - volume.real s| ≤ (boundary s).ncard := by
  have ha : tiles (points s) ⊆ s ∪ tiles (boundary s) := by
    intro x hx
    by_cases hxs : x ∈ s
    · exact Or.inl hxs
    · exact Or.inr (mem_tiles.mpr (crossing (mem_cell.mpr (index_point (index x)))
        (mem_cell.mpr rfl) (mem_tiles.mp hx) hxs))
  have hb : s ⊆ tiles (points s) ∪ tiles (boundary s) := by
    intro x hx
    by_cases hxs : point (index x) ∈ s
    · exact Or.inl (mem_tiles.mpr hxs)
    · exact Or.inr (mem_tiles.mpr (crossing (mem_cell.mpr rfl)
        (mem_cell.mpr (index_point (index x))) hx hxs))
  have hA := volume_tiles (points_finite hs)
  have hB := volume_tiles (boundary_finite hs)
  have hAf : volume (tiles (points s)) < ∞ := by rw [hA]; finiteness
  have hBf : volume (tiles (boundary s)) < ∞ := by rw [hB]; finiteness
  have h₁ := (measureReal_mono ha (measure_union_lt_top (hs.measure_lt_top (μ := volume)) hBf).ne).trans
    (measureReal_union_le _ _)
  have h₂ := (measureReal_mono hb (measure_union_lt_top hAf hBf).ne).trans
    (measureReal_union_le _ _)
  simp only [measureReal_def, hA, hB, ENNReal.toReal_natCast] at h₁ h₂ ⊢
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The closed parameter box for each boundary chart. -/
def unitBox (d : ℕ) : Set (Fin d → ℝ) := Set.Icc 0 1

private noncomputable def grid (M : ℕ) (a : Fin n → Fin (M + 1)) : Fin n → ℝ :=
  fun i => (a i : ℕ) / (M : ℝ)

private theorem grid_approx {M : ℕ} (hM : 0 < M) {x : Fin n → ℝ} (hx : x ∈ unitBox n) :
    ∃ a : Fin n → Fin (M + 1), grid M a ∈ unitBox n ∧ dist x (grid M a) ≤ 1 / (M : ℝ) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  let a : Fin n → Fin (M + 1) := fun i => ⟨⌊x i * (M : ℝ)⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (mul_le_of_le_one_left hMr.le (hx.2 i)))⟩
  have hle (i : Fin n) : grid M a i ≤ x i := by
    apply (div_le_iff₀ hMr).mpr
    exact Nat.floor_le (mul_nonneg (hx.1 i) hMr.le)
  refine ⟨a, ⟨fun i => by change 0 ≤ (a i : ℕ) / (M : ℝ); positivity,
    fun i => (hle i).trans (hx.2 i)⟩, ?_⟩
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / M)).mpr
  intro i
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle i)), sub_le_iff_le_add,
    grid, ← add_div, le_div_iff₀ hMr, add_comm]
  exact (Nat.lt_floor_add_one _).le

/-- At distance at most one in sup norm, the cell indices differ by at most
one in each coordinate. -/
private theorem index_near {y z : Fin n → ℝ} (h : dist y z ≤ 1) :
    ∃ b : Fin n → Fin 3, index y = fun i => index z i + (b i : ℕ) - 1 := by
  have hb (i : Fin n) : ∃ b : Fin 3, index y i = index z i + (b : ℕ) - 1 := by
    have hd := (dist_le_pi_dist y z i).trans h
    rw [Real.dist_eq, abs_le] at hd
    have hy := Int.floor_mono (show y i ≤ z i + 1 by linarith)
    have hz := Int.floor_mono (show z i ≤ y i + 1 by linarith)
    rw [Int.floor_add_one] at hy hz
    unfold index
    refine ⟨⟨(⌊y i⌋ - ⌊z i⌋ + 1).toNat, by omega⟩, ?_⟩
    dsimp
    omega
  choose b hb' using hb
  exact ⟨b, funext hb'⟩

variable {d : ℕ} {ι : Type*} [Fintype ι] {L : ℝ≥0}
  {s : Set (Fin n → ℝ)} {f : ι → (Fin d → ℝ) → Fin n → ℝ}

/-- Cover parameter space by a grid of mesh at most 1/L. Each grid point
then accounts for at most three cell indices per target coordinate. -/
theorem boundary_le_grid (hcover : frontier s ⊆ ⋃ i, f i '' unitBox d)
    (hlip : ∀ i, LipschitzOnWith L (f i) (unitBox d)) (M : ℕ)
    (hM : 0 < M) (hLM : (L : ℝ) ≤ M) :
    (boundary s).ncard ≤ Fintype.card ι * ((M + 1) ^ d * 3 ^ n) := by
  classical
  let C := ι × (Fin d → Fin (M + 1)) × (Fin n → Fin 3)
  let code (c : C) : Fin n → ℤ := fun j =>
    index (f c.1 (grid M c.2.1)) j + (c.2.2 j : ℕ) - 1
  have hsub : boundary s ⊆ code '' Set.univ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp (hcover hy)
    obtain ⟨a, ha, hdist⟩ := grid_approx hM hx
    have hd : dist (f i x) (f i (grid M a)) ≤ 1 := by
      calc
        _ ≤ (L : ℝ) * dist x (grid M a) := (hlip i).dist_le_mul _ hx _ ha
        _ ≤ (M : ℝ) * (1 / M) := by gcongr
        _ = 1 := mul_one_div_cancel (by positivity : (M : ℝ) ≠ 0)
    obtain ⟨b, hb⟩ := index_near hd
    exact ⟨(i, a, b), Set.mem_univ _, hb.symm⟩
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le (f := code) Set.finite_univ).trans ?_)
  simp [C, Nat.card_eq_fintype_card]

/-- A Lipschitz frontier of dimension d incurs an error of order (1+L)^d. -/
theorem discrepancy_lipschitz (hs : Bornology.IsBounded s)
    (hcover : frontier s ⊆ ⋃ i, f i '' unitBox d)
    (hlip : ∀ i, LipschitzOnWith L (f i) (unitBox d)) :
    |((points s).ncard : ℝ) - volume.real s| ≤
      (Fintype.card ι : ℝ) * (((L : ℝ) + 3) ^ d * 3 ^ n) := by
  let M := ⌈(L : ℝ)⌉₊ + 1
  have hLM : (L : ℝ) ≤ M := (Nat.le_ceil _).trans (by dsimp [M]; push_cast; linarith)
  refine (discrepancy hs).trans ?_
  have hb := Nat.cast_le (α := ℝ) |>.mpr (boundary_le_grid hcover hlip M (by omega) hLM)
  refine hb.trans ?_
  push_cast
  have hM : (M : ℝ) + 1 ≤ (L : ℝ) + 3 := by
    dsimp [M]
    push_cast
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by positivity)]
  gcongr

section Affine

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃L[ℝ] (Fin n → ℝ)) {U : Set E}

/-- Integer coordinate vectors whose lattice points belong to xU + t. -/
def shiftedPoints (U : Set E) (x : ℝ) (t : E) : Set (Fin n → ℤ) :=
  {z | ∃ u ∈ U, x • u + t = e.symm (point z)}

private noncomputable def affine (x : ℝ) (t u : E) : Fin n → ℝ := x • e u + e t

private theorem affine_lipschitz (x : ℝ) (t : E) :
    LipschitzWith (‖x‖₊ * ‖e.toContinuousLinearMap‖₊) (affine e x t) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [affine, affine, dist_add_right, dist_smul₀, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.lipschitz.dist_le_mul u v) (norm_nonneg x)

private theorem shiftedPoints_eq (U : Set E) (x : ℝ) (t : E) :
    shiftedPoints e U x t = points (affine e x t '' U) := by
  ext z
  change (∃ u ∈ U, x • u + t = e.symm (point z)) ↔ ∃ u ∈ U, affine e x t u = point z
  simp only [← e.injective.eq_iff, e.apply_symm_apply, map_add, map_smul, affine]

theorem shiftedPoints_finite (hU : Bornology.IsBounded U) (x : ℝ) (t : E) :
    (shiftedPoints e U x t).Finite := by
  rw [shiftedPoints_eq]
  exact points_finite ((affine_lipschitz e x t).isBounded_image hU)

private theorem volume_affine (U : Set E) {x : ℝ} (hx : 0 < x) (t : E) :
    volume.real (affine e x t '' U) = x ^ n * volume.real (e '' U) := by
  have he : affine e x t '' U = (fun y => y + e t) '' (x • (e '' U)) := by
    rw [← Set.image_smul, Set.image_image, Set.image_image]
    rfl
  rw [measureReal_def, he, Set.image_add_right, measure_preimage_add_right,
    volume.addHaar_smul_of_nonneg hx.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [measureReal_def]

/-- The lattice estimate is uniform in the translation and in the positive
scale. Its constant depends only on the choice of coordinates and the charts. -/
theorem uniform {g : ι → (Fin d → ℝ) → E} (hU : Bornology.IsBounded U)
    (hcover : frontier U ⊆ ⋃ i, g i '' Set.Icc 0 1)
    (hlip : ∀ i, LipschitzOnWith L (g i) (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ t : E,
      |((shiftedPoints e U x t).ncard : ℝ) - x ^ n * volume.real (e '' U)| ≤
        C * (1 + x) ^ d := by
  let A := ‖e.toContinuousLinearMap‖ * (L : ℝ)
  let B := (Fintype.card ι : ℝ) * ((A + 3) ^ d * 3 ^ n)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro x hx t
  let H := (e.toHomeomorph.trans (Homeomorph.smulOfNeZero x hx.ne')).trans
    (Homeomorph.addRight (e t))
  have he : affine e x t '' frontier U = frontier (affine e x t '' U) := H.image_frontier U
  have hc : frontier (affine e x t '' U) ⊆ ⋃ i, (affine e x t ∘ g i) '' unitBox d := by
    rw [← he]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp (hcover hy)
    exact Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩
  have h := affine_lipschitz e x t
  have hb := discrepancy_lipschitz (h.isBounded_image hU) hc
    (fun i => h.comp_lipschitzOnWith (hlip i))
  rw [volume_affine e U hx, NNReal.coe_mul, NNReal.coe_mul, coe_nnnorm, coe_nnnorm,
    Real.norm_eq_abs, abs_of_pos hx, mul_assoc x] at hb
  rw [shiftedPoints_eq]
  refine hb.trans ?_
  have hj : x * A + 3 ≤ (A + 3) * (1 + x) := by nlinarith
  calc
    (Fintype.card ι : ℝ) * ((x * A + 3) ^ d * 3 ^ n)
        ≤ (Fintype.card ι : ℝ) * (((A + 3) * (1 + x)) ^ d * 3 ^ n) := by gcongr
    _ = B * (1 + x) ^ d := by rw [mul_pow]; unfold B; ring
    _ ≤ (B + 1) * (1 + x) ^ d := by gcongr; linarith

end Affine

end MixedLattice

/-! ## ConeCharts -/

/-!
# Lipschitz charts on the truncated fundamental cone
-/

namespace MixedCone
noncomputable section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem Set
open scoped Classical NNReal Real

variable {K : Type} [Field K] [NumberField K]

/-- The norm cutoff is strict. A positive constant h selects the whole cone,
while a signed product of the real coordinates selects a norm sign. -/
def region (h : mixedSpace K → ℝ) : Set (mixedSpace K) :=
  {x | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x < 1 ∧ 0 < h x}

private theorem region_sub (h : mixedSpace K → ℝ) : region h ⊆ normLeOne K :=
  fun _ hx => ⟨hx.1, hx.2.1.le⟩

theorem region_bounded (h : mixedSpace K → ℝ) : Bornology.IsBounded (region h) :=
  (isBounded_normLeOne K).subset (region_sub h)

private theorem frontier_params (h : mixedSpace K → ℝ) (hc : Continuous h)
    (hn : ∀ x, mixedEmbedding.norm x ≠ 0 → h x ≠ 0)
    {x : mixedSpace K} (hx : x ∈ frontier (region h)) :
    x = 0 ∨ ∃ y ∈ closure (paramSet K), y ∉ interior (paramSet K) ∧
      expMapBasis y = normAtAllPlaces x := by
  have hcl : x ∈ closure (region h) := hx.1
  have hmem : normAtAllPlaces x ∈ compactSet K := closure_normLeOne_subset K
    (closure_mono (region_sub h) hcl)
  rw [compactSet_eq_union] at hmem
  rcases hmem with ⟨y,hy,he⟩ | hz
  · right
    refine ⟨y,hy,?_,he⟩
    intro hi
    have hnorm : mixedEmbedding.norm x = Real.exp (y w₀) ^ Module.finrank ℚ K := by
      rw [← norm_normAtAllPlaces, ← he, norm_expMapBasis]
    have hsign : 0 ≤ h x := closure_minimal
      (show region h ⊆ {z | 0 ≤ h z} from fun _ hz => hz.2.2.le)
      (isClosed_le continuous_const hc) hcl
    have hstrict : 0 < h x := hsign.lt_of_ne
      (hn x (by rw [hnorm]; positivity)).symm
    have hlt : mixedEmbedding.norm x < 1 := by
      rw [hnorm]
      have hy₀ : y w₀ < 0 := by
        rw [interior_paramSet, mem_univ_pi] at hi
        simpa using hi w₀
      exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hy₀)
        (Module.finrank_pos.ne')
    have hinside : x ∈ interior (normLeOne K) :=
      subset_interior_normLeOne K ⟨y,hi,he⟩
    have ho : IsOpen (interior (normLeOne K) ∩ {z | mixedEmbedding.norm z < 1} ∩
        {z | 0 < h z}) :=
      (isOpen_interior.inter (isOpen_lt (mixedEmbedding.continuous_norm K)
        continuous_const)).inter (isOpen_lt continuous_const hc)
    exact hx.2 (interior_maximal (s := region h)
      (fun z hz => ⟨(mem_normLeOne.mp (interior_subset hz.1.1)).1, hz.1.2, hz.2⟩)
      ho ⟨⟨hinside,hlt⟩,hstrict⟩)
  · left
    change normAtAllPlaces x = 0 at hz
    exact forall_normAtPlace_eq_zero_iff.mp fun w => congrFun hz w

abbrev Angles (K : Type) [Field K] := {w : InfinitePlace K // IsComplex w}
abbrev Signs (K : Type) [Field K] := {w : InfinitePlace K // IsReal w} → Bool
abbrev Coord (K : Type) [Field K] := InfinitePlace K ⊕ Angles K

private lemma card_coord (K : Type) [Field K] [NumberField K] :
    Fintype.card (Coord K) = Module.finrank ℚ K := by
  rw [Fintype.card_sum, card_eq_nrRealPlaces_add_nrComplexPlaces, ← card_add_two_mul_card_eq_rank]
  change nrRealPlaces K + nrComplexPlaces K + nrComplexPlaces K =
    nrRealPlaces K + 2 * nrComplexPlaces K
  omega

private def eraseEquiv (i : Coord K) :
    {j : Coord K // j ≠ i} ≃ Fin (Module.finrank ℚ K - 1) :=
  Fintype.equivFinOfCardEq (by
    rw [show Fintype.card {j : Coord K // j ≠ i} =
      Fintype.card (Coord K) - Fintype.card {j : Coord K // j = i} from
      Fintype.card_subtype_compl (· = i), card_coord]
    simp)


private def base (x : Coord K → ℝ) : realSpace K := fun w =>
  if w = w₀ then 0 else x (.inl w)

private def radial (x : Coord K → ℝ) (w : InfinitePlace K) : ℝ :=
  x (.inl w₀) * expMapBasis (base x) w

private def full (σ : Signs K) (x : Coord K → ℝ) : mixedSpace K :=
  (fun w => (if σ w then 1 else -1) * radial x w.val,
   fun w => (radial x w.val : ℂ) * Complex.exp (((2*π*x (.inr w)-π : ℝ) : ℂ) * Complex.I))

private lemma radial_smooth (w : InfinitePlace K) :
    ContDiff ℝ 1 (fun x : Coord K → ℝ => radial x w) := by
  have hb : ContDiff ℝ 1 (base (K := K)) := by
    apply contDiff_pi.mpr
    intro i
    unfold base
    split
    · exact contDiff_const
    · exact contDiff_apply ℝ ℝ _
  have hb' := (completeBasis K).equivFunL.symm.contDiff.comp hb
  simp only [radial, expMapBasis_apply, expMap_apply]
  exact (contDiff_apply ℝ ℝ _).mul
    (ContDiff.exp (contDiff_const.mul (contDiff_pi.mp hb' w)))

private lemma full_smooth (σ : Signs K) : ContDiff ℝ 1 (full σ) := by
  unfold full
  refine ContDiff.prodMk (contDiff_pi.mpr fun w => ?_) (contDiff_pi.mpr fun w => ?_)
  · exact contDiff_const.mul (radial_smooth _)
  · refine (Complex.ofRealCLM.contDiff.comp (radial_smooth w.val)).mul
      (ContDiff.cexp (ContDiff.mul ?_ contDiff_const))
    exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (contDiff_apply ℝ ℝ _)).sub contDiff_const)

private def fill (i : Coord K) (c : Bool) (x : Fin (Module.finrank ℚ K - 1) → ℝ)
    (j : Coord K) : ℝ :=
  if h : j = i then if c then 1 else 0 else x (eraseEquiv i ⟨j,h⟩)

private lemma fill_smooth (i : Coord K) (c : Bool) : ContDiff ℝ 1 (fill i c) := by
  apply contDiff_pi.mpr
  intro j
  unfold fill
  split
  · exact contDiff_const
  · exact contDiff_apply ℝ ℝ _

private lemma fill_exists {y : Coord K → ℝ} (hy : y ∈ Icc 0 1) {i : Coord K}
    (h : y i = 0 ∨ y i = 1) :
    ∃ c : Bool, ∃ x ∈ Icc (0 : Fin (Module.finrank ℚ K - 1) → ℝ) 1, fill i c x = y := by
  let x : Fin (Module.finrank ℚ K - 1) → ℝ := fun j => y ((eraseEquiv i).symm j).val
  have hx : x ∈ Icc 0 1 := ⟨fun j => hy.1 _, fun j => hy.2 _⟩
  have he (c : Bool) (hc : (if c then (1:ℝ) else 0) = y i) : fill i c x = y := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa [fill] using hc
    · simp [fill,hj,x]
  rcases h with h | h
  · exact ⟨false,x,hx,he false h.symm⟩
  · exact ⟨true,x,hx,he true h.symm⟩


private def pack (x : mixedSpace K) (y : realSpace K) : Coord K → ℝ
  | .inl i => if i = w₀ then Real.exp (y i) else y i
  | .inr i => ((x.2 i).arg + π) / (2*π)

private lemma pack_cube (x : mixedSpace K) {y : realSpace K} (hy : y ∈ closure (paramSet K)) :
    pack x y ∈ Icc 0 1 := by
  rw [closure_paramSet, mem_univ_pi] at hy
  have he (j : Coord K) : pack x y j ∈ Icc (0:ℝ) 1 := by
    cases j with
    | inl i =>
      have hi := hy i
      by_cases h : i = w₀
      · rw [if_pos h] at hi
        rw [pack, if_pos h]
        exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr hi⟩
      · simpa only [pack, if_neg h] using hi
    | inr i =>
      rw [pack]
      exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (x.2 i)]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [Complex.arg_le_pi (x.2 i)])⟩
  exact ⟨fun j => (he j).1, fun j => (he j).2⟩

private lemma pack_face (x : mixedSpace K) {y : realSpace K} (hy : y ∈ closure (paramSet K))
    (hny : y ∉ interior (paramSet K)) :
    ∃ i, pack x y i = 0 ∨ pack x y i = 1 := by
  by_contra! h
  apply hny
  rw [closure_paramSet, mem_univ_pi] at hy
  rw [interior_paramSet, mem_univ_pi]
  intro j
  have hc := hy j
  have he := h (.inl j)
  by_cases hj : j = w₀
  · rw [if_pos hj] at hc ⊢
    simp only [pack, if_pos hj] at he
    exact lt_of_le_of_ne (show y j ≤ 0 from hc) (fun h => he.2 (by rw [h, Real.exp_zero]))
  · rw [if_neg hj] at hc ⊢
    simp only [pack, if_neg hj] at he
    exact ⟨lt_of_le_of_ne hc.1 he.1.symm, lt_of_le_of_ne hc.2 he.2⟩

private lemma radial_pack (x : mixedSpace K) (y : realSpace K) (w : InfinitePlace K) :
    radial (pack x y) w = expMapBasis y w := by
  have hb : base (pack x y) = fun i => if i = w₀ then 0 else y i := by
    funext i
    by_cases hi : i = w₀ <;> simp [base, pack, hi]
  rw [radial, hb, pack, if_pos rfl]
  exact (congrFun (expMapBasis_apply'' y) w).symm

private lemma full_pack {x : mixedSpace K} {y : realSpace K} (hy : expMapBasis y = normAtAllPlaces x) :
    ∃ σ : Signs K, full σ (pack x y) = x := by
  refine ⟨fun w => decide (0 ≤ x.1 w), Prod.ext ?_ ?_⟩
  · funext w
    unfold full
    change (if decide (0 ≤ x.1 w) then (1:ℝ) else -1) * radial _ _ = _
    rw [radial_pack, hy, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.property,
      Real.norm_eq_abs]
    by_cases h : 0 ≤ x.1 w
    · simp [h,abs_of_nonneg h]
    · simp [h,abs_of_neg (lt_of_not_ge h)]
  · funext w
    have he : 2*π * pack x y (.inr w) - π = (x.2 w).arg := by
      rw [pack, mul_div_cancel₀ _ (by positivity : 2*π ≠ 0), add_sub_cancel_right]
    unfold full
    change (radial _ _ : ℂ) * Complex.exp (((2*π*pack x y (.inr w) - π : ℝ) : ℂ) * Complex.I) = _
    rw [radial_pack, hy, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.property,
      he, Complex.norm_mul_exp_arg_mul_I]


/-- The free coordinates run over faces of a closed unit cube. The first
radial parameter is exp(y₀), so the chart also extends smoothly to the
vertex at radius zero. Signs and angular choices cover all the fibers of
the absolute-value map, including points on a complex argument cut. -/
theorem charts (h : mixedSpace K → ℝ) (hc : Continuous h)
    (hn : ∀ x, mixedEmbedding.norm x ≠ 0 → h x ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ℝ≥0)
      (f : ι → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K),
      frontier (region h) ⊆ ⋃ i, f i '' Icc 0 1 ∧
      ∀ i, LipschitzOnWith L (f i) (Icc 0 1) := by
  let ι := Coord K × Bool × Signs K
  let f := fun i : ι => full i.2.2 ∘ fill i.1 i.2.1
  have hs (i : ι) : ContDiff ℝ 1 (f i) :=
    (full_smooth i.2.2).comp (fill_smooth i.1 i.2.1)
  have hlip (i : ι) : ∃ L, LipschitzOnWith L (f i) (Icc 0 1) :=
    (hs i).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  choose L hL using hlip
  refine ⟨ι, inferInstance, Finset.univ.sup L, f, ?_,
    fun i => (hL i).weaken (Finset.le_sup (f := L) (Finset.mem_univ i))⟩
  intro x hx
  rcases frontier_params h hc hn hx with hx₀ | ⟨y, hy, hn, he⟩
  · subst x
    let i : Coord K := .inl w₀
    obtain ⟨c,z,hz,he⟩ := fill_exists (i := i) (y := 0) ⟨le_rfl, zero_le_one⟩ (Or.inl rfl)
    refine mem_iUnion.mpr ⟨(i,c,fun _ => true), z, hz, ?_⟩
    change full _ (fill i c z) = 0
    rw [he]
    simp [full, radial]
    exact ⟨rfl,rfl⟩
  · obtain ⟨i, hi⟩ := pack_face x hy hn
    obtain ⟨c,z,hz,hf⟩ := fill_exists (pack_cube x hy) hi
    obtain ⟨σ,hσ⟩ := full_pack he
    refine mem_iUnion.mpr ⟨(i,c,σ), z, hz, ?_⟩
    change full σ (fill i c z) = x
    rw [hf, hσ]

end
end MixedCone

/-! ## IdealBasis -/

/-! Coordinates for an integral ideal in the mixed embedding. -/

namespace MixedCone

open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors

/-- A basis of the mixed embedding of an integral ideal gives simultaneous
real coordinates in the ambient space and integer coordinates on the ideal. -/
theorem ideal_basis {K : Type} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰) :
    ∃ (e : mixedEmbedding.mixedSpace K ≃L[ℝ] (Fin (Module.finrank ℚ K) → ℝ))
      (v : J.val ≃ₗ[ℤ] (Fin (Module.finrank ℚ K) → ℤ)),
      ∀ a : J.val, mixedEmbedding K (a : 𝓞 K) = e.symm (MixedLattice.point (v a)) := by
  classical
  let B := fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J)
  let b := B.reindex (Fintype.equivFinOfCardEq
    ((finrank_eq_card_basis B).symm.trans (mixedEmbedding.finrank K)))
  let L := Submodule.span ℤ (Set.range b)
  have hL (x : mixedSpace K) : x ∈ L ↔ ∃ a : J.val, mixedEmbedding K (a : 𝓞 K) = x := by
    unfold L b B
    rw [Basis.range_reindex, mem_span_fractionalIdealLatticeBasis]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y ∈ (J.val : FractionalIdeal (𝓞 K)⁰ K) at hy
      obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, FractionalIdeal.mem_coeIdeal_of_mem _ a.property, rfl⟩
  let f : J.val →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap.comp
      (J.val.subtype.restrictScalars ℤ)
  let g := f.codRestrict L fun a => (hL _).mpr ⟨a, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a a' h
      apply Subtype.ext
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      apply mixedEmbedding_injective K
      exact congrArg Subtype.val h
    · intro x
      obtain ⟨a, ha⟩ := (hL x.val).mp x.property
      exact ⟨a, Subtype.ext ha⟩
  let e := b.equivFun.toContinuousLinearEquiv
  let v := (LinearEquiv.ofBijective g hg).trans (b.restrictScalars ℤ).equivFun
  refine ⟨e, v, fun a => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  funext i
  exact (b.restrictScalars_repr_apply ℤ (g a) i).symm

end MixedCone

/-! ## IdealShift -/

/-! Each additive residue class of an ideal corresponds to a translate of
the integer lattice in the coordinates supplied by the ideal basis. -/

namespace MixedCone

open NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors Classical Pointwise

/-- Count a residue class by dividing the dilation by the modulus and translating
by the negative of a representative divided by that modulus. -/
theorem ideal_shift {K : Type} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰)
    (e : mixedSpace K ≃L[ℝ] (Fin (Module.finrank ℚ K) → ℝ))
    (v : J.val ≃ₗ[ℤ] (Fin (Module.finrank ℚ K) → ℤ))
    (hbasis : ∀ a : J.val, mixedEmbedding K (a : 𝓞 K) = e.symm (MixedLattice.point (v a)))
    (U : Set (mixedSpace K)) (s : ℝ) (S : Finset J.val)
    (hS : ∀ a : J.val, a ∈ S ↔ ∃ u ∈ U, s • u = mixedEmbedding K (a : 𝓞 K))
    (m : ℕ) (hm : 0 < m) (r : MixedNorm.IdealResidue J.val m) :
    ∃ t : mixedSpace K,
      (S.filter fun a => (Submodule.Quotient.mk a : MixedNorm.IdealResidue J.val m) = r).card =
        (MixedLattice.shiftedPoints e U (s / m) t).ncard := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  let F : J.val →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap.comp
      (J.val.subtype.restrictScalars ℤ)
  let t := -((m : ℝ)⁻¹ • F a)
  let f := fun z : Fin (Module.finrank ℚ K) → ℤ => (m : ℤ) • v.symm z + a
  have hinj : Function.Injective f := by
    intro z w h
    have h' := congrArg v (add_right_cancel h)
    rw [map_smul, map_smul, v.apply_symm_apply, v.apply_symm_apply] at h'
    funext i
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℤ) ≠ 0) (congrFun h' i)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmem (z : Fin (Module.finrank ℚ K) → ℤ) :
      f z ∈ S ↔ z ∈ MixedLattice.shiftedPoints e U (s / m) t := by
    have hb : F (v.symm z) = e.symm (MixedLattice.point z) := by
      have hx := hbasis (v.symm z)
      rw [v.apply_symm_apply] at hx
      exact hx
    rw [hS]
    change (∃ u ∈ U, s • u = F ((m : ℤ) • v.symm z + a)) ↔
      ∃ u ∈ U, (s / (m : ℝ)) • u + t = e.symm (MixedLattice.point z)
    rw [map_add, map_smul, hb, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    rw [← sub_eq_iff_eq_add, ← inv_smul_eq_iff₀ hm', smul_sub, smul_smul, div_eq_inv_mul,
      sub_eq_add_neg]
  refine ⟨t, ?_⟩
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext b
  rw [Finset.mem_coe, Finset.mem_filter, Submodule.Quotient.eq,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨hb, y, _, hy⟩
    have he : f (v y) = b := by simp only [f, v.symm_apply_apply, hy, sub_add_cancel]
    exact ⟨v y, (hmem _).mp (he.symm ▸ hb), he⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(hmem z).mpr hz, v.symm z, Submodule.mem_top, (add_sub_cancel_right _ _).symm⟩

end MixedCone

/-! ## Density -/

/-! The uniform lattice estimate applied to each sign of the field norm. -/

namespace MixedCone

open NumberField NumberField.mixedEmbedding MeasureTheory Module
open scoped nonZeroDivisors Classical

/-- Each residue class in a signed fundamental cone has the same volume term.
The boundary estimate is uniform in the translation and the positive modulus. -/
theorem density {K : Type} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰) (b : Bool) :
    Density J b := by
  obtain ⟨e, v, hb⟩ := ideal_basis J
  let U := region (signMap K b)
  obtain ⟨ι, hι, L, f, cover, lip⟩ := charts (signMap K b)
    (sign_continuous K b) (sign_nonzero K b)
  obtain ⟨C, hC, hbound⟩ := MixedLattice.uniform e (region_bounded _) cover lip
  have hN : 1 ≤ (Ideal.absNorm J.val : ℝ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  obtain ⟨D, hD, hnum⟩ := geo_num (show 0 < finrank ℚ K from Module.finrank_pos) hN hC
  refine ⟨D, (Ideal.absNorm J.val : ℝ) * volume.real (e '' U), hD, ?_⟩
  intro t ht m hm r
  let x := Real.exp ((t + Real.log (Ideal.absNorm J.val)) / (finrank ℚ K : ℝ))
  obtain ⟨hx, hxpow, htail⟩ := hnum t ht m hm
  have hS (a : J.val) : a ∈ piece J t b ↔ ∃ u ∈ U, x • u = mixedEmbedding K (a : 𝓞 K) := by
    rw [piece, Finset.mem_filter, mem_conePoints, and_assoc]
    refine Iff.trans ?_ (scaled_mem K b (mixedEmbedding K (a : 𝓞 K)) hx).symm
    rw [hxpow, sign_integer]
  obtain ⟨z, hz⟩ := ideal_shift J e v hb U x (piece J t b) hS m hm r
  have hvol : (Ideal.absNorm J.val : ℝ) * volume.real (e '' U) * Real.exp t /
      (m : ℝ) ^ (finrank ℚ K) = (x / m) ^ (finrank ℚ K) * volume.real (e '' U) := by
    rw [div_pow, show x ^ (finrank ℚ K) = _ from hxpow]
    ring
  rw [fibre, hz, hvol]
  exact (hbound (x / m) (div_pos hx (Nat.cast_pos.mpr hm)) z).trans htail

end MixedCone

/-! ## CloseCone -/

namespace MixedCone
open NumberField NumberField.Units MixedNorm Mixed Finset Module
open scoped nonZeroDivisors Classical

theorem geometry_of_density (h : ∀ (K : Type) [Field K] [NumberField K],
    ∀ (J : (Ideal (𝓞 K))⁰) (b : Bool), Density J b) : GeometricEstimate := by
  intro K hK hn
  apply all_classes K
  intro J
  obtain ⟨D₁,V₁,hd₁,h₁,hw₁⟩ := piece_bound J true (h K J true)
  obtain ⟨D₂,V₂,hd₂,h₂,hw₂⟩ := piece_bound J false (h K J false)
  obtain ⟨B,hB⟩ := good_family J
  have hp := torsionOrder_pos K
  have ht : 1 ≤ (torsionOrder K : ℝ) := by exact_mod_cast hp
  have ht' : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine ⟨D₁+D₂,(V₁+V₂)/(torsionOrder K:ℂ),B,by positivity,?_,?_⟩
  · intro t ht₀
    have he := pieces J t (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,cone_card,Nat.cast_mul] at he
    have hh :
        (torsionOrder K:ℂ) * (((classIdeals J t).card:ℂ) -
          (V₁+V₂)/(torsionOrder K:ℂ)*Real.exp t) =
          (((piece J t true).card:ℂ) - V₁*Real.exp t) +
          (((piece J t false).card:ℂ) - V₂*Real.exp t) := by
      rw [mul_sub,he,← mul_assoc,mul_div_cancel₀ _ ht']
      ring
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ht) ?_
    rw [← Complex.norm_natCast,← norm_mul,hh,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ t ht₀) (h₂ t ht₀))
  · intro R Q hf χ hχ t ht₀
    obtain ⟨hQ,hj⟩ := hB R Q hf
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hj
    have he := pieces J t (fun x => χ ((Algebra.norm ℤ (x : 𝓞 K)).natAbs : ZMod (level Q)))
    rw [cone_sum_char] at he
    have he' := (norm_add_le _ _).trans (add_le_add
      (hw₁ R Q hQ hj (family_pos hf) hf.2.2 χ hχ t ht₀)
      (hw₂ R Q hQ hj (family_pos hf) hf.2.2 χ hχ t ht₀))
    have hu' : ‖χ (Ideal.absNorm J.val : ZMod (level Q))‖ = 1 := χ.unit_norm_eq_one hu.unit
    rw [← he,norm_mul,norm_mul,Complex.norm_natCast,hu',mul_one,← add_mul] at he'
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) ht) he'
end MixedCone
open OMA.S_mo_75480 in
theorem Mixed.least_witness :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
      ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m :=
  Mixed.of_geometry (MixedCone.geometry_of_density (fun _ _ _ J b => MixedCone.density J b))

theorem mo75480_root_main : type_of% @OMA.S_mo_75480.main :=
  Mixed.least_witness

/-! ## Step H2 of the merged reduction `reductions/mo-75480.R1.lean`

H2 is the root statement with the extra hypothesis `11 < m ∨ ¬ m.Prime` dropped, so it is a
direct consequence of the root theorem `mo75480_root_main` proved above. -/

theorem OMA.solution : OMA.R_mo_75480_R1.H2 := by
  unfold OMA.R_mo_75480_R1.H2
  intro m hm hpow _
  exact mo75480_root_main m hm hpow
