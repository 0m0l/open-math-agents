import OMAReductions.R_wpc_prouhet_tarry_escott_R1_H2_R1
import Mathlib

/-!
# Recovering a pair of missing square nodes from a signed moment sequence

Reduction of wpc-prouhet-tarry-escott.R1.H2.R1.H3 (symmetric odd degrees).
Credit: @qtyan0721. Proof and implementation with Codex (GPT-6).

Remove one entry from each half-list. The two missing squares are forced by
the first two residual moments. A division-free recurrence tests *all* higher
moments before taking either square root. Each square test then has at most
one positive witness. No distinctness within either list is assumed.
The two remaining existence questions are the size-14 case and sizes >=16.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H3_R2

/-- The first size, with just six entries per search list. -/
def H1 : Prop :=
  let m : ℕ := 6
  ∃ A B : Multiset ℤ,
      A.card = m ∧ B.card = m ∧
      (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧ Disjoint A B ∧
      let d := fun i : ℕ => (A.map (fun a => a ^ (2*i))).sum -
                            (B.map (fun b => b ^ (2*i))).sum
      d 1 ≠ 0 ∧
      (∀ i : ℕ, i + 2 ≤ m →
        4 * d 1 ^ 2 * d (i+2) - 4 * d 1 * d 2 * d (i+1) +
          (d 2 ^ 2 - d 1 ^ 4) * d i = 0) ∧
      (∃ a : ℤ, 0 < a ∧ a ∉ B ∧ 2 * d 1 * a^2 = d 2 - d 1 ^ 2) ∧
      (∃ b : ℤ, 0 < b ∧ b ∉ A ∧ 2 * d 1 * b^2 = d 2 + d 1 ^ 2)

/-- The remaining infinite family of truncated recurrence problems. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m →
    ∃ A B : Multiset ℤ,
      A.card = m ∧ B.card = m ∧
      (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧ Disjoint A B ∧
      let d := fun i : ℕ => (A.map (fun a => a ^ (2*i))).sum -
                            (B.map (fun b => b ^ (2*i))).sum
      d 1 ≠ 0 ∧
      (∀ i : ℕ, i + 2 ≤ m →
        4 * d 1 ^ 2 * d (i+2) - 4 * d 1 * d 2 * d (i+1) +
          (d 2 ^ 2 - d 1 ^ 4) * d i = 0) ∧
      (∃ a : ℤ, 0 < a ∧ a ∉ B ∧ 2 * d 1 * a^2 = d 2 - d 1 ^ 2) ∧
      (∃ b : ℤ, 0 < b ∧ b ∉ A ∧ 2 * d 1 * b^2 = d 2 + d 1 ^ 2)

/-- Characterization at arbitrary integral nodes. The forward implication
is also a check that no solutions are lost by imposing the recurrence. -/
theorem two_nodes (d : ℕ → ℤ) (m : ℕ) (hm : 2 ≤ m) (hd : d 0 = 0)
    (x y : ℤ) (hne : x ≠ y) :
    (∀ i ≤ m, d i = y^i - x^i) ↔
    d 1 ≠ 0 ∧
    (∀ i : ℕ, i + 2 ≤ m →
      4 * d 1 ^ 2 * d (i+2) - 4 * d 1 * d 2 * d (i+1) +
        (d 2 ^ 2 - d 1 ^ 4) * d i = 0) ∧
    2 * d 1 * x = d 2 - d 1 ^ 2 ∧ 2 * d 1 * y = d 2 + d 1 ^ 2 := by
  constructor
  · intro h
    have h1 : d 1 = y - x := by simpa using h 1 (by omega)
    have h2 := h 2 hm
    refine ⟨by rw [h1]; exact sub_ne_zero.mpr hne.symm, ?_, ?_, ?_⟩
    · intro i hi
      rw [h (i+2) hi, h (i+1) (by omega), h i (by omega), h1, h2,
        pow_add, pow_add, pow_succ y i, pow_succ x i]
      ring
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring
  · rintro ⟨hne1, hr, hx, hy⟩
    have h1 : d 1 = y - x := by
      apply mul_left_cancel₀ (show 2 * d 1 ≠ 0 from mul_ne_zero (by decide) hne1)
      linarith only [hx, hy]
    have h2 : d 2 = y^2 - x^2 := by rw [h1] at hx; linarith only [hx]
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      match i with
      | 0 => simp [hd]
      | 1 => simpa using h1
      | i + 2 =>
        have r := hr i hi
        rw [ih (i+1) (by omega) (by omega), ih i (by omega) (by omega)] at r
        apply mul_left_cancel₀ (show 4 * d 1 ^ 2 ≠ 0 from
          mul_ne_zero (by decide) (pow_ne_zero _ hne1))
        rw [h1,h2] at r
        rw [h1, pow_add y i, pow_add x i]
        rw [pow_succ y i, pow_succ x i] at r
        linarith only [r]

/-- The arithmetic filters cannot give the same missing node. -/
theorem distinct_nodes (u v x y : ℤ) (hu : u ≠ 0)
    (hx : 2*u*x = v-u^2) (hy : 2*u*y = v+u^2) : x ≠ y := by
  rintro rfl
  exact (pow_ne_zero 2 hu) (by linarith only [hx,hy])

theorem complete_pair (m : ℕ) (hm : 2 ≤ m)
    (cert : ∃ A B : Multiset ℤ,
      A.card = m ∧ B.card = m ∧
      (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧ Disjoint A B ∧
      let d := fun i : ℕ => (A.map (fun a => a ^ (2*i))).sum -
                            (B.map (fun b => b ^ (2*i))).sum
      d 1 ≠ 0 ∧
      (∀ i : ℕ, i + 2 ≤ m →
        4 * d 1 ^ 2 * d (i+2) - 4 * d 1 * d 2 * d (i+1) +
          (d 2 ^ 2 - d 1 ^ 4) * d i = 0) ∧
      (∃ a : ℤ, 0 < a ∧ a ∉ B ∧ 2 * d 1 * a^2 = d 2 - d 1 ^ 2) ∧
      (∃ b : ℤ, 0 < b ∧ b ∉ A ∧ 2 * d 1 * b^2 = d 2 + d 1 ^ 2)) :
    ∃ A₀ B₀ : Multiset ℤ,
      A₀.card = m + 1 ∧ B₀.card = m + 1 ∧
      (∀ a ∈ A₀, 0 < a) ∧ (∀ b ∈ B₀, 0 < b) ∧ Disjoint A₀ B₀ ∧
      ∀ j ∈ Finset.range m,
        (A₀.map (fun a => a ^ (2 * j + 2))).sum = (B₀.map (fun b => b ^ (2 * j + 2))).sum := by
  obtain ⟨A,B,ha,hb,pa,pb,hab,cert'⟩ := cert
  let d := fun i : ℕ => (A.map (fun a => a ^ (2*i))).sum -
                         (B.map (fun b => b ^ (2*i))).sum
  obtain ⟨hu,hr,⟨a,hpa,haB,hx⟩,⟨b,hpb,hbA,hy⟩⟩ := cert'
  have hne : a^2 ≠ b^2 := distinct_nodes (d 1) (d 2) _ _ hu hx hy
  have dab : a ≠ b := fun h => hne (congrArg (fun z : ℤ => z^2) h)
  have hz : d 0 = 0 := by simp [d,ha,hb]
  have h := (two_nodes d m hm hz _ _ hne).mpr ⟨hu,hr,hx,hy⟩
  refine ⟨a ::ₘ A, b ::ₘ B, by simp [ha], by simp [hb], ?_, ?_, ?_, ?_⟩
  · intro x hmem
    rcases Multiset.mem_cons.mp hmem with rfl|hmem
    · exact hpa
    · exact pa _ hmem
  · intro x hmem
    rcases Multiset.mem_cons.mp hmem with rfl|hmem
    · exact hpb
    · exact pb _ hmem
  · rw [Multiset.disjoint_cons_left, Multiset.disjoint_cons_right]
    exact ⟨by simp [dab,haB], hbA, hab⟩
  · intro j hj
    have e := h (j+1) (Finset.mem_range.mp hj)
    dsimp only [d] at e
    rw [← pow_mul, ← pow_mul, Nat.mul_add, Nat.mul_one] at e
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith only [e]

theorem main : H1 → H2 → OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1.H3 := by
  intro first rest m hm
  apply complete_pair m (by omega)
  rcases eq_or_lt_of_le hm with rfl | h
  · exact first
  · exact rest m h

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H3_R2
