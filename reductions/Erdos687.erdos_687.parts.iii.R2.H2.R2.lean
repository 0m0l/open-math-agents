import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R2
open Finset Filter
open scoped Classical
-- Credit: @bravehon8690

/-- Prime reciprocal budgets. The limiting constants are log(3/2) and log 2. -/
def H1 : Prop := ∀ᶠ j : ℕ in atTop,
  let K := 2^(6*j)
  let z := 2^(4*j)
  (∑ p ∈ (Ioc z K).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 1/2 ∧
  ∀ x : ℕ, x ≤ 2^(12*j) → (∑ p ∈ (Ioc K x).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 7/10

/-- Second moment of the chosen residue classes on the survivors up to z.
No full covering is assumed. -/
def H2 : Prop := ∀ᶠ j : ℕ in atTop, ∀ a : ℕ → ℕ,
  let K := 2^(6*j)
  let z := 2^(4*j)
  let R := ((Ioc z (2*z)).filter Nat.Prime).card
  let S := (Icc 1 (2^(12*j))).filter fun m : ℕ =>
    ¬ ∃ p ≤ z, Nat.Prime p ∧ m ≡ a p [MOD p]
  K*(R+1) ≤ S.card →
  (∑ p ∈ (Ioc z K).filter Nat.Prime,
    (p : ℝ) * (((S.filter fun m => m ≡ a p [MOD p]).card : ℝ)^2)) ≤
    9/8 * (S.card : ℝ)^2

/-- Restart at K. Only a lower bound on the size of the new set is used.
This estimate is needed below every fixed power cutoff strictly below the length. -/
def H3 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ x : ℕ,
  (x : ℝ)^(1+ε) ≤ (2 : ℝ)^(12*j) → ∀ a : ℕ → ℕ,
  let K := 2^(6*j)
  let z := 2^(4*j)
  let R := ((Ioc z (2*z)).filter Nat.Prime).card
  let S := (Icc 1 (2^(12*j))).filter fun m : ℕ =>
    ¬ ∃ p ≤ K, Nat.Prime p ∧ m ≡ a p [MOD p]
  K*(R+1) ≤ 4*S.card →
  (∑ p ∈ (Ioc K x).filter Nat.Prime,
    (p : ℝ) * (((S.filter fun m => m ≡ a p [MOD p]).card : ℝ)^2)) ≤
    7/5 * (S.card : ℝ)^2

theorem energy (P : Finset ℕ) (pos : ∀ p ∈ P, 0 < p) (f : ℕ → ℕ) :
    ((∑ p ∈ P, f p : ℕ) : ℝ)^2 ≤
      (∑ p ∈ P, (p : ℝ)⁻¹) * ∑ p ∈ P, (p : ℝ)*(f p : ℝ)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq P
    (fun p => Real.sqrt (p : ℝ)⁻¹) (fun p => Real.sqrt ((p : ℝ)*(f p : ℝ)^2))
  have eq (p : ℕ) (hp : p ∈ P) :
      Real.sqrt (p : ℝ)⁻¹ * Real.sqrt ((p : ℝ)*(f p : ℝ)^2) = f p := by
    have nz : (p : ℝ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    rw [← Real.sqrt_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ nz, one_mul,
        Real.sqrt_sq (by positivity)]
  rw [sum_congr rfl eq] at h
  have e1 (p : ℕ) := Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ)⁻¹)
  have e2 (p : ℕ) := Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ)*(f p : ℝ)^2)
  simpa only [e1, e2, Nat.cast_sum] using h

theorem count_hits (P S D : Finset ℕ) (a : ℕ → ℕ)
    (cover : ∀ m ∈ S, m ∈ D ∨ ∃ p ∈ P, m ≡ a p [MOD p]) :
    S.card ≤ D.card + ∑ p ∈ P, (S.filter fun m => m ≡ a p [MOD p]).card := by
  let U := fun p : ℕ => S.filter fun m => m ≡ a p [MOD p]
  have ss : S ⊆ D ∪ P.biUnion U := by
    intro m hm
    rcases cover m hm with h | ⟨p,hp,eq⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hm,eq⟩⟩)
  exact (card_le_card ss).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem stage {u v : ℕ} (S D : Finset ℕ) (a : ℕ → ℕ)
    (cover : ∀ m ∈ S, m ∈ D ∨ ∃ p ∈ (Ioc u v).filter Nat.Prime, m ≡ a p [MOD p])
    (A B : ℝ) (ha : 0 ≤ A)
    (budget : (∑ p ∈ (Ioc u v).filter Nat.Prime, (p : ℝ)⁻¹) ≤ A)
    (bound : (∑ p ∈ (Ioc u v).filter Nat.Prime,
      (p : ℝ)*(((S.filter fun m => m ≡ a p [MOD p]).card : ℝ)^2)) ≤ B * (S.card : ℝ)^2) :
    ∃ r : ℝ, (S.card : ℝ) ≤ D.card + r ∧ r^2 ≤ A * (B*(S.card : ℝ)^2) := by
  let P := (Ioc u v).filter Nat.Prime
  let f := fun p : ℕ => (S.filter fun m => m ≡ a p [MOD p]).card
  refine ⟨↑(∑ p ∈ P, f p), ?_, ?_⟩
  · exact_mod_cast count_hits P S D a cover
  · exact (energy P (fun p h => (mem_filter.mp h).2.pos) f).trans
      (mul_le_mul budget bound (by positivity) ha)

theorem main : H1 → H2 → H3 → OMA.R_Erdos687_erdos_687_parts_iii_R2.H2 := by
  intro reciprocal mid high ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (reciprocal.and (mid.and (high ε hε)))
  refine ⟨J,?_⟩
  intro j hj x hx a full K z
  obtain ⟨⟨hm,hh⟩,em,eh⟩ := hJ j hj
  let N := 2^(12*j)
  let R := ((Ioc z (2*z)).filter Nat.Prime).card
  let alive := fun (w m : ℕ) => ¬ ∃ p ≤ w, Nat.Prime p ∧ m ≡ a p [MOD p]
  let S := (Icc 1 N).filter (alive z)
  let D := (Icc 1 N).filter (alive K)
  have kp : 0 < K := by unfold K; positivity
  have size : N = K*K := by
    unfold N K
    rw [← pow_add, show 6*j+6*j=12*j by omega]
  by_contra bad
  have init : K*(R+1) ≤ S.card := by
    have div : N / K = K := by rw [size, Nat.mul_div_cancel _ kp]
    rw [← div]
    apply OMA.R_Erdos687_erdos_687_parts_iii_R2.mul_le_card_filter_of_block_lower_bound
      (alive z)
    intro i hi
    have le := (Nat.le_div_iff_mul_le kp).1 (show i+1 ≤ N/K from hi)
    rw [Nat.add_mul, one_mul] at le
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun h => bad ⟨i*K,le,h⟩))
  have first (m : ℕ) (h : m ∈ S) :
      m ∈ D ∨ ∃ p ∈ (Ioc z K).filter Nat.Prime, m ≡ a p [MOD p] := by
    obtain ⟨mem,free⟩ := mem_filter.mp h
    by_cases k : alive K m
    · exact Or.inl (mem_filter.mpr ⟨mem,k⟩)
    · unfold alive at k
      obtain ⟨p,pk,pp,eq⟩ := not_not.mp k
      have zp := lt_of_not_ge fun l => free ⟨p,l,pp,eq⟩
      exact Or.inr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨zp,pk⟩,pp⟩,eq⟩
  obtain ⟨r,loss,rsq⟩ := stage S D a first (1/2) (9/8) (by norm_num) hm (em a init)
  have quarter : S.card ≤ 4*D.card := by
    have h : r ≤ 3/4*(S.card : ℝ) := by
      nlinarith [show 0 ≤ (S.card : ℝ) by positivity]
    exact_mod_cast (show (S.card : ℝ) ≤ 4*D.card by linarith)
  have many := init.trans quarter
  have xp : x ≤ 2^(12*j) := by
    by_cases zero : x = 0
    · simp [zero]
    have ox : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    exact_mod_cast (Real.self_le_rpow_of_one_le ox (by linarith : 1 ≤ 1+ε)).trans hx
  have last (m : ℕ) (h : m ∈ D) :
      m ∈ (∅ : Finset ℕ) ∨ ∃ p ∈ (Ioc K x).filter Nat.Prime, m ≡ a p [MOD p] := by
    obtain ⟨mem,free⟩ := mem_filter.mp h
    obtain ⟨p,px,pp,eq⟩ := full m mem
    have lp := lt_of_not_ge fun l => free ⟨p,l,pp,eq⟩
    exact Or.inr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lp,px⟩,pp⟩,eq⟩
  obtain ⟨s,final,ssq⟩ := stage D ∅ a last (7/10) (7/5) (by norm_num) (hh x xp)
    (eh x hx a many)
  simp only [card_empty, Nat.cast_zero, zero_add] at final
  have pos : 0 < D.card := by
    have : 0 < K*(R+1) := by positivity
    omega
  have dpos : (0:ℝ) < D.card := by exact_mod_cast pos
  nlinarith [sq_pos_of_pos dpos]

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R2

