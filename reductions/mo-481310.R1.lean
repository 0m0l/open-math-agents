import OMAStatements.S_mo_481310
import Mathlib

/-!
# A two-step prime criterion for A377362

This develops the prime obstruction from desk notes 2521891, 2677624
and 2677640. Many missing labels are allowed at a single cutoff.
The arithmetic hypothesis concerns two prime values with a common
variable and arbitrary deletion sets. The dynamic hypothesis only
counts holes and distinct large prime factors of the labels.
-/

namespace OMA.R_mo_481310_R1

open Finset
open OMA.S_mo_481310 (Eligible)

private theorem fewPredecessors (a : ℕ → ℕ)
    (step : ∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i+1)))
    (N B : ℕ) :
    (((Ico 1 N).filter fun i => a (i+1) ≤ B).image a).card ≤ B := by
  let T := (Ico 1 N).filter fun i => a (i+1) ≤ B
  have unique (i j : ℕ) (hi : 1 ≤ i) (h : i < j) : a (j+1) ≠ a (i+1) :=
    ((step j (by omega)).1.2 (i+1) (by omega) (by omega)).1
  have inj : Set.InjOn (fun i => a (i+1)) (↑T : Set ℕ) := by
    intro i hi j hj he
    have H := (mem_Ico.mp (mem_filter.mp hi).1).1
    have G := (mem_Ico.mp (mem_filter.mp hj).1).1
    rcases lt_trichotomy i j with u|u|u
    · exact (unique i j H u he.symm).elim
    · exact u
    · exact (unique j i G u he).elim
  have sub : T.image (fun i => a (i+1)) ⊆ Icc 1 B := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have h := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(step i (mem_Ico.mp h.1).1).1.1, h.2⟩
  have b := card_le_card sub
  rw [card_image_of_injOn inj, Nat.card_Icc] at b
  exact le_trans (card_image_le (s := T)) (by omega : T.card ≤ B)

private theorem forcedEarlier (a : ℕ → ℕ)
    (step : ∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i+1)))
    (N : ℕ) (Q : Finset ℕ)
    (covers : ∀ i ∈ Icc 1 N, ∀ p : ℕ, p.Prime → 3*N < 2*p → p ∣ a i → p ∈ Q)
    (i y : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (hy : 0 < y)
    (hp : (y*a i+1).Prime) (big : 3*N < 2*(y*a i+1)) (free : y*a i+1 ∉ Q)
    (lt : y < a (i+1)) : ∃ j ∈ Icc 1 i, a j = y := by
  by_contra no
  have h : Eligible a i y := by
    refine ⟨hy, ?_⟩
    intro j hj hji
    have mem : j ∈ Icc 1 i := mem_Icc.mpr ⟨hj,hji⟩
    refine ⟨fun e => no ⟨j,mem,e.symm⟩, ?_⟩
    exact (hp.coprime_iff_not_dvd.mpr fun dvd =>
      free (covers j (mem_Icc.mpr ⟨hj,le_trans hji hiN⟩) _ hp big dvd)).gcd_eq_one
  exact (not_le_of_gt lt) ((step i hi).2 h)

/-- A finite initial segment. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i+1))) →
    ∀ m : ℕ, 1 ≤ m → m ≤ 50000 → ∃ j ∈ Icc 1 55000, a j = m

/-- Two incident primes survive arbitrary deletions of rows, columns and primes.
    There is no greedy sequence in this assertion. -/
def H2 : Prop :=
  ∀ m : ℕ, 50000 < m → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Z E Q : Finset ℕ,
    26000 * Z.card ≤ N → E.card ≤ m → 10000000 * Nat.log 2 N * Q.card ≤ N →
    ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 (N/30000), x ∉ Z ∧ y ∉ E ∧
      (y*x+1).Prime ∧ 3*N < 2*(y*x+1) ∧ y*x+1 ∉ Q ∧
      (m*y+1).Prime ∧ 3*N < 2*(m*y+1) ∧ m*y+1 ∉ Q

/-- Joint bounds at arbitrarily large individual cutoffs. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i+1))) →
    ∀ T : ℕ, ∃ N ≥ T, ∃ Q : Finset ℕ,
      300000 * ((Icc 1 N) \ (Icc 1 N).image a).card ≤ N ∧
      10000000 * Nat.log 2 N * Q.card ≤ N ∧
      ∀ i ∈ Icc 1 N, ∀ p : ℕ, p.Prime → 3*N < 2*p → p ∣ a i → p ∈ Q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_481310.main := by
  intro small primes sparse a ha step m hm
  by_cases h : m ≤ 50000
  · obtain ⟨j,hj,e⟩ := small a ha step m hm h
    exact ⟨j,(mem_Icc.mp hj).1,e⟩
  obtain ⟨N₀,good⟩ := primes m (by omega)
  obtain ⟨N,hN,Q,holes,hQ,covers⟩ := sparse a ha step (max N₀ 1000000)
  let missing := Icc 1 N \ (Icc 1 N).image a
  let predSet (B : ℕ) := ((Ico 1 N).filter fun i => a (i+1) ≤ B).image a
  let Z := insert (a N) (missing ∪ predSet (N/30000))
  have few (B : ℕ) : (predSet B).card ≤ B := fewPredecessors a step N B
  have hz : 26000 * Z.card ≤ N := by
    have hi : Z.card ≤ (missing ∪ predSet (N/30000)).card + 1 := card_insert_le _ _
    have hu := card_union_le missing (predSet (N/30000))
    have hb := few (N/30000)
    change 300000 * missing.card ≤ N at holes
    omega
  obtain ⟨x,hx,y,hy,xok,yok,p₁,b₁,q₁,p₂,b₂,q₂⟩ :=
    good N (by omega) Z (predSet m) Q hz (few m) hQ
  rw [show Z = insert (a N) (missing ∪ predSet (N/30000)) from rfl,
    mem_insert,mem_union] at xok
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (Icc 1 N).image a from by
    by_contra hx'
    exact xok (.inr (.inl (mem_sdiff.mpr ⟨hx,hx'⟩))))
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hi₃ : i < N := lt_of_le_of_ne hi₂ fun e => xok (.inl (congrArg a e))
  have high (j B : ℕ) (hj : 1 ≤ j) (hlt : j < N) (out : a j ∉ predSet B) :
      B < a (j+1) := by
    by_contra! hle
    exact out (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hlt⟩,hle⟩,rfl⟩)
  have succ := high i (N/30000) hi₁ hi₃ fun hit => xok (.inr (.inr hit))
  obtain ⟨j,hj,ej⟩ := forcedEarlier a step N Q covers i y hi₁ hi₂
    (mem_Icc.mp hy).1 p₁ b₁ q₁ (lt_of_le_of_lt (mem_Icc.mp hy).2 succ)
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  rw [← ej] at yok p₂ b₂ q₂
  have above := high j m hj₁ (by omega) yok
  obtain ⟨k,hk,ek⟩ := forcedEarlier a step N Q covers j m hj₁ (by omega) hm
    p₂ b₂ q₂ above
  exact ⟨k,(mem_Icc.mp hk).1,ek⟩

end OMA.R_mo_481310_R1
