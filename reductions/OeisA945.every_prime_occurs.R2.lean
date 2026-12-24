import FormalConjectures.OEIS.«945»
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! Character sums and the coverage of primes by the Euclid–Mullin sequence. The prefix is Ryan Propper’s table in OEIS A000945. -/

-- Credit: @i-qedaudit
-- uses note #844938
-- uses note #845942
-- uses note #845944

namespace OMA.R_OeisA945_every_prime_occurs_R2
open OeisA945

private theorem positive (n : ℕ) : 0 < b n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.minFac_pos _)

private theorem divides_later {i j : ℕ} (h : i ≤ j) : b i ∣ b j := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (dvd_mul_right _ _)

private theorem occurs_dvd {q i : ℕ} (h : 1 ≤ i) (ha : a i = q) : q ∣ b i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [←ha]
  exact dvd_mul_left _ _

private theorem occurs_of_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) (hd : p ∣ b n) :
    ∃ k ≥ 1, a k = p := by
  induction n with
  | zero => exact (hp.not_dvd_one hd).elim
  | succ n ih =>
    rcases hp.dvd_mul.mp hd with h | h
    · exact ih h
    · have hq := Nat.minFac_prime (by have := positive n; omega : b n + 1 ≠ 1)
      exact ⟨n+1,by omega,((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm⟩

private theorem common_time (s : Finset ℕ) (h : ∀ q ∈ s, ∃ n, q ∣ b n) :
    ∃ T, ∀ q ∈ s, q ∣ b T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert q s hq ih =>
    obtain ⟨i,hi⟩ := h q (by simp)
    obtain ⟨j,hj⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨max i j,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi.trans (divides_later (le_max_left _ _))
    · exact (hj x hx).trans (divides_later (le_max_right _ _))

private theorem avoid_after {p : ℕ} (hp : p.Prime) (T n : ℕ) (hn : T ≤ n)
    (hs : ∀ q, q.Prime → q < p → q ∣ b T) (missing : ¬∃ k ≥ 1, a k = p) :
    (-(b n : ZMod p)) ≠ 1 := by
  intro h
  have hz : ((b n + 1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  let q := (b n+1).minFac
  have hq : q.Prime := Nat.minFac_prime (by have := positive n; omega)
  have leq : q ≤ p := Nat.minFac_le_of_dvd hp.two_le hd
  rcases leq.lt_or_eq with hlt | heq
  · have hprev := (hs q hq hlt).trans (divides_later hn)
    exact hq.not_dvd_one ((Nat.dvd_add_right hprev).mp (Nat.minFac_dvd (b n+1)))
  · exact missing ⟨n+1,by omega,heq⟩

private theorem character_row {p : ℕ} [Fact p.Prime] (u : ZMod p) (hu : IsUnit u) (hne : u ≠ 1) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), (χ u).re) = -1 := by
  classical
  have hall := DirichletCharacter.sum_characters_eq ℂ u
  rw [if_neg hne] at hall
  have hs := Finset.sum_erase_add (s:=Finset.univ) (f:=fun χ : DirichletCharacter ℂ p => χ u)
    (Finset.mem_univ (1 : DirichletCharacter ℂ p))
  rw [hall, MulChar.one_apply hu] at hs
  have hh : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ u) = -1 := by
    linear_combination hs
  simpa using congrArg Complex.re hh

/-- A block of units omitting 1 has a large negative nonprincipal character sum. -/
theorem character_obstruction {p l : ℕ} (hp : p.Prime) (hl : 0 < l)
    (z : ℕ → ZMod p) (hu : ∀ i, IsUnit (z i)) (hne : ∀ i, z i ≠ 1) :
    ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧
      (p:ℝ) * (∑ i ∈ Finset.range l, (χ (z i)).re) < -(l:ℝ) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let S := Finset.univ.erase (1 : DirichletCharacter ℂ p)
  have hcard : S.card < p := by
    calc S.card ≤ (Finset.univ : Finset (DirichletCharacter ℂ p)).card := Finset.card_le_card (Finset.erase_subset _ _)
         _ = p.totient := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
         _ < p := Nat.totient_lt p hp.one_lt
  have hsum : (∑ χ ∈ S, ∑ i ∈ Finset.range l, (χ (z i)).re) = -(l:ℝ) := by
    rw [Finset.sum_comm]
    simp only [S, character_row _ (hu _) (hne _), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  by_contra! hall
  have hh := Finset.sum_le_sum (s:=S) (f:=fun _ : DirichletCharacter ℂ p => -(l:ℝ))
    (g:=fun χ => (p:ℝ) * ∑ i ∈ Finset.range l, (χ (z i)).re)
    (fun χ hχ => hall χ (Finset.mem_erase.mp hχ).1)
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum] at hh
  have hlt : (S.card:ℝ) < p := by exact_mod_cast hcard
  have hpos : (0:ℝ) < l := by exact_mod_cast hl
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos]


/-- The positions and values of the first 51 terms, as tabulated in OEIS A000945. -/
def H1 : Prop := (List.range' 1 51).map a = [2, 3, 7, 43, 13, 53, 5, 6221671, 38709183810571, 139, 2801, 11, 17, 5471, 52662739, 23003, 30693651606209, 37, 1741, 1313797957, 887, 71, 7127, 109, 23, 97, 159227, 643679794963466223081509857, 103, 1079990819, 9539, 3143065813, 29, 3847, 89, 19, 577, 223, 139703, 457, 9649, 61, 4357, 87991098722552272708281251793312351581099392851768893748012603709343, 107, 127, 3313, 227432689108589532754984915075774848386671439568260420754414940780761245893, 59, 31, 211]

/-- Beyond every starting time there is a block with no large negative nonprincipal
character sum on the negated running products. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 41 ≤ p → ∀ T : ℕ, ∃ k ≥ T, ∃ l : ℕ, 0 < l ∧
    ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      -(l:ℝ) ≤ (p:ℝ) * ∑ i ∈ Finset.range l, (χ (-(b (k+i) : ZMod p))).re

/-- Once p has occurred, all characters evaluate to zero on every later product. -/
theorem windows_of_occurrence (hits : ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p) : H2 := by
  intro p hp _ T
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn,he⟩ := hits p hp
  let k := max T n
  have hd := (occurs_dvd hn he).trans (divides_later (le_max_right T n))
  have hz : (b k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  refine ⟨k,le_max_left _ _,1,by decide,?_⟩
  intro χ _
  simp [hz, MulChar.map_zero]

theorem main : H1 → H2 → type_of% @OeisA945.every_prime_occurs := by
  intro table windows p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases small : p < 41
    · have cover : ∀ t : Fin 41, t.val.Prime → t.val ∈ ([2, 3, 7, 43, 13, 53, 5, 6221671, 38709183810571, 139, 2801, 11, 17, 5471, 52662739, 23003, 30693651606209, 37, 1741, 1313797957, 887, 71, 7127, 109, 23, 97, 159227, 643679794963466223081509857, 103, 1079990819, 9539, 3143065813, 29, 3847, 89, 19, 577, 223, 139703, 457, 9649, 61, 4357, 87991098722552272708281251793312351581099392851768893748012603709343, 107, 127, 3313, 227432689108589532754984915075774848386671439568260420754414940780761245893, 59, 31, 211] : List ℕ) := by decide +kernel
      have mem := cover ⟨p,small⟩ hp
      change (List.range' 1 51).map a = _ at table
      rw [←table] at mem
      obtain ⟨n,hn,hp'⟩ := List.mem_map.mp mem
      exact ⟨n,(List.mem_range'_1.mp hn).1,hp'⟩
    by_contra missing
    letI : Fact p.Prime := ⟨hp⟩
    let primes := (Finset.range p).filter Nat.Prime
    obtain ⟨T,hT⟩ := common_time primes (by
      intro q hq
      obtain ⟨lt,pq⟩ := Finset.mem_filter.mp hq
      obtain ⟨i,hi,hv⟩ := ih q (Finset.mem_range.mp lt) pq
      exact ⟨i,occurs_dvd hi hv⟩)
    have hs : ∀ q, q.Prime → q < p → q ∣ b T := by
      intro q hq hlt
      exact hT q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hq⟩)
    obtain ⟨k,hk,l,hl,block⟩ := windows p hp (by omega) T
    let z := fun i : ℕ => -(b (k+i) : ZMod p)
    have hu (i : ℕ) : IsUnit (z i) := by
      apply isUnit_iff_ne_zero.mpr
      apply neg_ne_zero.mpr
      intro hz
      exact missing (occurs_of_dvd hp _ ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    obtain ⟨χ,hχ,hbias⟩ := character_obstruction hp hl z hu
      (fun i => avoid_after hp T (k+i) (by omega) hs missing)
    exact (not_lt_of_ge (block χ hχ)) hbias

end OMA.R_OeisA945_every_prime_occurs_R2
