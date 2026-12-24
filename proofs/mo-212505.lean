import OMAStatements.S_mo_212505
import Mathlib

namespace OMA_H_S
open OMA.S_mo_212505

def chi (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem chi_add : ∀ x y : ZMod 2, chi (x+y) = chi x * chi y := by unfold chi; decide

theorem chi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, chi_add, ih]

theorem total (g : ℕ) : ∑ p : (Fin g → ZMod 2) × (Fin g → ZMod 2), chi (thetaParity g p.1 p.2) = 2 ^ g := by
  have h1 : ∑ x : ZMod 2 × ZMod 2, chi (x.1 * x.2) = 2 := by unfold chi; decide
  rw [← (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => ZMod 2) (fun _ => ZMod 2)).sum_comp]
  simp only [thetaParity, chi_sum]
  have := Fintype.prod_sum (fun (_ : Fin g) (x : ZMod 2 × ZMod 2) => chi (x.1 * x.2))
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  rfl

end OMA_H_S

open OMA.S_mo_212505 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_212505.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ g e he half
    have mem : ∀ v, v ∈ periodLattice e ↔ ∃ n : Fin (2*g) → ℤ, v = ∑ i, (n i : ℝ) • e i :=
      fun _ => Iff.rfl
    have two : ∀ ε, (2 : ℕ) • half ε ∈ periodLattice e := by
      intro ε
      refine (mem _).2 ⟨fun i => ((ε i).val : ℤ), ?_⟩
      simp only [half, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; push_cast; ring
    have inj : ∀ ε₁ ε₂, half ε₁ - half ε₂ ∈ periodLattice e ↔ ε₁ = ε₂ := by
      intro a b
      constructor
      · intro h
        obtain ⟨n, hn⟩ := (mem _).1 h
        funext i
        have h0 : ∑ i, ((((a i).val : ℝ) / 2 - ((b i).val : ℝ) / 2 - (n i : ℝ))) • e i = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib]
          rw [← hn]; simp only [half]; abel
        have := Fintype.linearIndependent_iff.1 he _ h0 i
        have h2 : (((a i).val : ℤ) - (b i).val : ℤ) = 2 * n i := by
          have : (((a i).val : ℝ) - (b i).val) = 2 * (n i : ℝ) := by linarith
          exact_mod_cast this
        have ha := ZMod.val_lt (a i)
        have hb := ZMod.val_lt (b i)
        apply ZMod.val_injective 2
        omega
      · rintro rfl
        rw [sub_self]; exact zero_mem _
    refine ⟨by simp, two, inj, ?_⟩
    intro a K
    have key : ∀ ε, K - (half ε - (1 / 2 : ℝ) • a) ∈ periodLattice e → (2 : ℕ) • K + a ∈ periodLattice e := by
      intro ε h
      have := add_mem (nsmul_mem h 2) (two ε)
      have e' : (2 : ℕ) • (K - (half ε - (1 / 2 : ℝ) • a)) + (2:ℕ) • half ε = (2 : ℕ) • K + a := by
        rw [← nsmul_add]
        have : K - (half ε - (1 / 2 : ℝ) • a) + half ε = K + (1 / 2 : ℝ) • a := by abel
        rw [this, nsmul_add, ← Nat.cast_smul_eq_nsmul ℝ 2 ((1 / 2 : ℝ) • a), smul_smul]
        norm_num
      rwa [e'] at this
    constructor
    · intro h
      obtain ⟨n, hn⟩ := (mem _).1 h
      have hex : K - (half (fun i => (n i : ZMod 2)) - (1 / 2 : ℝ) • a) ∈ periodLattice e := by
        refine (mem _).2 ⟨fun i => n i / 2, ?_⟩
        have h1 : K - (half (fun i => (n i : ZMod 2)) - (1 / 2 : ℝ) • a)
            = (1/2 : ℝ) • ((2 : ℕ) • K + a) - half (fun i => (n i : ZMod 2)) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ 2 K, smul_add, smul_smul]
          norm_num
          abel
        rw [h1, hn]
        simp only [half, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← sub_smul]
        congr 1
        have h3 : (((n i : ZMod 2)).val : ℤ) = n i % 2 := ZMod.val_intCast (n i)
        have h4 : (((n i : ZMod 2)).val : ℤ) + 2 * (n i / 2) = n i := by omega
        have h5 : (((n i : ZMod 2)).val : ℝ) + 2 * ((n i / 2 : ℤ) : ℝ) = (n i : ℝ) := by exact_mod_cast h4
        linarith
      refine ⟨_, hex, fun ε hε => ?_⟩
      refine (inj _ _).1 ?_
      have := sub_mem hex hε
      have e' : (K - (half (fun i => (n i : ZMod 2)) - (1 / 2 : ℝ) • a)) - (K - (half ε - (1 / 2 : ℝ) • a))
          = half ε - half (fun i => (n i : ZMod 2)) := by abel
      rw [e'] at this
      exact this
    · rintro ⟨ε, h, _⟩
      exact key ε h
  · intro V _ _ g e a p K hp
    rw [← add_assoc]
    exact AddSubgroup.add_mem_cancel_right _ hp
  · intro g hg evenC oddC
    have hsum : evenC + oddC = 2 ^ (2 * g) := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((Fin g → ZMod 2) × (Fin g → ZMod 2))))
        (fun p => thetaParity g p.1 p.2 = 0)
      have h2 : ∀ x : ZMod 2, (¬ x = 0) ↔ x = 1 := by decide
      simp only [h2] at h
      refine h.trans ?_
      simp [pow_mul, ← mul_pow]
    have hdiff : (evenC : ℤ) - oddC = 2 ^ g := by
      rw [← total g]
      have h2 : ∀ x : ZMod 2, chi x = (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) := by
        unfold chi; decide
      simp only [h2, Finset.sum_sub_distrib, Finset.sum_boole]
      rfl
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    have h4 : 2 ^ (2 * (k+1)) = 4 * (2^k * 2^k) := by
      rw [two_mul, pow_add, pow_succ]; ring
    have h5 : 2 ^ (k+1) = 2 * 2^k := by rw [pow_succ]; ring
    have h6 : (evenC : ℤ) - oddC = 2 * 2^k := by rw [hdiff, pow_succ]; ring
    have h7 : (evenC : ℤ) = oddC + ((2 * 2^k : ℕ) : ℤ) := by push_cast; linarith
    have h8 : evenC = oddC + 2 * 2^k := by exact_mod_cast h7
    refine ⟨?_, ?_, hsum⟩
    · rw [Nat.add_sub_cancel, h5]
      have : 2^k * (2 * 2^k + 1) = 2 * (2^k * 2^k) + 2^k := by ring
      omega
    · rw [Nat.add_sub_cancel, h5, Nat.mul_sub]
      have : 2^k * (2 * 2^k) = 2 * (2^k * 2^k) := by ring
      omega
