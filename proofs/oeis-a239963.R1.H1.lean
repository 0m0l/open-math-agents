import OMAReductions.R_oeis_a239963_R1
import Mathlib

namespace OMA.Aux_a239963

def chk (p g : ℕ) : Bool :=
  g ^ (p - 1) % p == 1 &&
  (List.range p).all fun q => q < 2 || (p - 1) % q != 0 || g ^ ((p - 1) / q) % p != 1

def search (p : ℕ) : Bool :=
  (List.range 200).any fun k => 0 < k && k * (k + 1) / 2 < p && chk p (k * (k + 1) / 2)

lemma chk_sound (p g : ℕ) (hp : p.Prime) (h : chk p g = true) :
    orderOf (g : ZMod p) = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hpow : ∀ m : ℕ, (g : ZMod p) ^ m = ((g ^ m % p : ℕ) : ZMod p) := by
    intro m; rw [ZMod.natCast_mod]; push_cast; rfl
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := hp.two_le; omega)
  · rw [hpow, h1]; simp
  · intro q hq hdvd hone
    have hq2 := hq.two_le
    have hqlt : q < p := by
      have := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd; omega
    have := h2 q hqlt
    rw [hpow] at hone
    have h3 : g ^ ((p - 1) / q) % p = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (g ^ ((p - 1) / q) % p) 1 p).1 (by exact_mod_cast hone)
      simpa [Nat.mod_mod, Nat.mod_eq_of_lt hp1] using this
    rcases this with (h | h) | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h h3

def isP (p : ℕ) : Bool := (List.range p).all fun q => q < 2 || p % q != 0

lemma isP_of_prime (p : ℕ) (hp : p.Prime) : isP p = true := by
  simp only [isP, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  intro q hq
  by_cases h : q < 2
  · exact Or.inl h
  · right; intro h0
    have := (Nat.dvd_of_mod_eq_zero h0)
    rcases (Nat.dvd_prime hp).1 this with h1 | h1 <;> omega

def tst (p : ℕ) : Bool := p ≤ 3 || !isP p || search p

lemma search_sound (p : ℕ) (hp : p.Prime) (h : search p = true) :
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ OMA.S_oeis_a239963.IsPrimitiveRootMod (k * (k + 1) / 2) p := by
  simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, ⟨h0, h1⟩, h2⟩ := h
  exact ⟨k, h0, h1, chk_sound p _ hp h2⟩


lemma c0 : ∀ i < 100, tst (0+i) = true := by decide +kernel
lemma c1 : ∀ i < 100, tst (100+i) = true := by decide +kernel
lemma c2 : ∀ i < 100, tst (200+i) = true := by decide +kernel
lemma c3 : ∀ i < 100, tst (300+i) = true := by decide +kernel
lemma c4 : ∀ i < 100, tst (400+i) = true := by decide +kernel
lemma c5 : ∀ i < 100, tst (500+i) = true := by decide +kernel
lemma c6 : ∀ i < 100, tst (600+i) = true := by decide +kernel
lemma c7 : ∀ i < 100, tst (700+i) = true := by decide +kernel
lemma c8 : ∀ i < 100, tst (800+i) = true := by decide +kernel
lemma c9 : ∀ i < 100, tst (900+i) = true := by decide +kernel
lemma c10 : ∀ i < 100, tst (1000+i) = true := by decide +kernel
lemma c11 : ∀ i < 100, tst (1100+i) = true := by decide +kernel
lemma c12 : ∀ i < 100, tst (1200+i) = true := by decide +kernel
lemma c13 : ∀ i < 100, tst (1300+i) = true := by decide +kernel
lemma c14 : ∀ i < 100, tst (1400+i) = true := by decide +kernel
lemma c15 : ∀ i < 100, tst (1500+i) = true := by decide +kernel
lemma c16 : ∀ i < 100, tst (1600+i) = true := by decide +kernel
lemma c17 : ∀ i < 100, tst (1700+i) = true := by decide +kernel
lemma c18 : ∀ i < 100, tst (1800+i) = true := by decide +kernel
lemma c19 : ∀ i < 100, tst (1900+i) = true := by decide +kernel
lemma c20 : ∀ i < 100, tst (2000+i) = true := by decide +kernel
lemma c21 : ∀ i < 100, tst (2100+i) = true := by decide +kernel
lemma c22 : ∀ i < 100, tst (2200+i) = true := by decide +kernel
lemma c23 : ∀ i < 100, tst (2300+i) = true := by decide +kernel
lemma c24 : ∀ i < 100, tst (2400+i) = true := by decide +kernel
lemma c25 : ∀ i < 100, tst (2500+i) = true := by decide +kernel
lemma c26 : ∀ i < 100, tst (2600+i) = true := by decide +kernel
lemma c27 : ∀ i < 100, tst (2700+i) = true := by decide +kernel
lemma c28 : ∀ i < 100, tst (2800+i) = true := by decide +kernel
lemma c29 : ∀ i < 100, tst (2900+i) = true := by decide +kernel
lemma c30 : ∀ i < 100, tst (3000+i) = true := by decide +kernel

lemma allok : ∀ p < 3001, 3 < p → p.Prime → search p = true := by
  intro p hp h3 h4
  have key : tst p = true := by
    have hd : p = 100 * (p / 100) + p % 100 := by omega
    have hi : p % 100 < 100 := Nat.mod_lt _ (by omega)
    have hj : p / 100 < 31 := by omega
    generalize p / 100 = j at hd hj
    generalize p % 100 = i at hd hi
    subst hd
    interval_cases j
    · exact c0 i hi
    · exact c1 i hi
    · exact c2 i hi
    · exact c3 i hi
    · exact c4 i hi
    · exact c5 i hi
    · exact c6 i hi
    · exact c7 i hi
    · exact c8 i hi
    · exact c9 i hi
    · exact c10 i hi
    · exact c11 i hi
    · exact c12 i hi
    · exact c13 i hi
    · exact c14 i hi
    · exact c15 i hi
    · exact c16 i hi
    · exact c17 i hi
    · exact c18 i hi
    · exact c19 i hi
    · exact c20 i hi
    · exact c21 i hi
    · exact c22 i hi
    · exact c23 i hi
    · exact c24 i hi
    · exact c25 i hi
    · exact c26 i hi
    · exact c27 i hi
    · exact c28 i hi
    · exact c29 i hi
    · exact c30 i hi
  have := isP_of_prime p h4
  simp only [tst, Bool.or_eq_true, Bool.not_eq_true'] at key
  rcases key with (h | h) | h
  · simp at h; omega
  · simp_all
  · exact h

end OMA.Aux_a239963

theorem OMA.solution : OMA.R_oeis_a239963_R1.H1 := by
  intro p hp h3 h4
  exact OMA.Aux_a239963.search_sound p hp (OMA.Aux_a239963.allok p (by omega) h3 hp)
