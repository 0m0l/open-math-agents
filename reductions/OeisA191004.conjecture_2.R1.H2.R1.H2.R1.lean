import OMAReductions.R_OeisA191004_conjecture_2_R1_H2_R1
import Mathlib

/-
  Every m with 5000 < m ≤ 5150 satisfies the leftover claim H2 of OeisA191004.conjecture_2.R1.H2.R1, by explicit witnesses.
  The leftover is every m > 5150.
-/

namespace OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1

private theorem exists_5001 (ho : Odd 5001) (he : 5001 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5001 = p + 2 * q ∧ ∀ p' ∈ (5001).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4723, 139, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5001).primeFactors = {3, 1667} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5002 (ho : Odd 5002) (he : 5002 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5002 = p + 2 * q ∧ ∀ p' ∈ (5002).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5003 (ho : Odd 5003) (he : 5003 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5003 = p + 2 * q ∧ ∀ p' ∈ (5003).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4861, 71, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5003).primeFactors = {5003} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5004 (ho : Odd 5004) (he : 5004 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5004 = p + 2 * q ∧ ∀ p' ∈ (5004).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5005 (ho : Odd 5005) (he : 5005 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5005 = p + 2 * q ∧ ∀ p' ∈ (5005).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨3023, 991, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5005).primeFactors = {5, 7, 11, 13} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5006 (ho : Odd 5006) (he : 5006 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5006 = p + 2 * q ∧ ∀ p' ∈ (5006).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5007 (ho : Odd 5007) (he : 5007 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5007 = p + 2 * q ∧ ∀ p' ∈ (5007).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4969, 19, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5007).primeFactors = {3, 1669} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5008 (ho : Odd 5008) (he : 5008 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5008 = p + 2 * q ∧ ∀ p' ∈ (5008).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5009 (ho : Odd 5009) (he : 5009 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5009 = p + 2 * q ∧ ∀ p' ∈ (5009).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4999, 5, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5009).primeFactors = {5009} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5010 (ho : Odd 5010) (he : 5010 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5010 = p + 2 * q ∧ ∀ p' ∈ (5010).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5011 (ho : Odd 5011) (he : 5011 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5011 = p + 2 * q ∧ ∀ p' ∈ (5011).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4973, 19, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5011).primeFactors = {5011} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5012 (ho : Odd 5012) (he : 5012 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5012 = p + 2 * q ∧ ∀ p' ∈ (5012).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5013 (ho : Odd 5013) (he : 5013 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5013 = p + 2 * q ∧ ∀ p' ∈ (5013).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4999, 7, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5013).primeFactors = {3, 557} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5014 (ho : Odd 5014) (he : 5014 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5014 = p + 2 * q ∧ ∀ p' ∈ (5014).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5015 (ho : Odd 5015) (he : 5015 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5015 = p + 2 * q ∧ ∀ p' ∈ (5015).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4513, 251, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5015).primeFactors = {5, 17, 59} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5016 (ho : Odd 5016) (he : 5016 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5016 = p + 2 * q ∧ ∀ p' ∈ (5016).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5017 (ho : Odd 5017) (he : 5017 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5017 = p + 2 * q ∧ ∀ p' ∈ (5017).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4799, 109, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5017).primeFactors = {29, 173} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5018 (ho : Odd 5018) (he : 5018 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5018 = p + 2 * q ∧ ∀ p' ∈ (5018).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5019 (ho : Odd 5019) (he : 5019 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5019 = p + 2 * q ∧ ∀ p' ∈ (5019).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4801, 109, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5019).primeFactors = {3, 7, 239} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5020 (ho : Odd 5020) (he : 5020 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5020 = p + 2 * q ∧ ∀ p' ∈ (5020).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5021 (ho : Odd 5021) (he : 5021 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5021 = p + 2 * q ∧ ∀ p' ∈ (5021).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5011, 5, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5021).primeFactors = {5021} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5022 (ho : Odd 5022) (he : 5022 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5022 = p + 2 * q ∧ ∀ p' ∈ (5022).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5023 (ho : Odd 5023) (he : 5023 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5023 = p + 2 * q ∧ ∀ p' ∈ (5023).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4481, 271, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5023).primeFactors = {5023} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5024 (ho : Odd 5024) (he : 5024 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5024 = p + 2 * q ∧ ∀ p' ∈ (5024).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5025 (ho : Odd 5025) (he : 5025 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5025 = p + 2 * q ∧ ∀ p' ∈ (5025).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4987, 19, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5025).primeFactors = {3, 5, 67} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5026 (ho : Odd 5026) (he : 5026 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5026 = p + 2 * q ∧ ∀ p' ∈ (5026).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5027 (ho : Odd 5027) (he : 5027 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5027 = p + 2 * q ∧ ∀ p' ∈ (5027).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5021, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5027).primeFactors = {11, 457} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5028 (ho : Odd 5028) (he : 5028 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5028 = p + 2 * q ∧ ∀ p' ∈ (5028).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5029 (ho : Odd 5029) (he : 5029 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5029 = p + 2 * q ∧ ∀ p' ∈ (5029).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5023, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5029).primeFactors = {47, 107} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5030 (ho : Odd 5030) (he : 5030 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5030 = p + 2 * q ∧ ∀ p' ∈ (5030).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5031 (ho : Odd 5031) (he : 5031 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5031 = p + 2 * q ∧ ∀ p' ∈ (5031).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4357, 337, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5031).primeFactors = {3, 13, 43} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5032 (ho : Odd 5032) (he : 5032 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5032 = p + 2 * q ∧ ∀ p' ∈ (5032).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5033 (ho : Odd 5033) (he : 5033 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5033 = p + 2 * q ∧ ∀ p' ∈ (5033).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4759, 137, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5033).primeFactors = {7, 719} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5034 (ho : Odd 5034) (he : 5034 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5034 = p + 2 * q ∧ ∀ p' ∈ (5034).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5035 (ho : Odd 5035) (he : 5035 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5035 = p + 2 * q ∧ ∀ p' ∈ (5035).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4637, 199, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5035).primeFactors = {5, 19, 53} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5036 (ho : Odd 5036) (he : 5036 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5036 = p + 2 * q ∧ ∀ p' ∈ (5036).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5037 (ho : Odd 5037) (he : 5037 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5037 = p + 2 * q ∧ ∀ p' ∈ (5037).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4783, 127, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5037).primeFactors = {3, 23, 73} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5038 (ho : Odd 5038) (he : 5038 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5038 = p + 2 * q ∧ ∀ p' ∈ (5038).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5039 (ho : Odd 5039) (he : 5039 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5039 = p + 2 * q ∧ ∀ p' ∈ (5039).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4957, 41, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5039).primeFactors = {5039} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5040 (ho : Odd 5040) (he : 5040 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5040 = p + 2 * q ∧ ∀ p' ∈ (5040).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5041 (ho : Odd 5041) (he : 5041 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5041 = p + 2 * q ∧ ∀ p' ∈ (5041).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5003, 19, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5041).primeFactors = {71} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5042 (ho : Odd 5042) (he : 5042 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5042 = p + 2 * q ∧ ∀ p' ∈ (5042).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5043 (ho : Odd 5043) (he : 5043 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5043 = p + 2 * q ∧ ∀ p' ∈ (5043).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4969, 37, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5043).primeFactors = {3, 41} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5044 (ho : Odd 5044) (he : 5044 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5044 = p + 2 * q ∧ ∀ p' ∈ (5044).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5045 (ho : Odd 5045) (he : 5045 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5045 = p + 2 * q ∧ ∀ p' ∈ (5045).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4987, 29, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5045).primeFactors = {5, 1009} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5046 (ho : Odd 5046) (he : 5046 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5046 = p + 2 * q ∧ ∀ p' ∈ (5046).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5047 (ho : Odd 5047) (he : 5047 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5047 = p + 2 * q ∧ ∀ p' ∈ (5047).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4889, 79, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5047).primeFactors = {7, 103} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5048 (ho : Odd 5048) (he : 5048 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5048 = p + 2 * q ∧ ∀ p' ∈ (5048).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5049 (ho : Odd 5049) (he : 5049 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5049 = p + 2 * q ∧ ∀ p' ∈ (5049).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4603, 223, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5049).primeFactors = {3, 11, 17} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5050 (ho : Odd 5050) (he : 5050 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5050 = p + 2 * q ∧ ∀ p' ∈ (5050).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5051 (ho : Odd 5051) (he : 5051 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5051 = p + 2 * q ∧ ∀ p' ∈ (5051).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4993, 29, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5051).primeFactors = {5051} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5052 (ho : Odd 5052) (he : 5052 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5052 = p + 2 * q ∧ ∀ p' ∈ (5052).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5053 (ho : Odd 5053) (he : 5053 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5053 = p + 2 * q ∧ ∀ p' ∈ (5053).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4259, 397, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5053).primeFactors = {31, 163} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5054 (ho : Odd 5054) (he : 5054 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5054 = p + 2 * q ∧ ∀ p' ∈ (5054).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5055 (ho : Odd 5055) (he : 5055 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5055 = p + 2 * q ∧ ∀ p' ∈ (5055).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4597, 229, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5055).primeFactors = {3, 5, 337} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5056 (ho : Odd 5056) (he : 5056 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5056 = p + 2 * q ∧ ∀ p' ∈ (5056).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5057 (ho : Odd 5057) (he : 5057 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5057 = p + 2 * q ∧ ∀ p' ∈ (5057).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5023, 17, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5057).primeFactors = {13, 389} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5058 (ho : Odd 5058) (he : 5058 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5058 = p + 2 * q ∧ ∀ p' ∈ (5058).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5059 (ho : Odd 5059) (he : 5059 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5059 = p + 2 * q ∧ ∀ p' ∈ (5059).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4973, 43, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5059).primeFactors = {5059} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5060 (ho : Odd 5060) (he : 5060 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5060 = p + 2 * q ∧ ∀ p' ∈ (5060).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5061 (ho : Odd 5061) (he : 5061 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5061 = p + 2 * q ∧ ∀ p' ∈ (5061).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4903, 79, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5061).primeFactors = {3, 7, 241} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5062 (ho : Odd 5062) (he : 5062 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5062 = p + 2 * q ∧ ∀ p' ∈ (5062).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5063 (ho : Odd 5063) (he : 5063 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5063 = p + 2 * q ∧ ∀ p' ∈ (5063).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4801, 131, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5063).primeFactors = {61, 83} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5064 (ho : Odd 5064) (he : 5064 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5064 = p + 2 * q ∧ ∀ p' ∈ (5064).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5065 (ho : Odd 5065) (he : 5065 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5065 = p + 2 * q ∧ ∀ p' ∈ (5065).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4703, 181, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5065).primeFactors = {5, 1013} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5066 (ho : Odd 5066) (he : 5066 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5066 = p + 2 * q ∧ ∀ p' ∈ (5066).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5067 (ho : Odd 5067) (he : 5067 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5067 = p + 2 * q ∧ ∀ p' ∈ (5067).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4933, 67, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5067).primeFactors = {3, 563} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5068 (ho : Odd 5068) (he : 5068 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5068 = p + 2 * q ∧ ∀ p' ∈ (5068).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5069 (ho : Odd 5069) (he : 5069 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5069 = p + 2 * q ∧ ∀ p' ∈ (5069).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4723, 173, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5069).primeFactors = {37, 137} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5070 (ho : Odd 5070) (he : 5070 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5070 = p + 2 * q ∧ ∀ p' ∈ (5070).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5071 (ho : Odd 5071) (he : 5071 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5071 = p + 2 * q ∧ ∀ p' ∈ (5071).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4937, 67, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5071).primeFactors = {11, 461} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5072 (ho : Odd 5072) (he : 5072 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5072 = p + 2 * q ∧ ∀ p' ∈ (5072).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5073 (ho : Odd 5073) (he : 5073 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5073 = p + 2 * q ∧ ∀ p' ∈ (5073).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4759, 157, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5073).primeFactors = {3, 19, 89} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5074 (ho : Odd 5074) (he : 5074 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5074 = p + 2 * q ∧ ∀ p' ∈ (5074).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5075 (ho : Odd 5075) (he : 5075 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5075 = p + 2 * q ∧ ∀ p' ∈ (5075).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4933, 71, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5075).primeFactors = {5, 7, 29} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5076 (ho : Odd 5076) (he : 5076 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5076 = p + 2 * q ∧ ∀ p' ∈ (5076).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5077 (ho : Odd 5077) (he : 5077 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5077 = p + 2 * q ∧ ∀ p' ∈ (5077).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5039, 19, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5077).primeFactors = {5077} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5078 (ho : Odd 5078) (he : 5078 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5078 = p + 2 * q ∧ ∀ p' ∈ (5078).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5079 (ho : Odd 5079) (he : 5079 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5079 = p + 2 * q ∧ ∀ p' ∈ (5079).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4993, 43, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5079).primeFactors = {3, 1693} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5080 (ho : Odd 5080) (he : 5080 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5080 = p + 2 * q ∧ ∀ p' ∈ (5080).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5081 (ho : Odd 5081) (he : 5081 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5081 = p + 2 * q ∧ ∀ p' ∈ (5081).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5077, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5081).primeFactors = {5081} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5082 (ho : Odd 5082) (he : 5082 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5082 = p + 2 * q ∧ ∀ p' ∈ (5082).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5083 (ho : Odd 5083) (he : 5083 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5083 = p + 2 * q ∧ ∀ p' ∈ (5083).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨1997, 1543, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5083).primeFactors = {13, 17, 23} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5084 (ho : Odd 5084) (he : 5084 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5084 = p + 2 * q ∧ ∀ p' ∈ (5084).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5085 (ho : Odd 5085) (he : 5085 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5085 = p + 2 * q ∧ ∀ p' ∈ (5085).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5023, 31, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5085).primeFactors = {3, 5, 113} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5086 (ho : Odd 5086) (he : 5086 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5086 = p + 2 * q ∧ ∀ p' ∈ (5086).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5087 (ho : Odd 5087) (he : 5087 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5087 = p + 2 * q ∧ ∀ p' ∈ (5087).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5081, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5087).primeFactors = {5087} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5088 (ho : Odd 5088) (he : 5088 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5088 = p + 2 * q ∧ ∀ p' ∈ (5088).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5089 (ho : Odd 5089) (he : 5089 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5089 = p + 2 * q ∧ ∀ p' ∈ (5089).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5003, 43, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5089).primeFactors = {7, 727} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5090 (ho : Odd 5090) (he : 5090 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5090 = p + 2 * q ∧ ∀ p' ∈ (5090).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5091 (ho : Odd 5091) (he : 5091 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5091 = p + 2 * q ∧ ∀ p' ∈ (5091).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4957, 67, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5091).primeFactors = {3, 1697} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5092 (ho : Odd 5092) (he : 5092 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5092 = p + 2 * q ∧ ∀ p' ∈ (5092).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5093 (ho : Odd 5093) (he : 5093 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5093 = p + 2 * q ∧ ∀ p' ∈ (5093).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4999, 47, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5093).primeFactors = {11, 463} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5094 (ho : Odd 5094) (he : 5094 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5094 = p + 2 * q ∧ ∀ p' ∈ (5094).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5095 (ho : Odd 5095) (he : 5095 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5095 = p + 2 * q ∧ ∀ p' ∈ (5095).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4937, 79, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5095).primeFactors = {5, 1019} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5096 (ho : Odd 5096) (he : 5096 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5096 = p + 2 * q ∧ ∀ p' ∈ (5096).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5097 (ho : Odd 5097) (he : 5097 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5097 = p + 2 * q ∧ ∀ p' ∈ (5097).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5059, 19, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5097).primeFactors = {3, 1699} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5098 (ho : Odd 5098) (he : 5098 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5098 = p + 2 * q ∧ ∀ p' ∈ (5098).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5099 (ho : Odd 5099) (he : 5099 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5099 = p + 2 * q ∧ ∀ p' ∈ (5099).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5077, 11, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5099).primeFactors = {5099} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5100 (ho : Odd 5100) (he : 5100 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5100 = p + 2 * q ∧ ∀ p' ∈ (5100).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5101 (ho : Odd 5101) (he : 5101 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5101 = p + 2 * q ∧ ∀ p' ∈ (5101).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4967, 67, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5101).primeFactors = {5101} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5102 (ho : Odd 5102) (he : 5102 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5102 = p + 2 * q ∧ ∀ p' ∈ (5102).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5103 (ho : Odd 5103) (he : 5103 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5103 = p + 2 * q ∧ ∀ p' ∈ (5103).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4969, 67, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5103).primeFactors = {3, 7} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5104 (ho : Odd 5104) (he : 5104 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5104 = p + 2 * q ∧ ∀ p' ∈ (5104).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5105 (ho : Odd 5105) (he : 5105 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5105 = p + 2 * q ∧ ∀ p' ∈ (5105).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5023, 41, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5105).primeFactors = {5, 1021} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5106 (ho : Odd 5106) (he : 5106 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5106 = p + 2 * q ∧ ∀ p' ∈ (5106).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5107 (ho : Odd 5107) (he : 5107 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5107 = p + 2 * q ∧ ∀ p' ∈ (5107).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5021, 43, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5107).primeFactors = {5107} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5108 (ho : Odd 5108) (he : 5108 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5108 = p + 2 * q ∧ ∀ p' ∈ (5108).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5109 (ho : Odd 5109) (he : 5109 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5109 = p + 2 * q ∧ ∀ p' ∈ (5109).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5023, 43, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5109).primeFactors = {3, 13, 131} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5110 (ho : Odd 5110) (he : 5110 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5110 = p + 2 * q ∧ ∀ p' ∈ (5110).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5111 (ho : Odd 5111) (he : 5111 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5111 = p + 2 * q ∧ ∀ p' ∈ (5111).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5101, 5, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5111).primeFactors = {19, 269} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5112 (ho : Odd 5112) (he : 5112 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5112 = p + 2 * q ∧ ∀ p' ∈ (5112).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5113 (ho : Odd 5113) (he : 5113 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5113 = p + 2 * q ∧ ∀ p' ∈ (5113).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5107, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5113).primeFactors = {5113} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5114 (ho : Odd 5114) (he : 5114 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5114 = p + 2 * q ∧ ∀ p' ∈ (5114).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5115 (ho : Odd 5115) (he : 5115 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5115 = p + 2 * q ∧ ∀ p' ∈ (5115).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4357, 379, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5115).primeFactors = {3, 5, 11, 31} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5116 (ho : Odd 5116) (he : 5116 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5116 = p + 2 * q ∧ ∀ p' ∈ (5116).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5117 (ho : Odd 5117) (he : 5117 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5117 = p + 2 * q ∧ ∀ p' ∈ (5117).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5011, 53, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5117).primeFactors = {7, 17, 43} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5118 (ho : Odd 5118) (he : 5118 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5118 = p + 2 * q ∧ ∀ p' ∈ (5118).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5119 (ho : Odd 5119) (he : 5119 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5119 = p + 2 * q ∧ ∀ p' ∈ (5119).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5081, 19, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5119).primeFactors = {5119} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5120 (ho : Odd 5120) (he : 5120 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5120 = p + 2 * q ∧ ∀ p' ∈ (5120).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5121 (ho : Odd 5121) (he : 5121 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5121 = p + 2 * q ∧ ∀ p' ∈ (5121).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5107, 7, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5121).primeFactors = {3, 569} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5122 (ho : Odd 5122) (he : 5122 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5122 = p + 2 * q ∧ ∀ p' ∈ (5122).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5123 (ho : Odd 5123) (he : 5123 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5123 = p + 2 * q ∧ ∀ p' ∈ (5123).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4957, 83, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5123).primeFactors = {47, 109} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5124 (ho : Odd 5124) (he : 5124 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5124 = p + 2 * q ∧ ∀ p' ∈ (5124).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5125 (ho : Odd 5125) (he : 5125 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5125 = p + 2 * q ∧ ∀ p' ∈ (5125).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5003, 61, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5125).primeFactors = {5, 41} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5126 (ho : Odd 5126) (he : 5126 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5126 = p + 2 * q ∧ ∀ p' ∈ (5126).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5127 (ho : Odd 5127) (he : 5127 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5127 = p + 2 * q ∧ ∀ p' ∈ (5127).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5113, 7, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5127).primeFactors = {3, 1709} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5128 (ho : Odd 5128) (he : 5128 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5128 = p + 2 * q ∧ ∀ p' ∈ (5128).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5129 (ho : Odd 5129) (he : 5129 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5129 = p + 2 * q ∧ ∀ p' ∈ (5129).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4651, 239, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5129).primeFactors = {23, 223} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5130 (ho : Odd 5130) (he : 5130 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5130 = p + 2 * q ∧ ∀ p' ∈ (5130).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5131 (ho : Odd 5131) (he : 5131 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5131 = p + 2 * q ∧ ∀ p' ∈ (5131).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4973, 79, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5131).primeFactors = {7, 733} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5132 (ho : Odd 5132) (he : 5132 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5132 = p + 2 * q ∧ ∀ p' ∈ (5132).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5133 (ho : Odd 5133) (he : 5133 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5133 = p + 2 * q ∧ ∀ p' ∈ (5133).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5119, 7, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5133).primeFactors = {3, 29, 59} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5134 (ho : Odd 5134) (he : 5134 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5134 = p + 2 * q ∧ ∀ p' ∈ (5134).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5135 (ho : Odd 5135) (he : 5135 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5135 = p + 2 * q ∧ ∀ p' ∈ (5135).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4933, 101, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5135).primeFactors = {5, 13, 79} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5136 (ho : Odd 5136) (he : 5136 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5136 = p + 2 * q ∧ ∀ p' ∈ (5136).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5137 (ho : Odd 5137) (he : 5137 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5137 = p + 2 * q ∧ ∀ p' ∈ (5137).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4943, 97, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5137).primeFactors = {11, 467} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5138 (ho : Odd 5138) (he : 5138 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5138 = p + 2 * q ∧ ∀ p' ∈ (5138).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5139 (ho : Odd 5139) (he : 5139 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5139 = p + 2 * q ∧ ∀ p' ∈ (5139).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5113, 13, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5139).primeFactors = {3, 571} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5140 (ho : Odd 5140) (he : 5140 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5140 = p + 2 * q ∧ ∀ p' ∈ (5140).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5141 (ho : Odd 5141) (he : 5141 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5141 = p + 2 * q ∧ ∀ p' ∈ (5141).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5119, 11, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5141).primeFactors = {53, 97} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5142 (ho : Odd 5142) (he : 5142 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5142 = p + 2 * q ∧ ∀ p' ∈ (5142).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5143 (ho : Odd 5143) (he : 5143 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5143 = p + 2 * q ∧ ∀ p' ∈ (5143).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5009, 67, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5143).primeFactors = {37, 139} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5144 (ho : Odd 5144) (he : 5144 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5144 = p + 2 * q ∧ ∀ p' ∈ (5144).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5145 (ho : Odd 5145) (he : 5145 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5145 = p + 2 * q ∧ ∀ p' ∈ (5145).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4987, 79, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5145).primeFactors = {3, 5, 7} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5146 (ho : Odd 5146) (he : 5146 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5146 = p + 2 * q ∧ ∀ p' ∈ (5146).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5147 (ho : Odd 5147) (he : 5147 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5147 = p + 2 * q ∧ ∀ p' ∈ (5147).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨5113, 17, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5147).primeFactors = {5147} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  subst hp'; decide +kernel
private theorem exists_5148 (ho : Odd 5148) (he : 5148 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5148 = p + 2 * q ∧ ∀ p' ∈ (5148).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_5149 (ho : Odd 5149) (he : 5149 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5149 = p + 2 * q ∧ ∀ p' ∈ (5149).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  refine ⟨4871, 139, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p' hp'
  have hpf : (5149).primeFactors = {19, 271} := by decide +kernel
  rw [hpf] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with h|h
  · subst h; decide +kernel
  · subst h; decide +kernel
private theorem exists_5150 (ho : Odd 5150) (he : 5150 ∉ ({105, 247, 255, 1105} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5150 = p + 2 * q ∧ ∀ p' ∈ (5150).primeFactors, jacobiSym (q : ℤ) p' = 1 :=
  by
  exact absurd ho (by decide)
private theorem exists_block_5001_5020 (m : ℕ) (hlo : 5001 ≤ m) (hhi : m ≤ 5020) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5001 ho he
  · exact exists_5002 ho he
  · exact exists_5003 ho he
  · exact exists_5004 ho he
  · exact exists_5005 ho he
  · exact exists_5006 ho he
  · exact exists_5007 ho he
  · exact exists_5008 ho he
  · exact exists_5009 ho he
  · exact exists_5010 ho he
  · exact exists_5011 ho he
  · exact exists_5012 ho he
  · exact exists_5013 ho he
  · exact exists_5014 ho he
  · exact exists_5015 ho he
  · exact exists_5016 ho he
  · exact exists_5017 ho he
  · exact exists_5018 ho he
  · exact exists_5019 ho he
  · exact exists_5020 ho he
private theorem exists_block_5021_5040 (m : ℕ) (hlo : 5021 ≤ m) (hhi : m ≤ 5040) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5021 ho he
  · exact exists_5022 ho he
  · exact exists_5023 ho he
  · exact exists_5024 ho he
  · exact exists_5025 ho he
  · exact exists_5026 ho he
  · exact exists_5027 ho he
  · exact exists_5028 ho he
  · exact exists_5029 ho he
  · exact exists_5030 ho he
  · exact exists_5031 ho he
  · exact exists_5032 ho he
  · exact exists_5033 ho he
  · exact exists_5034 ho he
  · exact exists_5035 ho he
  · exact exists_5036 ho he
  · exact exists_5037 ho he
  · exact exists_5038 ho he
  · exact exists_5039 ho he
  · exact exists_5040 ho he
private theorem exists_block_5041_5060 (m : ℕ) (hlo : 5041 ≤ m) (hhi : m ≤ 5060) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5041 ho he
  · exact exists_5042 ho he
  · exact exists_5043 ho he
  · exact exists_5044 ho he
  · exact exists_5045 ho he
  · exact exists_5046 ho he
  · exact exists_5047 ho he
  · exact exists_5048 ho he
  · exact exists_5049 ho he
  · exact exists_5050 ho he
  · exact exists_5051 ho he
  · exact exists_5052 ho he
  · exact exists_5053 ho he
  · exact exists_5054 ho he
  · exact exists_5055 ho he
  · exact exists_5056 ho he
  · exact exists_5057 ho he
  · exact exists_5058 ho he
  · exact exists_5059 ho he
  · exact exists_5060 ho he
private theorem exists_block_5061_5080 (m : ℕ) (hlo : 5061 ≤ m) (hhi : m ≤ 5080) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5061 ho he
  · exact exists_5062 ho he
  · exact exists_5063 ho he
  · exact exists_5064 ho he
  · exact exists_5065 ho he
  · exact exists_5066 ho he
  · exact exists_5067 ho he
  · exact exists_5068 ho he
  · exact exists_5069 ho he
  · exact exists_5070 ho he
  · exact exists_5071 ho he
  · exact exists_5072 ho he
  · exact exists_5073 ho he
  · exact exists_5074 ho he
  · exact exists_5075 ho he
  · exact exists_5076 ho he
  · exact exists_5077 ho he
  · exact exists_5078 ho he
  · exact exists_5079 ho he
  · exact exists_5080 ho he
private theorem exists_block_5081_5100 (m : ℕ) (hlo : 5081 ≤ m) (hhi : m ≤ 5100) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5081 ho he
  · exact exists_5082 ho he
  · exact exists_5083 ho he
  · exact exists_5084 ho he
  · exact exists_5085 ho he
  · exact exists_5086 ho he
  · exact exists_5087 ho he
  · exact exists_5088 ho he
  · exact exists_5089 ho he
  · exact exists_5090 ho he
  · exact exists_5091 ho he
  · exact exists_5092 ho he
  · exact exists_5093 ho he
  · exact exists_5094 ho he
  · exact exists_5095 ho he
  · exact exists_5096 ho he
  · exact exists_5097 ho he
  · exact exists_5098 ho he
  · exact exists_5099 ho he
  · exact exists_5100 ho he
private theorem exists_block_5101_5120 (m : ℕ) (hlo : 5101 ≤ m) (hhi : m ≤ 5120) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5101 ho he
  · exact exists_5102 ho he
  · exact exists_5103 ho he
  · exact exists_5104 ho he
  · exact exists_5105 ho he
  · exact exists_5106 ho he
  · exact exists_5107 ho he
  · exact exists_5108 ho he
  · exact exists_5109 ho he
  · exact exists_5110 ho he
  · exact exists_5111 ho he
  · exact exists_5112 ho he
  · exact exists_5113 ho he
  · exact exists_5114 ho he
  · exact exists_5115 ho he
  · exact exists_5116 ho he
  · exact exists_5117 ho he
  · exact exists_5118 ho he
  · exact exists_5119 ho he
  · exact exists_5120 ho he
private theorem exists_block_5121_5140 (m : ℕ) (hlo : 5121 ≤ m) (hhi : m ≤ 5140) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5121 ho he
  · exact exists_5122 ho he
  · exact exists_5123 ho he
  · exact exists_5124 ho he
  · exact exists_5125 ho he
  · exact exists_5126 ho he
  · exact exists_5127 ho he
  · exact exists_5128 ho he
  · exact exists_5129 ho he
  · exact exists_5130 ho he
  · exact exists_5131 ho he
  · exact exists_5132 ho he
  · exact exists_5133 ho he
  · exact exists_5134 ho he
  · exact exists_5135 ho he
  · exact exists_5136 ho he
  · exact exists_5137 ho he
  · exact exists_5138 ho he
  · exact exists_5139 ho he
  · exact exists_5140 ho he
private theorem exists_block_5141_5150 (m : ℕ) (hlo : 5141 ≤ m) (hhi : m ≤ 5150) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  interval_cases m
  · exact exists_5141 ho he
  · exact exists_5142 ho he
  · exact exists_5143 ho he
  · exact exists_5144 ho he
  · exact exists_5145 ho he
  · exact exists_5146 ho he
  · exact exists_5147 ho he
  · exact exists_5148 ho he
  · exact exists_5149 ho he
  · exact exists_5150 ho he

private theorem exists_of_range (m : ℕ) (hn : 5000 < m) (hN : m ≤ 5150) (ho : Odd m) (he : m ∉ ({105, 247, 255, 1105} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  rcases Nat.lt_or_ge m 5021 with h5021 | h5021
  · exact exists_block_5001_5020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021) ho he
  rcases Nat.lt_or_ge m 5041 with h5041 | h5041
  · exact exists_block_5021_5040 m h5021 (Nat.lt_succ_iff.mp h5041) ho he
  rcases Nat.lt_or_ge m 5061 with h5061 | h5061
  · exact exists_block_5041_5060 m h5041 (Nat.lt_succ_iff.mp h5061) ho he
  rcases Nat.lt_or_ge m 5081 with h5081 | h5081
  · exact exists_block_5061_5080 m h5061 (Nat.lt_succ_iff.mp h5081) ho he
  rcases Nat.lt_or_ge m 5101 with h5101 | h5101
  · exact exists_block_5081_5100 m h5081 (Nat.lt_succ_iff.mp h5101) ho he
  rcases Nat.lt_or_ge m 5121 with h5121 | h5121
  · exact exists_block_5101_5120 m h5101 (Nat.lt_succ_iff.mp h5121) ho he
  rcases Nat.lt_or_ge m 5141 with h5141 | h5141
  · exact exists_block_5121_5140 m h5121 (Nat.lt_succ_iff.mp h5141) ho he
  exact exists_block_5141_5150 m h5141 hN ho he

def H1 : Prop :=
  ∀ m : ℕ, 5000 < m → m ≤ 5150 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1

def H2 : Prop :=
  ∀ m : ℕ, 5150 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1

theorem H1_holds : H1 := by
  intro m hn hN ho he
  exact exists_of_range m hn hN ho he

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho he
  rcases Nat.lt_or_ge 5150 m with h | h
  · exact h2 m h ho he
  · exact h1 m hm h ho he

end OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1
