import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1
import Mathlib

namespace TestR31

lemma apFree_iff_nat {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem zmod_diff_ne_zero (p k : ℕ) (hk : 2 ≤ k) (t : Set (ZMod p)) (a d : ZMod p)
    (hc : ENat.card t = (k : ℕ∞))
    (heq : t = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}) : d ≠ 0 := by
  rintro rfl
  have hsub : t ⊆ {a} := by
    intro y hy
    rw [heq] at hy
    obtain ⟨n, _, rfl⟩ := hy
    simp
  have h1 : t.encard ≤ 1 := by
    have h0 := Set.encard_le_encard hsub
    rwa [Set.encard_singleton] at h0
  have h2 : (k : ℕ∞) ≤ 1 := by
    rw [← hc]
    exact h1
  have h3 : k ≤ 1 := by exact_mod_cast h2
  omega

end TestR31

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro k p hk A hb hAfree
  have hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ (A : Set ℕ) :=
    (TestR31.apFree_iff_nat (by omega : 1 < k)).mp hAfree
  refine ⟨A.image Nat.cast, card_image_of_injOn fun x hx y hy h => ?_, ?_⟩
  · have hxp : x < p := by have hxx := hb x hx; omega
    have hyp : y < p := by have hyy := hb y hy; omega
    have h := (ZMod.natCast_eq_natCast_iff' x y p).1 h
    rwa [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at h
  · intro t ht hAP
    exfalso
    obtain ⟨a, d, hc, heq⟩ := hAP
    have hd : d ≠ 0 := TestR31.zmod_diff_ne_zero p k (by omega) t a d hc heq
    have hmem : ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A.image Nat.cast := by
      intro i hi
      apply ht
      have h1 : a + i • d ∈ t := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, rfl⟩
      simpa [smul_eq_mul] using h1
    choose! f m e using fun i j => mem_image.1 (hmem i j)
    have e0 := e 0 (by omega)
    have e1 := e 1 (by omega)
    have key i : i < k → (f i : ℤ) = f 0 + i * (f 1 - f 0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        intro j
        have c := ih (by omega)
        have hbi := hb _ (m i (by omega))
        have hbs := hb _ (m _ j)
        have hb0 := hb _ (m 0 (by omega))
        have hb1 := hb _ (m 1 (by omega))
        have z : (p : ℤ) ∣ f (i + 1) - f i - (f 1 - f 0) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [e _ j, e i (by omega), e1, e0]
          push_cast
          ring
        have := Int.eq_zero_of_abs_lt_dvd z (by rw [abs_lt]; omega)
        push_cast
        linarith
    rcases lt_trichotomy (f 0) (f 1) with l | l | l
    · exact hno ⟨f 0, f 1 - f 0, by omega, fun i j => by
        have hnateq : f 0 + i * (f 1 - f 0) = f i := by
          zify [l.le]
          rw [key i j]
        simpa [hnateq] using m i j⟩
    · exact hd (by simpa [← l, e0] using e1)
    · exact hno ⟨f (k - 1), f 0 - f 1, by omega, fun i j => by
        have hnateq : f (k - 1) + i * (f 0 - f 1) = f (k - 1 - i) := by
          zify [l.le]
          rw [key _ (by omega), key (k - 1 - i) (by omega), (by omega : ((k - 1 - i : ℕ) : ℤ) = (k - 1 : ℕ) - i)]
          ring
        simpa [hnateq] using m (k - 1 - i) (by omega)⟩
