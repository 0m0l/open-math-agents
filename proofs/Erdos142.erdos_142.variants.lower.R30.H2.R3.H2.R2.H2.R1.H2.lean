import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
# Embedding a `k`-AP-free subset of `{1, ..., M}` into `ZMod (4 * M + 1)`

We prove `OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1.H2`:
the canonical image `S` of a `k`-AP-free set `B ⊆ Finset.Icc 1 M` (`4 ≤ k`) in
`ZMod (4 * M + 1)` has no non-trivial `k`-term arithmetic progressions, hence at most
`M` ordered `(a, d)` pairs with `a + i • d ∈ S` for all `i < k`.
-/

namespace OMA.P_Erdos142_R30_H2_R3_H2_R2_H2_R1_H2

open Finset

private lemma ap_of_int_step {k : ℕ} {B : Finset ℕ} (hk : 4 ≤ k)
    (hfree : (B : Set ℕ).IsAPOfLengthFree k)
    (x : Fin k → ℕ) (hxB : ∀ i, x i ∈ B) (δ : ℤ)
    (hstep : ∀ i : ℕ, (hi : i + 1 < k) → (x ⟨i + 1, hi⟩ : ℤ) = (x ⟨i, by omega⟩ : ℤ) + δ) :
    δ = 0 := by
  have hformula : ∀ i : ℕ, (hi : i < k) → (x ⟨i, hi⟩ : ℤ) = (x ⟨0, by omega⟩ : ℤ) + (i : ℤ) * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [hstep i hi, ih (by omega)]
      push_cast
      ring
  have hnoAP : ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ B) := by
    intro a d hd hmem
    let f : Fin k → ℕ := fun i => a + i.val * d
    have hf_inj : Function.Injective f := fun i j hij => by
      simp only [f] at hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij))
    let T : Set ℕ := {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))}
    have hTsub : T ⊆ (B : Set ℕ) := by
      rintro y ⟨n, hn, rfl⟩
      have hnk : n < k := by exact_mod_cast hn
      simpa [smul_eq_mul] using hmem n hnk
    have hTimg : T = f '' Set.univ := by
      ext y
      simp only [T, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, f, smul_eq_mul]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨⟨n, by exact_mod_cast hn⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.val, by exact_mod_cast i.isLt, rfl⟩
    have hTcard : ENat.card T = (k : ℕ∞) := by
      rw [hTimg]
      exact (ENat.card_congr (Equiv.Set.image f Set.univ hf_inj)).symm.trans (by simp)
    have hk1 : (k : ℕ∞) ≤ 1 := hfree T hTsub ⟨a, d, hTcard, rfl⟩
    have hk1' : k ≤ 1 := by exact_mod_cast hk1
    omega
  rcases lt_trichotomy δ 0 with hneg | hzero | hpos
  · exfalso
    let d : ℕ := (-δ).toNat
    have hd_eq : (d : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
    have hd_pos : 0 < d := by omega
    apply hnoAP (x ⟨k - 1, by omega⟩) d hd_pos
    intro i hi
    have h1 := hformula (k - 1) (by omega)
    have h2 := hformula (k - 1 - i) (by omega)
    have heqZ : ((x ⟨k - 1, by omega⟩ + i * d : ℕ) : ℤ) = (x ⟨k - 1 - i, by omega⟩ : ℤ) := by
      push_cast
      rw [hd_eq, h1, h2]
      have hsub : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
      rw [hsub]
      ring
    have heq : x ⟨k - 1, by omega⟩ + i * d = x ⟨k - 1 - i, by omega⟩ := by exact_mod_cast heqZ
    rw [heq]
    exact hxB ⟨k - 1 - i, by omega⟩
  · exact hzero
  · exfalso
    let d : ℕ := δ.toNat
    have hd_eq : (d : ℤ) = δ := Int.toNat_of_nonneg (by omega)
    have hd_pos : 0 < d := by omega
    apply hnoAP (x ⟨0, by omega⟩) d hd_pos
    intro i hi
    have h2 := hformula i hi
    have heqZ : ((x ⟨0, by omega⟩ + i * d : ℕ) : ℤ) = (x ⟨i, hi⟩ : ℤ) := by
      push_cast
      rw [hd_eq, h2]
    have heq : x ⟨0, by omega⟩ + i * d = x ⟨i, hi⟩ := by exact_mod_cast heqZ
    rw [heq]
    exact hxB ⟨i, hi⟩

end OMA.P_Erdos142_R30_H2_R3_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1.H2 := by
  classical
  intro k M hk B hB hfree
  let N := 4 * M + 1
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  let castN : ℕ → ZMod N := fun x => (x : ZMod N)
  have hcast_inj : Set.InjOn castN (B : Set ℕ) := by
    intro x hx y hy heq
    have hxI := Finset.mem_Icc.mp (hB hx)
    have hyI := Finset.mem_Icc.mp (hB hy)
    have hv := congrArg ZMod.val heq
    dsimp [castN] at hv
    rw [ZMod.val_natCast_of_lt (by dsimp [N]; omega), ZMod.val_natCast_of_lt (by dsimp [N]; omega)] at hv
    exact hv
  let S : Finset (ZMod N) := B.image castN
  refine ⟨S, Finset.card_image_of_injOn hcast_inj, ?_⟩
  let P := (S ×ˢ (Finset.univ : Finset (ZMod N))).filter
    (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)
  have hP_sub : P ⊆ S.image (fun a => (a, (0 : ZMod N))) := by
    intro p hp
    obtain ⟨hp_prod, hp_ap⟩ := Finset.mem_filter.mp hp
    have hp1S : p.1 ∈ S := (Finset.mem_product.mp hp_prod).1
    have hmem : ∀ i : Fin k, ∃ x ∈ B, castN x = p.1 + i.val • p.2 := fun i =>
      Finset.mem_image.mp (hp_ap i.val (Finset.mem_range.mpr i.isLt))
    let x : Fin k → ℕ := fun i => Classical.choose (hmem i)
    have hxB : ∀ i, x i ∈ B := fun i => (Classical.choose_spec (hmem i)).1
    have hxEq : ∀ i, (x i : ZMod N) = p.1 + i.val • p.2 := fun i => (Classical.choose_spec (hmem i)).2
    have hxI : ∀ i, 1 ≤ x i ∧ x i ≤ M := fun i => Finset.mem_Icc.mp (hB (hxB i))
    let δ : ℤ := (x ⟨1, by omega⟩ : ℤ) - (x ⟨0, by omega⟩ : ℤ)
    have hδ_cast : (δ : ZMod N) = p.2 := by
      have h0 := hxEq ⟨0, by omega⟩
      have h1 := hxEq ⟨1, by omega⟩
      simp only [zero_smul, add_zero, one_smul] at h0 h1
      dsimp [δ]
      push_cast
      rw [h1, h0]
      ring
    have hstep : ∀ i : ℕ, (hi : i + 1 < k) → (x ⟨i + 1, hi⟩ : ℤ) = (x ⟨i, by omega⟩ : ℤ) + δ := by
      intro i hi
      have hdiff_mod : (((x ⟨i + 1, hi⟩ : ℤ) - ((x ⟨i, by omega⟩ : ℤ) + δ) : ℤ) : ZMod N) = 0 := by
        push_cast
        rw [hxEq ⟨i + 1, hi⟩, hxEq ⟨i, by omega⟩, hδ_cast, succ_nsmul]
        ring
      have hdvd : (N : ℤ) ∣ ((x ⟨i + 1, hi⟩ : ℤ) - ((x ⟨i, by omega⟩ : ℤ) + δ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hdiff_mod
      obtain ⟨q, hq⟩ := hdvd
      have h0 := hxI ⟨0, by omega⟩
      have h1 := hxI ⟨1, by omega⟩
      have hi0 := hxI ⟨i, by omega⟩
      have hi1 := hxI ⟨i + 1, hi⟩
      have hδ_bd : -(M : ℤ) < δ ∧ δ < (M : ℤ) := by dsimp [δ]; omega
      have hdiff_bd : -(2 * (M : ℤ)) < (x ⟨i + 1, hi⟩ : ℤ) - ((x ⟨i, by omega⟩ : ℤ) + δ) ∧
          (x ⟨i + 1, hi⟩ : ℤ) - ((x ⟨i, by omega⟩ : ℤ) + δ) < 2 * (M : ℤ) := by omega
      have hq0 : q = 0 := by
        have hN_eq : (N : ℤ) = 4 * (M : ℤ) + 1 := by omega
        rw [hq, hN_eq] at hdiff_bd
        nlinarith
      rw [hq0, mul_zero] at hq
      linarith
    have hδ0 : δ = 0 :=
      OMA.P_Erdos142_R30_H2_R3_H2_R2_H2_R1_H2.ap_of_int_step hk hfree x hxB δ hstep
    have hp20 : p.2 = 0 := by rw [← hδ_cast, hδ0]; simp
    exact Finset.mem_image.mpr ⟨p.1, hp1S, Prod.ext rfl hp20.symm⟩
  calc P.card
      ≤ (S.image (fun a => (a, (0 : ZMod N)))).card := Finset.card_le_card hP_sub
    _ ≤ S.card := Finset.card_image_le
    _ = B.card := Finset.card_image_of_injOn hcast_inj
    _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hB
    _ = M := by simp
