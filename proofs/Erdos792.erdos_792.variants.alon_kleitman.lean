import FormalConjectures.ErdosProblems.«792»

-- Problem: Erdős Problem 792 — alon kleitman
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/792.lean:123 (declaration Erdos792.erdos_792.variants.alon_kleitman)
-- Shortened from the previously merged proof: same mod-p averaging argument, tighter steps.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

lemma OMA.vs (p k : ℕ) (hp : p = 3 * k + 2) [NeZero p] (u v : ZMod p)
    (hu : u.val ∈ Icc (k + 1) (2 * k + 1)) (hv : v.val ∈ Icc (k + 1) (2 * k + 1))
    (hw : (u + v).val ∈ Icc (k + 1) (2 * k + 1)) : False := by
  simp only [mem_Icc, ZMod.val_add] at *
  rcases Nat.lt_or_ge (u.val + v.val) p with h | h
  · rw [Nat.mod_eq_of_lt h] at hw; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hw; omega

lemma OMA.cs (p k : ℕ) (hp : p = 3 * k + 2) [NeZero p] :
    #(univ.filter (fun y : ZMod p => y.val ∈ Icc (k + 1) (2 * k + 1))) = k + 1 := by
  have : (univ.filter (fun y : ZMod p => y.val ∈ Icc (k + 1) (2 * k + 1))) =
      (Icc (k + 1) (2 * k + 1)).image (fun n : ℕ => (n : ZMod p)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun h => ⟨y.val, h, ZMod.natCast_zmod_val y⟩, ?_⟩
    rintro ⟨n, hn, rfl⟩
    rwa [ZMod.val_cast_of_lt (by simp only [mem_Icc] at hn; omega)]
  rw [this, card_image_of_injOn]
  · simp only [Nat.card_Icc]; omega
  intro m hm n hn h
  simp only [coe_Icc, Set.mem_Icc] at hm hn
  simpa [ZMod.val_cast_of_lt (by omega : m < p), ZMod.val_cast_of_lt (by omega : n < p)] using congrArg ZMod.val h

theorem OMA.solution : type_of% @Erdos792.erdos_792.variants.alon_kleitman := by
  intro A hpos hcard
  obtain ⟨p, hpM, hp, hp3⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3) (a := 2)
    (IsUnit.of_mul_eq_one 2 rfl) (A.sup Int.toNat)
  have hp3' : p % 3 = 2 := by rw [← ZMod.val_natCast, hp3]; rfl
  have := Fact.mk hp
  obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
  let B := fun x : ZMod p => A.filter (fun a : ℤ => ((a : ZMod p) * x).val ∈ Icc (k + 1) (2 * k + 1))
  have hne : ∀ a ∈ A, (a : ZMod p) ≠ 0 := fun a ha h => by
    have := Int.le_of_dvd (hpos a ha) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    have := le_sup (f := Int.toNat) ha
    have := hpos a ha
    omega
  have hsum : ∑ x : ZMod p, #(B x) = #A * (k + 1) := by
    simp only [B, card_filter]
    rw [sum_comm, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have := Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod p) (hne a ha))
      (fun y => if y.val ∈ Icc (k + 1) (2 * k + 1) then 1 else 0)
    simp only [Equiv.mulLeft₀_apply] at this
    rw [one_mul, this, ← card_filter, OMA.cs p k hk]
  have hex : ∃ x, #A < 3 * #(B x) := by
    by_contra! hcon
    have h1 : ∑ x : ZMod p, 3 * #(B x) ≤ ∑ _x : ZMod p, #A := sum_le_sum fun x _ => hcon x
    rw [← mul_sum, hsum, sum_const, card_univ, ZMod.card, smul_eq_mul, hk] at h1
    nlinarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨B x, filter_subset _ _, ?_, by omega⟩
  rw [isSumFree_iff]
  intro u hu v hv huv
  simp only [B, coe_filter, Set.mem_setOf_eq] at hu hv huv
  refine OMA.vs p k hk ((u : ZMod p) * x) ((v : ZMod p) * x) hu.2 hv.2 ?_
  have := huv.2; push_cast at this; rwa [add_mul] at this
