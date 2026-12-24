import OMAStatements.S_mo_336462
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Real.Archimedean

open OMA.S_mo_336462

private lemma doubleTail_iff_finite {A : Type} (x y : ℤ → A) :
    DoubleTail x y ↔ {k : ℤ | x k ≠ y k}.Finite := by
  classical
  constructor
  · intro hdt
    obtain ⟨N, hN⟩ := hdt 1 zero_lt_one
    have hsub : {k : ℤ | x k ≠ y k} ⊆ ((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ) := by
      intro n hn
      have hlt : n.natAbs < N := by
        by_contra hge
        push Not at hge
        have hd := hN n hge
        have hex : ∃ k : ℕ, ∃ z : ℤ, z.natAbs = k ∧ shift n x z ≠ shift n y z :=
          ⟨0, 0, rfl, by simpa [shift] using hn⟩
        have hfind : Nat.find hex = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact Nat.find_le ⟨0, rfl, by simpa [shift] using hn⟩
        have hd1 : shiftDist (shift n x) (shift n y) = 1 := by
          simp only [shiftDist, dif_pos hex, hfind, Nat.cast_zero, neg_zero, zpow_zero]
        linarith
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    exact (Finset.finite_toSet _).subset hsub
  · intro hfin ε hε
    let S : Finset ℤ := hfin.toFinset
    let M : ℕ := S.sup Int.natAbs
    obtain ⟨R, hR⟩ := exists_nat_gt (1 / ε)
    have hpow : (2 : ℝ) ^ (-(R : ℤ)) < ε := by
      have h1 : (R : ℝ) < (2 : ℝ) ^ R := by
        exact_mod_cast Nat.lt_two_pow_self (n := R)
      have h2 : 1 / ε < (2 : ℝ) ^ R := hR.trans h1
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_iff₀ h2pos]
      rw [div_lt_iff₀ hε] at h2
      linarith
    refine ⟨M + R, fun n hn => ?_⟩
    by_cases hex : ∃ k : ℕ, ∃ z : ℤ, z.natAbs = k ∧ shift n x z ≠ shift n y z
    · simp only [shiftDist, dif_pos hex]
      have hfind_ge : R ≤ Nat.find hex := by
        obtain ⟨z, hz_abs, hz_ne⟩ := Nat.find_spec hex
        have hmem : z + n ∈ S := hfin.mem_toFinset.mpr hz_ne
        have hleM : (z + n).natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hmem
        omega
      have hle : (2 : ℝ) ^ (-(Nat.find hex : ℤ)) ≤ (2 : ℝ) ^ (-(R : ℤ)) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        omega
      exact hle.trans_lt hpow
    · simp only [shiftDist, dif_neg hex]
      exact hε

theorem OMA.solution : type_of% @OMA.S_mo_336462.main := by
  intro A _
  classical
  refine ⟨doubleTail_iff_finite, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [doubleTail_iff_finite]
      simp
    · intro x y h
      rw [doubleTail_iff_finite] at h ⊢
      have : {k : ℤ | y k ≠ x k} = {k : ℤ | x k ≠ y k} := by
        ext k; exact ne_comm
      rwa [this]
    · intro x y z hxy hyz
      rw [doubleTail_iff_finite] at hxy hyz ⊢
      refine (hxy.union hyz).subset fun k hk => ?_
      by_cases h1 : x k = y k
      · exact Or.inr (fun h2 => hk (h1.trans h2))
      · exact Or.inl h1
  · intro n x y
    rw [doubleTail_iff_finite, doubleTail_iff_finite]
    let e : ℤ ≃ ℤ := Equiv.addRight n
    have heq : {k : ℤ | shift n x k ≠ shift n y k} = e ⁻¹' {k : ℤ | x k ≠ y k} := by
      ext k; rfl
    rw [heq]
    constructor
    · exact fun h => h.preimage e.injective.injOn
    · intro h
      have himg : {k : ℤ | x k ≠ y k} = e '' (e ⁻¹' {k : ℤ | x k ≠ y k}) :=
        (e.image_preimage _).symm
      rw [himg]
      exact h.image e
  · intro x
    let S : Set (ℤ → A) := {y : ℤ → A | DoubleTail x y}
    let f : S → Finset (ℤ × A) := fun y =>
      have hfin : {k : ℤ | x k ≠ y.1 k}.Finite := (doubleTail_iff_finite x y.1).mp y.2
      hfin.toFinset.image fun k => (k, y.1 k)
    have hinj : Function.Injective f := by
      intro y₁ y₂ heq
      apply Subtype.ext
      funext k
      have h1 : {k : ℤ | x k ≠ y₁.1 k}.Finite := (doubleTail_iff_finite x y₁.1).mp y₁.2
      have h2 : {k : ℤ | x k ≠ y₂.1 k}.Finite := (doubleTail_iff_finite x y₂.1).mp y₂.2
      by_cases hxk : x k = y₁.1 k
      · by_contra hne
        have hmem2 : (k, y₂.1 k) ∈ f y₂ := by
          refine Finset.mem_image.mpr ⟨k, h2.mem_toFinset.mpr ?_, rfl⟩
          intro hEq; exact hne (hxk.symm.trans hEq)
        rw [← heq] at hmem2
        rcases Finset.mem_image.mp hmem2 with ⟨k', hk', hpair⟩
        have hkk' : k' = k := congrArg Prod.fst hpair
        subst hkk'
        exact (h1.mem_toFinset.mp hk') hxk
      · have hmem1 : (k, y₁.1 k) ∈ f y₁ :=
          Finset.mem_image.mpr ⟨k, h1.mem_toFinset.mpr hxk, rfl⟩
        rw [heq] at hmem1
        rcases Finset.mem_image.mp hmem1 with ⟨k', _, hpair⟩
        have hkk' : k' = k := congrArg Prod.fst hpair
        subst hkk'
        exact (congrArg Prod.snd hpair).symm
    have : Countable S := hinj.countable
    exact Set.countable_coe_iff.mp this
