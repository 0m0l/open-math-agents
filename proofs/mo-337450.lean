import OMAStatements.S_mo_337450
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open OMA.S_mo_337450

namespace OMA.P_mo_337450

lemma pairSub {d : ℕ} (x y v : Fin d → ℤ) :
    pairing (fun i => x i - y i) v = pairing x v - pairing y v := by
  simp [pairing, sub_mul, Finset.sum_sub_distrib]

lemma pairAdd {d : ℕ} (x y v : Fin d → ℤ) :
    pairing (fun i => x i + y i) v = pairing x v + pairing y v := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

lemma projectiveCast {n : ℕ} (m : Fin n → ℤ) (j : Fin n) :
    pairing m (projSpaceRay n j.castSucc) = m j := by
  simp [pairing, projSpaceRay, Nat.ne_of_lt j.isLt, mul_ite,
    show ∀ i : Fin n, (i.val = j.val) ↔ i = j from fun i => Fin.ext_iff.symm]

lemma projectiveLast {n : ℕ} (m : Fin n → ℤ) :
    pairing m (projSpaceRay n (Fin.last n)) = -(∑ i, m i) := by
  simp [pairing, projSpaceRay, Finset.sum_neg_distrib]

lemma projectiveSum {n : ℕ} (m : Fin n → ℤ) :
    (∑ ρ, pairing m (projSpaceRay n ρ)) = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [projectiveCast, projectiveLast]

lemma projectiveLift {n : ℕ} (a : Fin (n + 1) → ℤ) (ha : ∑ ρ, a ρ = 0) :
    ∃ m : Fin n → ℤ, (fun ρ => pairing m (projSpaceRay n ρ)) = a := by
  refine ⟨fun i => a i.castSucc, funext (Fin.lastCases ?_ ?_)⟩
  · rw [projectiveLast]
    rw [Fin.sum_univ_castSucc] at ha
    linarith
  · intro i
    exact projectiveCast _ i

lemma projectiveBasis {n : ℕ} (σ : Fin (n + 1)) (a : Fin (n + 1) → ℤ) :
    ∃! m : Fin n → ℤ, ∀ ρ ∈ projSpaceConeRays n σ, pairing m (projSpaceRay n ρ) = a ρ := by
  let b : Fin (n + 1) → ℤ := fun ρ => a ρ - if ρ = σ then ∑ j, a j else 0
  have hb : ∑ ρ, b ρ = 0 := by simp [b, Finset.sum_sub_distrib]
  obtain ⟨m, hm⟩ := projectiveLift b hb
  refine ⟨m, fun ρ hρ => ?_, fun x hx => ?_⟩
  · rw [congrFun hm ρ]
    simp [b, (Finset.mem_erase.mp hρ).1]
  · have h (ρ) (hρ : ρ ∈ Finset.univ.erase σ) :
        pairing x (projSpaceRay n ρ) = pairing m (projSpaceRay n ρ) := by
      rw [hx ρ hρ, congrFun hm ρ]
      simp [b, (Finset.mem_erase.mp hρ).1]
    have hs := Finset.sum_congr rfl h
    have hxsum := projectiveSum x
    have hmsum := projectiveSum m
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ σ)] at hxsum hmsum
    have hσ : pairing x (projSpaceRay n σ) = pairing m (projSpaceRay n σ) := by
      rw [hs] at hxsum
      linarith
    funext i
    simpa only [projectiveCast] using
      (by
        by_cases hi : i.castSucc = σ
        · simpa only [hi] using hσ
        · exact h _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) :
        pairing x (projSpaceRay n i.castSucc) = pairing m (projSpaceRay n i.castSucc))

lemma hirz0 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 0) = m 0 := by
  simp [pairing, Fin.sum_univ_two, hirzebruchRay]

lemma hirz1 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 1) = m 1 := by
  simp [pairing, Fin.sum_univ_two, hirzebruchRay]

lemma hirz2 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 2) = -m 0 + r * m 1 := by
  simp [pairing, Fin.sum_univ_two, hirzebruchRay, mul_comm]

lemma hirz3 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 3) = -m 1 := by
  simp [pairing, Fin.sum_univ_two, hirzebruchRay]

lemma hirzBasis (r : ℤ) (σ : Fin 4) (a : Fin 4 → ℤ) :
    ∃! m : Fin 2 → ℤ, ∀ ρ ∈ hirzebruchConeRays σ, pairing m (hirzebruchRay r ρ) = a ρ := by
  fin_cases σ
  · refine ⟨![a 0, a 1], ?_, ?_⟩
    · intro ρ hρ
      fin_cases ρ <;> simp_all [hirzebruchConeRays, hirz0, hirz1]
    · intro x hx
      have h0 := hx 0 (by decide)
      have h1 := hx 1 (by decide)
      funext i
      fin_cases i
      · simpa [hirz0] using h0
      · simpa [hirz1] using h1
  · refine ⟨![r * a 1 - a 2, a 1], ?_, ?_⟩
    · intro ρ hρ
      fin_cases ρ <;> simp_all [hirzebruchConeRays, hirz1, hirz2] <;> ring
    · intro x hx
      have h1 := hx 1 (by decide)
      have h2 := hx 2 (by decide)
      rw [hirz1] at h1
      rw [hirz2, h1] at h2
      funext i
      fin_cases i <;> simp <;> linarith
  · refine ⟨![-r * a 3 - a 2, -a 3], ?_, ?_⟩
    · intro ρ hρ
      fin_cases ρ <;> simp_all [hirzebruchConeRays, hirz2, hirz3] <;> ring
    · intro x hx
      have h2 := hx 2 (by decide)
      have h3 := hx 3 (by decide)
      have h1 : x 1 = -a 3 := by rw [hirz3] at h3; linarith
      rw [hirz2, h1] at h2
      funext i
      fin_cases i <;> simp <;> linarith
  · refine ⟨![a 0, -a 3], ?_, ?_⟩
    · intro ρ hρ
      fin_cases ρ <;> simp_all [hirzebruchConeRays, hirz0, hirz3]
    · intro x hx
      have h0 := hx 0 (by decide)
      have h3 := hx 3 (by decide)
      rw [hirz0] at h0
      rw [hirz3] at h3
      funext i
      fin_cases i <;> simp <;> linarith

end OMA.P_mo_337450

open OMA.P_mo_337450

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_337450.main := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro d k v w m hm
    unfold pairing
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro j _
    calc
      0 ≤ (w j : ℤ) * pairing m (v j) := mul_nonneg (Int.natCast_nonneg _) (hm j)
      _ = _ := by
        rw [pairing, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  · intro d k₁ k₂ v₁ v₂ m₀ h₁ h₂ m s hm j₁ j₂ hj
    have hn := h₂ j₂
    change 0 ≤ pairing (fun i => -m₀ i) (v₂ j₂) at hn
    rw [← hj] at hn
    simp only [pairing, neg_mul, Finset.sum_neg_distrib, neg_nonneg] at hn
    have hz := le_antisymm hn (h₁ j₁)
    rw [pairSub]
    simp only [pairing, mul_assoc, ← Finset.mul_sum]
    rw [hz, mul_zero, sub_zero]
    exact hm j₁
  · intro d r c F
    let base : Fin c := ⟨0, F.nonempty_cones⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro K _ u₁ u₂ g₁ g₂ h₁ h₂
      constructor
      · exact fun h => h.2.2.choose_spec.2.2
      · intro hg
        refine ⟨h₁, h₂, fun σ => u₂ base σ / u₁ base σ, ?_, ?_, hg⟩
        · intro σ
          exact div_ne_zero (h₂.1.1 _ _) (h₁.1.1 _ _)
        · intro σ τ
          dsimp only
          rw [← h₁.1.2 base σ τ, ← h₂.1.2 base σ τ]
          field_simp [h₁.1.1, h₂.1.1] <;> ring
    · intro K _ g hg
      exact ⟨fun _ _ => 1, ⟨fun _ _ => one_ne_zero, fun _ _ _ => one_mul 1⟩, hg⟩
    · intro a
      choose m hm using fun σ => (F.smooth_basis σ a).exists
      refine ⟨fun σ τ i => m τ i - m σ i, ⟨⟨m, hm, fun _ _ _ => rfl⟩, ?_⟩, ?_⟩
      · refine ⟨?_, fun σ τ ω i => by ring⟩
        intro σ τ ρ hσ hτ
        rw [pairSub, hm τ ρ hτ, hm σ ρ hσ, sub_self]
      · rintro g ⟨⟨x, hx, hg⟩, _⟩
        have h (σ) : x σ = m σ := (F.smooth_basis σ a).unique (hx σ) (hm σ)
        funext σ τ i
        rw [hg, h σ, h τ]
    · rintro a₁ a₂ g₁ g₂ ⟨x, hx, hg₁⟩ ⟨y, hy, hg₂⟩
      refine ⟨fun σ i => x σ i + y σ i, ?_, ?_⟩
      · intro σ ρ hρ
        rw [pairAdd, hx σ ρ hρ, hy σ ρ hρ]
      · intro σ τ i
        dsimp only
        rw [hg₁, hg₂]
        ring
    · intro g hg
      choose σ hσ using F.ray_covered
      refine ⟨fun ρ => pairing (g base (σ ρ)) (F.ray ρ), g base, ?_, ?_⟩
      · intro τ ρ hτ
        have he : (fun i => g base (σ ρ) i - g base τ i) = g τ (σ ρ) := by
          funext i
          linarith [hg.2 base τ (σ ρ) i]
        have hp := hg.1 τ (σ ρ) ρ hτ (hσ ρ)
        rw [← he, pairSub] at hp
        linarith
      · intro τ ω i
        linarith [hg.2 base τ ω i]
    · intro a
      constructor
      · rintro ⟨m, hm, hzero⟩
        refine ⟨m base, funext fun ρ => ?_⟩
        obtain ⟨σ, hσ⟩ := F.ray_covered ρ
        have he : m base = m σ := funext fun i => by
          linarith [hzero base σ i]
        exact (congrArg (fun x => pairing x (F.ray ρ)) he).trans (hm σ ρ hσ)
      · rintro ⟨m, hm⟩
        exact ⟨fun _ => m, fun _ ρ _ => congrFun hm ρ, fun _ _ i => (sub_self (m i)).symm⟩
  · intro n hn
    have covered (ρ : Fin (n + 1)) : ∃ σ, ρ ∈ projSpaceConeRays n σ := by
      let σ : Fin (n + 1) := if ρ = 0 then 1 else 0
      have h : (1 : Fin (n + 1)) ≠ 0 := by
        intro he
        have hv := congrArg Fin.val he
        simpa [Fin.val_one, Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] using hv
      refine ⟨σ, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      by_cases hr : ρ = 0 <;> simp_all [σ]
    let F : SmoothFan n (n + 1) (n + 1) :=
      ⟨projSpaceRay n, projSpaceConeRays n, Nat.succ_pos _, covered, projectiveBasis⟩
    refine ⟨F, rfl, rfl, ?_, ?_, ?_⟩
    · intro x y h
      funext i
      simpa [divMap, F, projectiveCast] using congrFun h i.castSucc
    · intro a
      constructor
      · exact projectiveLift a
      · rintro ⟨m, hm⟩
        rw [← hm]
        exact projectiveSum m
    · intro k
      exact ⟨fun ρ => if ρ = 0 then k else 0, by simp⟩
  · intro r
    have covered (ρ : Fin 4) : ∃ σ, ρ ∈ hirzebruchConeRays σ := by
      exact ⟨ρ, by fin_cases ρ <;> decide⟩
    let F : SmoothFan 2 4 4 :=
      ⟨hirzebruchRay r, hirzebruchConeRays, by decide, covered, hirzBasis r⟩
    have h0 (m) : divMap F m 0 = m 0 := hirz0 r m
    have h1 (m) : divMap F m 1 = m 1 := hirz1 r m
    have h2 (m) : divMap F m 2 = -m 0 + r * m 1 := hirz2 r m
    have h3 (m) : divMap F m 3 = -m 1 := hirz3 r m
    refine ⟨F, rfl, rfl, ?_, ?_, ?_⟩
    · intro x y h
      funext i
      fin_cases i
      · simpa [h0] using congrFun h 0
      · simpa [h1] using congrFun h 1
    · intro a
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨![a 0, a 1], ?_⟩
        funext i
        fin_cases i <;> simp [h0, h1, h2, h3] <;> linarith
      · rintro ⟨m, rfl⟩
        constructor <;> simp [h0, h1, h2, h3] <;> ring
    · intro x y
      exact ⟨![x, 0, 0, y], by simp, by simp⟩
