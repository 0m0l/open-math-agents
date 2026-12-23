import OMAStatements.S_mo_337450
import Mathlib.Tactic

namespace OMA.S_mo_337450_proof

open OMA.S_mo_337450

private lemma pairing_add_left {d : ℕ} (a b v : Fin d → ℤ) :
    pairing (fun i => a i + b i) v = pairing a v + pairing b v := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

private lemma pairing_sub_left {d : ℕ} (a b v : Fin d → ℤ) :
    pairing (fun i => a i - b i) v = pairing a v - pairing b v := by
  simp [pairing, sub_mul, Finset.sum_sub_distrib]

private lemma pairing_neg_left {d : ℕ} (a v : Fin d → ℤ) :
    pairing (fun i => -a i) v = -pairing a v := by
  simp [pairing, Finset.sum_neg_distrib]

private lemma pairing_smul_left {d : ℕ} (z : ℤ) (a v : Fin d → ℤ) :
    pairing (fun i => z * a i) v = z * pairing a v := by
  simp [pairing, mul_assoc, Finset.mul_sum]

private lemma cocharacter_sum {d k : ℕ} (v : Fin k → (Fin d → ℤ))
    (w : Fin k → ℕ) (m : Fin d → ℤ) (hm : InDualMonoid v m) :
    0 ≤ pairing m (fun i => ∑ j : Fin k, (w j : ℤ) * v j i) := by
  unfold pairing
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro j _
  have h : ∑ i : Fin d, m i * ((w j : ℤ) * v j i) =
      (w j : ℤ) * pairing m (v j) := by
    unfold pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact mul_nonneg (Int.natCast_nonneg (w j)) (hm j)

private lemma face_localization {d k₁ k₂ : ℕ}
    (v₁ : Fin k₁ → (Fin d → ℤ)) (v₂ : Fin k₂ → (Fin d → ℤ))
    (m₀ : Fin d → ℤ) (h₁ : InDualMonoid v₁ m₀)
    (h₂ : InDualMonoid v₂ (fun i => -m₀ i)) (m : Fin d → ℤ) (s : ℕ)
    (hm : InDualMonoid v₁ m) (j₁ : Fin k₁) (j₂ : Fin k₂) (hv : v₁ j₁ = v₂ j₂) :
    0 ≤ pairing (fun i => m i - (s : ℤ) * m₀ i) (v₁ j₁) := by
  have hn : 0 ≤ -pairing m₀ (v₁ j₁) := by
    rw [← pairing_neg_left, hv]
    exact h₂ j₂
  have hz : pairing m₀ (v₁ j₁) = 0 := by
    have hp := h₁ j₁
    omega
  rw [pairing_sub_left, pairing_smul_left, hz, mul_zero, sub_zero]
  exact hm j₁

private lemma unit_at {K : Type*} [Field K] {c : ℕ} {u : Fin c → Fin c → K}
    (hu : IsUnitCocycle u) (o σ τ : Fin c) :
    u σ τ = (u o σ)⁻¹ * u o τ := by
  obtain ⟨hn, hc⟩ := hu
  rw [← hc o σ τ, inv_mul_cancel_left₀ (hn o σ)]

private lemma cohomologous_iff {d r c : ℕ} (F : SmoothFan d r c) {K : Type*} [Field K]
    (u₁ u₂ : Fin c → Fin c → K) (g₁ g₂ : Fin c → Fin c → (Fin d → ℤ))
    (h₁ : IsPicCocycle F u₁ g₁) (h₂ : IsPicCocycle F u₂ g₂) :
    PicCohomologous F u₁ g₁ u₂ g₂ ↔ g₂ = g₁ := by
  constructor
  · rintro ⟨_, _, b, hb, hrel, hg⟩
    exact hg
  · intro hg
    have hu₁ : IsUnitCocycle u₁ := h₁.1
    have hu₂ : IsUnitCocycle u₂ := h₂.1
    have hn₁ : ∀ σ τ, u₁ σ τ ≠ 0 := hu₁.1
    have hn₂ : ∀ σ τ, u₂ σ τ ≠ 0 := hu₂.1
    let o : Fin c := ⟨0, F.nonempty_cones⟩
    refine ⟨h₁, h₂, fun σ => u₂ o σ * (u₁ o σ)⁻¹, ?_, ?_, hg⟩
    · intro σ
      exact mul_ne_zero (hn₂ o σ) (inv_ne_zero (hn₁ o σ))
    · intro σ τ
      change u₂ σ τ = (u₂ o σ * (u₁ o σ)⁻¹)⁻¹ *
        (u₂ o τ * (u₁ o τ)⁻¹) * u₁ σ τ
      rw [unit_at hu₂ o σ τ, unit_at hu₁ o σ τ, mul_inv_rev, inv_inv]
      symm
      calc
        _ = ((u₁ o σ * (u₁ o σ)⁻¹) * (u₁ o τ * (u₁ o τ)⁻¹)) *
              ((u₂ o σ)⁻¹ * u₂ o τ) := by ring
        _ = _ := by simp [mul_inv_cancel₀ (hn₁ o σ), mul_inv_cancel₀ (hn₁ o τ)]

private lemma lift_monomial {d r c : ℕ} (F : SmoothFan d r c) {K : Type*} [Field K]
    (g : Fin c → Fin c → (Fin d → ℤ)) (hg : IsMonomialCocycle F g) :
    ∃ u : Fin c → Fin c → K, IsPicCocycle F u g :=
  ⟨fun _ _ => 1, ⟨fun _ _ => one_ne_zero, fun _ _ _ => mul_one 1⟩, hg⟩

private lemma associated_unique {d r c : ℕ} (F : SmoothFan d r c) (a : Fin r → ℤ) :
    ∃! g : Fin c → Fin c → (Fin d → ℤ),
      AssociatedCocycle F a g ∧ IsMonomialCocycle F g := by
  choose m hm hm_unique using fun σ => F.smooth_basis σ a
  let g : Fin c → Fin c → (Fin d → ℤ) := fun σ τ i => m τ i - m σ i
  refine ⟨g, ⟨⟨m, hm, fun _ _ _ => rfl⟩, ?_, ?_⟩, ?_⟩
  · intro σ τ ρ hσ hτ
    change pairing (fun i => m τ i - m σ i) (F.ray ρ) = 0
    rw [pairing_sub_left, hm τ ρ hτ, hm σ ρ hσ, sub_self]
  · intro σ τ ω i
    change (m τ i - m σ i) + (m ω i - m τ i) = m ω i - m σ i
    ring
  · rintro g' ⟨⟨m', hm', hg'⟩, _⟩
    have h : ∀ s, m' s = m s := fun s => hm_unique s (m' s) (hm' s)
    funext σ τ i
    rw [hg' σ τ i, h τ, h σ]

private lemma associated_add {d r c : ℕ} (F : SmoothFan d r c) (a₁ a₂ : Fin r → ℤ)
    (g₁ g₂ : Fin c → Fin c → (Fin d → ℤ))
    (h₁ : AssociatedCocycle F a₁ g₁) (h₂ : AssociatedCocycle F a₂ g₂) :
    AssociatedCocycle F (fun ρ => a₁ ρ + a₂ ρ) (fun σ τ i => g₁ σ τ i + g₂ σ τ i) := by
  obtain ⟨m₁, hm₁, hg₁⟩ := h₁
  obtain ⟨m₂, hm₂, hg₂⟩ := h₂
  refine ⟨fun σ i => m₁ σ i + m₂ σ i, ?_, ?_⟩
  · intro σ ρ hρ
    rw [pairing_add_left, hm₁ σ ρ hρ, hm₂ σ ρ hρ]
  · intro σ τ i
    change g₁ σ τ i + g₂ σ τ i = (m₁ τ i + m₂ τ i) - (m₁ σ i + m₂ σ i)
    rw [hg₁ σ τ i, hg₂ σ τ i]
    ring

private lemma associated_surjective {d r c : ℕ} (F : SmoothFan d r c)
    (g : Fin c → Fin c → (Fin d → ℤ)) (hg : IsMonomialCocycle F g) :
    ∃ a : Fin r → ℤ, AssociatedCocycle F a g := by
  let o : Fin c := ⟨0, F.nonempty_cones⟩
  choose cone hcone using F.ray_covered
  have hdiff (σ τ : Fin c) : (fun i => g o τ i - g o σ i) = g σ τ := by
    funext i
    have h := hg.2 o σ τ i
    omega
  refine ⟨fun ρ => pairing (g o (cone ρ)) (F.ray ρ), g o, ?_, ?_⟩
  · intro σ ρ hρ
    have h := hg.1 (cone ρ) σ ρ (hcone ρ) hρ
    rw [← hdiff, pairing_sub_left] at h
    exact sub_eq_zero.mp h
  · intro σ τ i
    exact (congrFun (hdiff σ τ) i).symm

private lemma associated_zero_iff {d r c : ℕ} (F : SmoothFan d r c) (a : Fin r → ℤ) :
    AssociatedCocycle F a (fun _ _ _ => 0) ↔ ∃ m : Fin d → ℤ, divMap F m = a := by
  constructor
  · rintro ⟨m, hm, hz⟩
    let o : Fin c := ⟨0, F.nonempty_cones⟩
    refine ⟨m o, funext fun ρ => ?_⟩
    obtain ⟨σ, hσ⟩ := F.ray_covered ρ
    have heq : m σ = m o := by
      funext i
      have h := hz o σ i
      change (0 : ℤ) = m σ i - m o i at h
      exact sub_eq_zero.mp h.symm
    change pairing (m o) (F.ray ρ) = a ρ
    rw [← heq]
    exact hm σ ρ hσ
  · rintro ⟨m, rfl⟩
    exact ⟨fun _ => m, fun _ _ _ => rfl, fun _ _ _ => (sub_self _).symm⟩

private def proj_eval (n : ℕ) (m : Fin n → ℤ) (ρ : Fin (n + 1)) : ℤ :=
  pairing m (projSpaceRay n ρ)

private lemma proj_eval_castSucc (n : ℕ) (m : Fin n → ℤ) (k : Fin n) :
    proj_eval n m (Fin.castSucc k) = m k := by
  calc
    _ = ∑ i : Fin n, if i = k then m i else 0 := by
      unfold proj_eval pairing
      apply Finset.sum_congr rfl
      intro i _
      have hk : k.val ≠ n := Nat.ne_of_lt k.isLt
      by_cases h : i = k
      · subst i
        simp [projSpaceRay, hk]
      · have hv : i.val ≠ k.val := fun he => h (Fin.ext he)
        simp [projSpaceRay, hk, h, hv]
    _ = _ := by simp

private lemma proj_eval_last (n : ℕ) (m : Fin n → ℤ) :
    proj_eval n m (Fin.last n) = - ∑ i : Fin n, m i := by
  simp [proj_eval, pairing, projSpaceRay, Finset.sum_neg_distrib]

private lemma proj_sum (n : ℕ) (m : Fin n → ℤ) :
    ∑ ρ : Fin (n + 1), proj_eval n m ρ = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [proj_eval_castSucc, proj_eval_last]

private lemma proj_injective (n : ℕ) : Function.Injective (proj_eval n) := by
  intro m m' h
  funext i
  simpa only [proj_eval_castSucc] using congrFun h (Fin.castSucc i)

private lemma proj_image (n : ℕ) (a : Fin (n + 1) → ℤ) :
    (∑ ρ : Fin (n + 1), a ρ) = 0 ↔ ∃ m, proj_eval n m = a := by
  constructor
  · intro ha
    rw [Fin.sum_univ_castSucc] at ha
    refine ⟨fun i => a (Fin.castSucc i), ?_⟩
    funext ρ
    refine Fin.lastCases ?_ (fun i => ?_) ρ
    · rw [proj_eval_last]
      omega
    · exact proj_eval_castSucc n _ i
  · rintro ⟨m, rfl⟩
    exact proj_sum n m

private lemma proj_smooth_basis (n : ℕ) (σ : Fin (n + 1)) (a : Fin (n + 1) → ℤ) :
    ∃! m : Fin n → ℤ, ∀ ρ ∈ projSpaceConeRays n σ, proj_eval n m ρ = a ρ := by
  let s := (Finset.univ : Finset (Fin (n + 1))).erase σ
  let b : Fin (n + 1) → ℤ := fun ρ => if ρ = σ then -(∑ j ∈ s, a j) else a ρ
  have hb (ρ : Fin (n + 1)) (hρ : ρ ∈ s) : b ρ = a ρ :=
    if_neg (Finset.ne_of_mem_erase hρ)
  have hsum : ∑ ρ : Fin (n + 1), b ρ = 0 := by
    rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ σ)]
    change b σ + ∑ j ∈ s, b j = 0
    rw [Finset.sum_congr rfl hb]
    simp [b]
  obtain ⟨m, hm⟩ := (proj_image n b).mp hsum
  refine ⟨m, ?_, ?_⟩
  · intro ρ hρ
    rw [hm, hb ρ hρ]
  · intro m' hm'
    apply proj_injective n
    rw [hm]
    have hagree (ρ : Fin (n + 1)) (hρ : ρ ∈ s) : proj_eval n m' ρ = b ρ :=
      (hm' ρ hρ).trans (hb ρ hρ).symm
    funext ρ
    by_cases hρ : ρ = σ
    · subst ρ
      have hs := Finset.add_sum_erase Finset.univ (proj_eval n m') (Finset.mem_univ σ)
      have ht := Finset.add_sum_erase Finset.univ b (Finset.mem_univ σ)
      rw [proj_sum] at hs
      rw [hsum] at ht
      change proj_eval n m' σ + ∑ j ∈ s, proj_eval n m' j = 0 at hs
      change b σ + ∑ j ∈ s, b j = 0 at ht
      rw [Finset.sum_congr rfl hagree] at hs
      exact add_right_cancel (hs.trans ht.symm)
    · exact hagree ρ (Finset.mem_erase.mpr ⟨hρ, Finset.mem_univ _⟩)

private lemma projective_fan (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : SmoothFan n (n + 1) (n + 1),
      F.ray = projSpaceRay n ∧ F.coneRays = projSpaceConeRays n ∧
      Function.Injective (divMap F) ∧
      (∀ a : Fin (n + 1) → ℤ,
        (∑ ρ : Fin (n + 1), a ρ) = 0 ↔ ∃ m : Fin n → ℤ, divMap F m = a) ∧
      (∀ k : ℤ, ∃ a : Fin (n + 1) → ℤ, (∑ ρ : Fin (n + 1), a ρ) = k) := by
  let F : SmoothFan n (n + 1) (n + 1) :=
    { ray := projSpaceRay n
      coneRays := projSpaceConeRays n
      nonempty_cones := Nat.succ_pos n
      ray_covered := by
        intro ρ
        by_cases hρ : ρ = Fin.last n
        · let i : Fin n := ⟨0, by omega⟩
          refine ⟨Fin.castSucc i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          rw [hρ]
          exact (Fin.castSucc_lt_last i).ne.symm
        · exact ⟨Fin.last n, Finset.mem_erase.mpr ⟨hρ, Finset.mem_univ _⟩⟩
      smooth_basis := proj_smooth_basis n }
  refine ⟨F, rfl, rfl, proj_injective n, proj_image n, ?_⟩
  intro k
  exact ⟨fun ρ => if ρ = 0 then k else 0, by simp⟩

private def hirz_eval (r : ℤ) (m : Fin 2 → ℤ) (ρ : Fin 4) : ℤ :=
  pairing m (hirzebruchRay r ρ)

private lemma hirz_eval_zero (r : ℤ) (m : Fin 2 → ℤ) : hirz_eval r m 0 = m 0 := by
  simp [hirz_eval, pairing, hirzebruchRay]

private lemma hirz_eval_one (r : ℤ) (m : Fin 2 → ℤ) : hirz_eval r m 1 = m 1 := by
  simp [hirz_eval, pairing, hirzebruchRay, Fin.sum_univ_two]

private lemma hirz_eval_two (r : ℤ) (m : Fin 2 → ℤ) :
    hirz_eval r m 2 = -m 0 + r * m 1 := by
  simp [hirz_eval, pairing, hirzebruchRay, Fin.sum_univ_two, mul_comm]

private lemma hirz_eval_three (r : ℤ) (m : Fin 2 → ℤ) : hirz_eval r m 3 = -m 1 := by
  simp [hirz_eval, pairing, hirzebruchRay, Fin.sum_univ_two]

private lemma on_pair {p q : Fin 4} {P : Fin 4 → Prop} :
    (∀ i ∈ ({p, q} : Finset (Fin 4)), P i) ↔ P p ∧ P q := by
  constructor
  · intro h
    exact ⟨h p (by simp), h q (by simp)⟩
  · rintro ⟨hp, hq⟩ i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hp
    · exact hq

private lemma fin_two_ext {m m' : Fin 2 → ℤ} (h₀ : m 0 = m' 0) (h₁ : m 1 = m' 1) :
    m = m' := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private lemma hirz_smooth_basis (r : ℤ) (σ : Fin 4) (a : Fin 4 → ℤ) :
    ∃! m : Fin 2 → ℤ, ∀ ρ ∈ hirzebruchConeRays σ, hirz_eval r m ρ = a ρ := by
  fin_cases σ
  · change ∃! m, ∀ ρ ∈ ({0, 1} : Finset (Fin 4)), hirz_eval r m ρ = a ρ
    simp only [on_pair, hirz_eval_zero, hirz_eval_one]
    refine ⟨![a 0, a 1], ⟨rfl, rfl⟩, ?_⟩
    rintro m ⟨h₀, h₁⟩
    exact fin_two_ext h₀ h₁
  · change ∃! m, ∀ ρ ∈ ({1, 2} : Finset (Fin 4)), hirz_eval r m ρ = a ρ
    simp only [on_pair, hirz_eval_one, hirz_eval_two]
    refine ⟨![r * a 1 - a 2, a 1], ⟨rfl, ?_⟩, ?_⟩
    · change -(r * a 1 - a 2) + r * a 1 = a 2
      ring
    · rintro m ⟨h₁, h₂⟩
      apply fin_two_ext
      · change m 0 = r * a 1 - a 2
        rw [h₁] at h₂
        omega
      · exact h₁
  · change ∃! m, ∀ ρ ∈ ({2, 3} : Finset (Fin 4)), hirz_eval r m ρ = a ρ
    simp only [on_pair, hirz_eval_two, hirz_eval_three]
    refine ⟨![r * (-a 3) - a 2, -a 3], ⟨?_, ?_⟩, ?_⟩
    · change -(r * (-a 3) - a 2) + r * (-a 3) = a 2
      ring
    · change -(-a 3) = a 3
      exact neg_neg _
    · rintro m ⟨h₂, h₃⟩
      have h₁ : m 1 = -a 3 := by omega
      apply fin_two_ext
      · change m 0 = r * (-a 3) - a 2
        rw [h₁] at h₂
        omega
      · exact h₁
  · change ∃! m, ∀ ρ ∈ ({3, 0} : Finset (Fin 4)), hirz_eval r m ρ = a ρ
    simp only [on_pair, hirz_eval_three, hirz_eval_zero]
    refine ⟨![a 0, -a 3], ⟨neg_neg _, rfl⟩, ?_⟩
    rintro m ⟨h₃, h₀⟩
    apply fin_two_ext h₀
    change m 1 = -a 3
    omega

private lemma hirzebruch_fan (r : ℤ) :
    ∃ F : SmoothFan 2 4 4,
      F.ray = hirzebruchRay r ∧ F.coneRays = hirzebruchConeRays ∧
      Function.Injective (divMap F) ∧
      (∀ a : Fin 4 → ℤ,
        (a 0 + a 2 - r * a 1 = 0 ∧ a 1 + a 3 = 0) ↔ ∃ m : Fin 2 → ℤ, divMap F m = a) ∧
      (∀ x y : ℤ, ∃ a : Fin 4 → ℤ, a 0 + a 2 - r * a 1 = x ∧ a 1 + a 3 = y) := by
  let F : SmoothFan 2 4 4 :=
    { ray := hirzebruchRay r
      coneRays := hirzebruchConeRays
      nonempty_cones := by decide
      ray_covered := by
        intro ρ
        fin_cases ρ
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
      smooth_basis := hirz_smooth_basis r }
  refine ⟨F, rfl, rfl, ?_, ?_, ?_⟩
  · change Function.Injective (hirz_eval r)
    intro m m' h
    apply fin_two_ext
    · simpa only [hirz_eval_zero] using congrFun h 0
    · simpa only [hirz_eval_one] using congrFun h 1
  · intro a
    change (a 0 + a 2 - r * a 1 = 0 ∧ a 1 + a 3 = 0) ↔ ∃ m, hirz_eval r m = a
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨![a 0, a 1], ?_⟩
      funext ρ
      fin_cases ρ
      · exact hirz_eval_zero r _
      · exact hirz_eval_one r _
      · change hirz_eval r _ 2 = a 2
        rw [hirz_eval_two]
        change -a 0 + r * a 1 = a 2
        omega
      · change hirz_eval r _ 3 = a 3
        rw [hirz_eval_three]
        change -a 1 = a 3
        omega
    · rintro ⟨m, rfl⟩
      simp only [hirz_eval_zero, hirz_eval_one, hirz_eval_two, hirz_eval_three]
      constructor <;> ring
  · intro x y
    refine ⟨![x, 0, 0, y], ?_⟩
    change x + 0 - r * 0 = x ∧ 0 + y = y
    simp

end OMA.S_mo_337450_proof

open OMA.S_mo_337450_proof in
theorem OMA.solution : type_of% @OMA.S_mo_337450.main := by
  refine ⟨⟨?_, ?_⟩, ?_, projective_fan, hirzebruch_fan⟩
  · intro d k
    exact cocharacter_sum
  · intro d k₁ k₂
    exact face_localization
  · intro d r c F
    refine ⟨?_, ?_, associated_unique F, associated_add F, associated_surjective F,
      associated_zero_iff F⟩
    · intro K inst
      exact cohomologous_iff F
    · intro K inst
      exact lift_monomial F
