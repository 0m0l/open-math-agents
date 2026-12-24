import OMAStatements.S_mo_285042
import Mathlib

namespace OMA.MO285042

open OMA.S_mo_285042

open OMA.S_mo_285042

theorem main' : 
    ∀ {K : Type} [Field K] (i : ℕ)
    (A H B V F : Type) (L D : ℕ → Type)
    [AddCommGroup A] [AddCommGroup H] [AddCommGroup B] [AddCommGroup V] [AddCommGroup F]
    [∀ n, AddCommGroup (L n)] [∀ n, AddCommGroup (D n)]
    [Module (Polynomial K) A] [Module (Polynomial K) H] [Module (Polynomial K) B]
    [Module (Polynomial K) V] [Module (Polynomial K) F]
    [∀ n, Module (Polynomial K) (L n)] [∀ n, Module (Polynomial K) (D n)]
    (j : A →ₗ[Polynomial K] H) (δ : H →ₗ[Polynomial K] B)
    (edge : H →ₗ[Polynomial K] V) (ev : V →ₗ[Polynomial K] F)
    (E : ℕ → Submodule (Polynomial K) V) (W : ∀ n, Submodule (Polynomial K) (L n))
    (d : ∀ n, E n →ₗ[Polynomial K] D n) (q : ∀ n, W n →ₗ[Polynomial K] D n)
    (P Q : Polynomial K),
    Function.Injective ev → IsCoprime P Q →
    (∀ x : F, P • x = 0) → (∀ x : B, Q • x = 0) →
    (∀ n < i, ∀ x : L n, Q • x = 0) →
    (∀ n < i, Function.Surjective (q n)) →
    E 0 = ⊤ →
    (∀ n < i, ∀ v, v ∈ E (n + 1) ↔ ∃ h : v ∈ E n, d n ⟨v,h⟩ = 0) →
    (∀ v, v ∈ E i ↔ ∃ y, edge y = v) →
    (∀ y, δ y = 0 ↔ ∃ a, j a = y) →
    (∀ n < i, d n = 0) ∧ Function.Surjective edge ∧
      Function.Surjective (edge.comp j)
    := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _ j δ edge ev E W d q P Q hev hPQ hF hB hL hq hE0 hE hEi hδ
  obtain ⟨a, b, hab⟩ := hPQ
  have hV : ∀ v : V, P • v = 0 := by
    intro v
    apply hev
    rw [map_smul, hF, map_zero]
  have hd : ∀ n, n < i → d n = 0 := by
    intro n hn
    apply LinearMap.ext
    intro v
    have h1 : P • d n v = 0 := by
      have e : P • v = 0 := Subtype.ext (hV v.1)
      rw [← map_smul, e, map_zero]
    have h2 : Q • d n v = 0 := by
      obtain ⟨w, hw⟩ := hq n hn (d n v)
      have e : Q • w = 0 := Subtype.ext (hL n hn w.1)
      rw [← hw, ← map_smul, e, map_zero]
    show d n v = 0
    calc d n v = (a * P + b * Q) • d n v := by rw [hab, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, h1, h2, smul_zero, smul_zero, add_zero]
  have hEn : ∀ n, n ≤ i → E n = ⊤ := by
    intro n
    induction n with
    | zero => exact fun _ => hE0
    | succ m ih =>
      intro hm
      have hm1 : m < i := Nat.lt_of_succ_le hm
      have hm2 := ih (le_of_lt hm1)
      apply Submodule.eq_top_iff'.mpr
      intro v
      have hv : v ∈ E m := by
        rw [hm2]
        exact Submodule.mem_top
      exact (hE m hm1 v).mpr ⟨hv, LinearMap.congr_fun (hd m hm1) _⟩
  have hedge : Function.Surjective edge := by
    intro v
    have hv : v ∈ E i := by
      rw [hEn i le_rfl]
      exact Submodule.mem_top
    exact (hEi v).mp hv
  refine ⟨hd, hedge, ?_⟩
  intro v
  obtain ⟨y, hy⟩ := hedge v
  have h1 : δ ((b * Q) • y) = 0 := by rw [map_smul, mul_smul, hB, smul_zero]
  obtain ⟨x, hx⟩ := (hδ _).mp h1
  refine ⟨x, ?_⟩
  show edge (j x) = v
  rw [hx, map_smul, hy]
  calc (b * Q) • v = (a * P + b * Q) • v := by rw [add_smul, mul_smul a P v, hV, smul_zero, zero_add]
    _ = v := by rw [hab, one_smul]

end OMA.MO285042

theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  exact OMA.MO285042.main'
