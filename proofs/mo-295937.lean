import OMAStatements.S_mo_295937
import Mathlib

namespace OMA.P_mo_295937

theorem powz {K W : Type} [Field K] [AddCommGroup W] [Module K W] (T : W →ₗ[K] W) (w : W) (s : ℕ)
    (h2 : (T ^ (s + 1)) w = 0) (m : ℕ) (hm : s + 1 ≤ m) : (T ^ m) w = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, Module.End.mul_apply, h2, map_zero]

theorem chain_li {K W : Type} [Field K] [AddCommGroup W] [Module K W] (T : W →ₗ[K] W) (w : W)
    (s : ℕ) (h1 : (T ^ s) w ≠ 0) (h2 : (T ^ (s + 1)) w = 0) :
    LinearIndependent K (fun j : Fin (s + 1) => (T ^ j.val) w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices H : ∀ n, ∀ j : Fin (s + 1), j.val < n → g j = 0 from fun j => H _ j j.isLt
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    by_cases hjn : j.val < n
    · exact ih j hjn
    have hjn' : j.val = n := by omega
    have h3 := congrArg (T ^ (s - j.val)) hg
    rw [map_sum, map_zero] at h3
    have e1 : ∀ k : Fin (s + 1), (T ^ (s - j.val)) (g k • (T ^ k.val) w) =
        g k • (T ^ (s - j.val + k.val)) w := by
      intro k; rw [map_smul, pow_add, Module.End.mul_apply]
    simp only [e1] at h3
    rw [Finset.sum_eq_single j] at h3
    · have hs : s - j.val + j.val = s := by have := j.isLt; omega
      rw [hs] at h3
      exact (smul_eq_zero.mp h3).resolve_right h1
    · intro k _ hkj
      by_cases hk : k.val < j.val
      · rw [ih k (by omega), zero_smul]
      · have hk' : j.val < k.val := by
          have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          omega
        rw [powz T w s h2 _ (by have := j.isLt; omega), smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

end OMA.P_mo_295937

open OMA.P_mo_295937 in
theorem OMA.solution : type_of% @OMA.S_mo_295937.main := by
  intro K _ s t μ hμ N hN ⟨e, he1⟩
  let T : Fin t → (Fin (s+1) → K) →ₗ[K] (Fin (s+1) → K) := fun i =>
    (LinearMap.proj i).comp (N.comp (LinearMap.single K (fun _ => Fin (s+1) → K) i))
  have hT : ∀ i x, T i x = N (Pi.single i x) i := fun i x => rfl
  have hblock : ∀ i x, N (Pi.single i x) = Pi.single i (T i x) := by
    intro i x
    funext k
    by_cases hki : k = i
    · subst hki; simp [hT]
    · rw [Pi.single_eq_of_ne hki]
      have h := hN (Pi.single i x)
      have e0 : (fun j => μ j • (Pi.single i x : Fin t → Fin (s+1) → K) j) =
          μ i • (Pi.single i x : Fin t → Fin (s+1) → K) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rw [e0, map_smul] at h
      have h' := congrFun h k
      simp only [Pi.smul_apply] at h'
      have h'' : (μ i - μ k) • (N (Pi.single i x) k) = 0 := by rw [sub_smul, h', sub_self]
      exact (smul_eq_zero.mp h'').resolve_left (sub_ne_zero.mpr (fun h => hki (hμ h).symm))
  have hpow : ∀ i k x, (N ^ k) (Pi.single i x) = Pi.single i ((T i ^ k) x) := by
    intro i k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, hblock, pow_succ', Module.End.mul_apply]
  have hcomp : ∀ i k v, (N ^ k) v i = (T i ^ k) (v i) := by
    intro i k v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, Finset.sum_apply]
    simp only [hpow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Pi.single_eq_of_ne' hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have he : ∀ k v (j : Fin (s+1)), e ((N ^ k) v) j =
      if h : j.val + k < s + 1 then e v ⟨j.val + k, h⟩ else 0 := by
    intro k
    induction k with
    | zero =>
      intro v j
      have := j.isLt
      simp only [pow_zero, Module.End.one_apply, add_zero]
      rw [dif_pos this]
    | succ k ih =>
      intro v j
      rw [pow_succ, Module.End.mul_apply, ih]
      by_cases h1 : j.val + k < s + 1
      · rw [dif_pos h1, he1]
        by_cases h2 : j.val + k + 1 < s + 1
        · rw [dif_pos h2, dif_pos (by omega)]
          congr 1
        · rw [dif_neg h2, dif_neg (by omega)]
      · rw [dif_neg h1, dif_neg (by omega)]
  have hnil : ∀ v, (N ^ (s + 1)) v = 0 := by
    intro v
    apply e.injective
    funext j
    rw [he, dif_neg (by omega), map_zero]; rfl
  have hTnil : ∀ i x, (T i ^ (s + 1)) x = 0 := by
    intro i x
    have := hcomp i (s + 1) (Pi.single i x)
    rw [hnil, Pi.single_eq_same] at this
    exact this.symm
  have hker : ∀ i, ∃ x, x ≠ 0 ∧ T i x = 0 := by
    intro i
    by_contra hc
    push Not at hc
    have hinj : Function.Injective (T i) := by
      rw [injective_iff_map_eq_zero]
      intro x hx; by_contra h; exact hc x h hx
    have hinj' : Function.Injective (T i ^ (s + 1)) := by
      rw [Module.End.coe_pow]; exact hinj.iterate _
    have := hinj' (a₁ := Pi.single 0 1) (a₂ := 0) (by rw [hTnil, map_zero])
    have h0 := congrFun this 0
    simp at h0
  have hw : ∀ i, ∃ w, (T i ^ s) w ≠ 0 := by
    intro i
    obtain ⟨x, hx0, hx⟩ := hker i
    set u : Fin t → Fin (s+1) → K := Pi.single i x
    have hu : N u = 0 := by rw [hblock, hx]; simp
    let v := e.symm (fun j => if j.val = s then e u 0 else 0)
    have hv : (N ^ s) v = u := by
      apply e.injective
      funext j
      rw [he]
      by_cases hj : j.val = 0
      · rw [dif_pos (by omega)]
        simp only [v, LinearEquiv.apply_symm_apply]
        rw [if_pos (by simp [hj])]
        exact congrArg (e u) (Fin.ext (by rw [hj, Fin.val_zero]))
      · rw [dif_neg (by omega)]
        have h1 := he1 u ⟨j.val - 1, by omega⟩
        rw [hu, map_zero, dif_pos (by simp; omega)] at h1
        simp only [Pi.zero_apply] at h1
        rw [h1]
        exact congrArg (e u) (Fin.ext (by first | omega | (simp only [Fin.val_mk]; omega)))
    refine ⟨v i, ?_⟩
    rw [← hcomp, hv]
    simp [u, hx0]
  choose w hw using hw
  have hli : ∀ i, LinearIndependent K (fun j : Fin (s + 1) => (T i ^ j.val) (w i)) :=
    fun i => chain_li (T i) (w i) s (hw i) (hTnil i _)
  refine ⟨fun i => basisOfLinearIndependentOfCardEqFinrank (hli i) (by simp), fun i => ⟨?_, ?_⟩⟩
  · intro j
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hblock, Fin.val_succ, pow_succ', Module.End.mul_apply]
    rfl
  · simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hblock, Fin.val_last, ← Module.End.mul_apply, ← pow_succ', hTnil]
    simp
