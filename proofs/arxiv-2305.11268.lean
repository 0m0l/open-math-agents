import OMAStatements.S_arxiv_2305_11268
import Mathlib

open OMA.S_arxiv_2305_11268

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_11268.main := by
  show MainClaim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    have hn : ∀ n : ℕ, (derived (G := G) n).Normal := by
      intro n
      induction n with
      | zero => rw [derived]; infer_instance
      | succ n ih => rw [derived]; infer_instance
    have hle : ∀ n : ℕ, derived (G := G) (n + 1) ≤ derived (G := G) n := by
      intro n
      have := hn n
      rw [derived]
      exact Subgroup.commutator_le_self _
    have hmap : ∀ (H : Type) [Group H] (f : G →* H) (n : ℕ),
        (derived (G := G) n).map f ≤ derived (G := H) n := by
      intro H _ f n
      induction n with
      | zero => exact le_top
      | succ n ih =>
        rw [derived, derived, Subgroup.map_commutator]
        exact Subgroup.commutator_mono ih ih
    refine ⟨hn, hle, ?_, ?_, hmap⟩
    · intro m n h
      exact antitone_nat_of_succ_le (f := derived (G := G)) hle h
    · intro e n
      refine le_antisymm (hmap G e.toMonoidHom n) ?_
      intro x hx
      exact ⟨e.symm x, hmap G e.symm.toMonoidHom n ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  · intro G _
    rw [derived, derived, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact mul_comm y x
  · intro K _ V _ _ _ g B L hV hs hnd hL hLg
    constructor
    · have hinj : Function.Injective B := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro x hx
        exact hnd x (fun y => by rw [hx]; rfl)
      have hB : Function.Surjective B :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hinj
      let Φ : V →ₗ[K] Module.Dual K L := L.subtype.dualMap.comp B
      have hΦ : Function.Surjective Φ :=
        (LinearMap.dualMap_surjective_of_injective L.injective_subtype).comp hB
      have hr := Φ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hΦ, finrank_top, Subspace.dual_finrank_eq, hLg, hV] at hr
      have hle : L ≤ LinearMap.ker Φ := by
        intro x hx
        rw [LinearMap.mem_ker]
        apply LinearMap.ext
        intro w
        exact hL x hx w.1 w.2
      have heq : L = LinearMap.ker Φ := Submodule.eq_of_le_of_finrank_le hle (by omega)
      intro v
      constructor
      · intro h
        rw [heq, LinearMap.mem_ker]
        apply LinearMap.ext
        intro w
        exact h w.1 w.2
      · intro h w hw
        exact hL v h w hw
    · intro P hP
      have hd : P ⊓ L = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        by_contra h
        exact hP x hx.1 (by simpa using h) (hL x hx.2 x hx.2)
      have := Submodule.finrank_sup_add_finrank_inf_eq P L
      rw [hd, finrank_bot] at this
      have := Submodule.finrank_le (P ⊔ L)
      omega
  · intro g
    have ap : ∀ x y : Fin (2 * g) → ℝ, hypForm g x y = ∑ i : Fin g,
          (x ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ +
           x ⟨2 * i.val + 1, by omega⟩ * y ⟨2 * i.val, by omega⟩) := fun _ _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [ap, ap]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro x hx
      funext j
      obtain ⟨j, hj⟩ := j
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
      · have h := hx (Pi.single ⟨2*k+1, by omega⟩ 1)
        rw [ap, Finset.sum_eq_single (⟨k, by omega⟩ : Fin g)] at h
        · have n1 : 2 * k ≠ 2 * k + 1 := by omega
          simpa [Pi.single_apply, Fin.ext_iff, n1] using h
        · intro i _ hi
          have : i.val ≠ k := fun e => hi (Fin.ext e)
          have n1 : 2 * i.val + 1 ≠ 2 * k + 1 := by omega
          have n2 : 2 * i.val ≠ 2 * k + 1 := by omega
          simp [Pi.single_apply, Fin.ext_iff, n2, this]
        · simp
      · have h := hx (Pi.single ⟨2*k, by omega⟩ 1)
        rw [ap, Finset.sum_eq_single (⟨k, by omega⟩ : Fin g)] at h
        · have n1 : 2 * k + 1 ≠ 2 * k := by omega
          simpa [Pi.single_apply, Fin.ext_iff, n1] using h
        · intro i _ hi
          have : i.val ≠ k := fun e => hi (Fin.ext e)
          have n1 : 2 * i.val + 1 ≠ 2 * k := by omega
          have n2 : 2 * i.val ≠ 2 * k := by omega
          simp [Pi.single_apply, Fin.ext_iff, n1, this]
        · simp
    · let f : (Fin g → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) :=
        { toFun := fun c j => if j.val % 2 = 0 then c ⟨j.val / 2, by omega⟩ else 0
          map_add' := fun a b => by
            funext j
            simp only [Pi.add_apply]
            split <;> simp
          map_smul' := fun r a => by
            funext j
            simp only [Pi.smul_apply, RingHom.id_apply]
            split <;> simp }
      have hf : Function.Injective f := by
        intro a b h
        funext i
        have := congrFun h ⟨2 * i.val, by omega⟩
        simpa [f] using this
      refine ⟨LinearMap.range f, ?_, ?_⟩
      · rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        rw [ap]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have o : (2 * i.val + 1) % 2 = 1 := by omega
        simp [f, o]
      · rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]
