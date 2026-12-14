import OMAStatements.S_mo_266040
import Mathlib

theorem OMA.S_mo_266040.up_aux (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    OMA.S_mo_266040.admitsEmbedding G A n (Fintype.card A ^ n) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let : TopologicalSpace (Fin (Fintype.card A ^ n)) := ⊥
  have : DiscreteTopology (Fin (Fintype.card A ^ n)) := ⟨rfl⟩
  have hc : Fintype.card (Fin n → A) = Fintype.card A ^ n := by simp
  let e : (Fin n → A) ≃ Fin (Fintype.card A ^ n) := Fintype.equivFinOfCardEq hc
  refine ⟨fun x h => e (fun i => x i h), ?_, ?_, ?_⟩
  · refine continuous_pi fun h => ?_
    have h1 : Continuous (fun x : Fin n → G → A => fun i => x i h) :=
      continuous_pi fun i => (continuous_apply h).comp (continuous_apply i)
    exact (continuous_of_discreteTopology (f := e)).comp h1
  · intro x y hxy
    funext i h
    have := congrFun hxy h
    simp only at this
    exact congrFun (e.injective this) i
  · intro g x h
    rfl

theorem OMA.S_mo_266040.low_aux (G A : Type*) [Group G] [Fintype A] (n k : ℕ)
    (hk : OMA.S_mo_266040.admitsEmbedding G A n k) : Fintype.card A ^ n ≤ k := by
  obtain ⟨f, -, hinj, heq⟩ := hk
  let c : (Fin n → A) → (Fin n → G → A) := fun a i _ => a i
  have hconst : ∀ a h, f (c a) h = f (c a) 1 := by
    intro a h
    have := heq h (c a) h
    simpa [c] using this
  have hi : Function.Injective (fun a => f (c a) 1) := by
    intro a b hab
    have hf : f (c a) = f (c b) := by
      funext h
      rw [hconst a h, hconst b h]
      exact hab
    have := hinj hf
    funext i
    have := congrFun (congrFun this i) 1
    simpa [c] using this
  have := Fintype.card_le_of_injective _ hi
  simpa using this

theorem OMA.S_mo_266040.size_aux (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    OMA.S_mo_266040.alphabetSize G A n = Fintype.card A ^ n := by
  unfold OMA.S_mo_266040.alphabetSize
  apply le_antisymm (Nat.sInf_le (OMA.S_mo_266040.up_aux G A n))
  exact le_csInf ⟨_, OMA.S_mo_266040.up_aux G A n⟩
    (fun k hk => OMA.S_mo_266040.low_aux G A n k hk)

theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by
  intro G A _ _ _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [OMA.S_mo_266040.size_aux]
  push_cast
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)]
