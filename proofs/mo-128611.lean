import OMAStatements.S_mo_128611

/- Decompositions of representations of pro-p groups (MathOverflow 128611, Int).
   Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
   Based on the sign counterexample by @AndrewG179, PR #170805.
   Modified by @science-prince to give a separating chain (see issue #186029).
   Its positive levels are not closed. No claim is made for a closed separating chain. -/

open Filter
namespace Signs

abbrev G := ℕ → ℤˣ

-- All coordinates through n agree. At positive levels the tail is eventually one.
def H (n : ℕ) : Subgroup G where
  carrier := {x | ∀ j < n, x (j+1) = x 0 ∧ x =ᶠ[atTop] 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y a b j h
    exact ⟨congrArg₂ (· * ·) (a j h).1 (b j h).1, by simpa using (a j h).2.mul (b j h).2⟩
  inv_mem' := by
    intro x a j h
    exact ⟨congrArg Inv.inv (a j h).1, by simpa using (a j h).2.inv⟩

theorem separating : ⨅ n, H n = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [Subgroup.mem_iInf] at hx
  have c (j : ℕ) : x j = x 0 := by
    cases j with
    | zero => rfl
    | succ k => exact (hx (k+1) k (by omega)).1
  obtain ⟨k, hk⟩ := Eventually.exists (hx 1 0 (by decide)).2
  exact funext fun j => (c j).trans ((c k).symm.trans hk)

-- The sign witness moves with the level, and also witnesses strict descent.
def g (n : ℕ) : G := fun j => if j ≤ n then -1 else 1

lemma mem (n : ℕ) : g n ∈ H n := by
  intro j h
  exact ⟨by simp [g, show j+1 ≤ n from h],
    (eventually_gt_atTop n).mono fun k hk => if_neg hk.not_ge⟩

noncomputable def ρ : Representation ℚ_[3] G ℚ_[3] where
  toFun x := ((x 0 : ℤ) : ℚ_[3]) • LinearMap.id
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Pi.mul_apply, mul_comm]

end Signs
open Signs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128611.main) := by
  intro h
  have hp : IsPGroup 2 G := fun x => ⟨1, by funext j; exact Int.units_sq _⟩
  have hd (i : ℕ) : H (i+1) < H i := by
    refine ⟨fun _ a j hj => a j (by omega), fun e => ?_⟩
    have := (e (mem i) i (by omega)).1
    norm_num [g, Units.ext_iff] at this
  have hc : Continuous (fun x : G × ℚ_[3] => ρ x.1 x.2) := by
    change Continuous (fun x : G × ℚ_[3] => ((x.1 0 : ℤ) : ℚ_[3]) * x.2)
    exact ((continuous_of_discreteTopology : Continuous (fun a : ℤˣ => ((a : ℤ) : ℚ_[3]))).comp
      ((continuous_apply 0).comp continuous_fst)).mul continuous_snd
  obtain ⟨W, _, ht, _, hw⟩ := h 2 3 (by decide) G
    (by intros Q _ _ _ _ f _ hf; exact hp.of_surjective f hf) H (by ext; simp [H])
    (fun _ => inferInstance) hd ℚ_[3] ρ hc
  refine top_ne_bot (ht.symm.trans (iSup_eq_bot.mpr ?_))
  intro i
  apply eq_bot_iff.mpr
  intro v hv
  have a := (hw i v).2 (le_iSup (fun j : {j : ℕ // j ≤ i} => W j.val) ⟨i, le_rfl⟩ hv) (g i) (mem i)
  simpa [ρ, g, CharZero.neg_eq_self_iff] using a
