import OMAReductions.R_mo_264127_R2

/-!
Extend the action on crossing edges to a permutation of all ordered
pairs. The permutation sends each successful word to a successful word
for the contracted relation, since a collapsed step can be skipped.
-/
-- Credit: @DTitovAI
-- The comparison of the probability series uses the coefficient bound from @Rexarrior's reduction.

open OMA.S_mo_264127

private theorem permutation_of_crossing {V : Type} [Fintype V]
    (R : V → V → Prop) (q : V → V)
    (hinj : ∀ a b a' b', R a b → R a' b' → q a ≠ q b →
      q a = q a' → q b = q b' → a = a' ∧ b = b') :
    ∃ σ : Equiv.Perm (V × V), ∀ a b, R a b → q a ≠ q b → σ (a, b) = (q a, q b) := by
  let E := {v : V × V // R v.1 v.2 ∧ q v.1 ≠ q v.2}
  let g (v : E) : V × V := (q v.val.1, q v.val.2)
  have hg : Function.Injective g := by
    intro u v h
    obtain ⟨h1, h2⟩ := hinj u.val.1 u.val.2 v.val.1 v.val.2
      u.property.1 v.property.1 u.property.2 (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact Subtype.ext (Prod.ext h1 h2)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun v : E => v.val) g Subtype.val_injective hg
  exact ⟨σ, fun a b hab hne => hσ ⟨(a, b), hab, hne⟩⟩

private theorem contracted_hit {V : Type} (R T : V → V → Prop) (q : V → V)
    (σ : Equiv.Perm (V × V))
    (hσ : ∀ a b, R a b → q a ≠ q b → σ (a, b) = (q a, q b))
    (hT : ∀ a b, R a b → q a ≠ q b → T (q a) (q b))
    (x y : V) (k : ℕ) (w : Fin k → V × V) (h : hit R x y k w) :
    hit T (q x) (q y) k (fun i => σ (w i)) := by
  induction k generalizing x with
  | zero => exact congrArg q h
  | succ k ih =>
      rcases h with hs | ⟨hx, hr, hnext⟩
      · exact Or.inl (ih x (Fin.tail w) hs)
      · by_cases hc : q (w 0).1 = q (w 0).2
        · apply Or.inl
          rw [hx, hc]
          exact ih _ (Fin.tail w) hnext
        · have he : σ (w 0) = (q (w 0).1, q (w 0).2) := hσ _ _ hr hc
          refine Or.inr ⟨?_, ?_, ?_⟩
          · change q x = (σ (w 0)).1
            rw [he, hx]
          · change T (σ (w 0)).1 (σ (w 0)).2
            rw [he]
            exact hT _ _ hr hc
          · change hit T (σ (w 0)).2 (q y) k (fun i => σ ((Fin.tail w) i))
            rw [he]
            exact ih _ (Fin.tail w) hnext

private theorem success_count_le {V : Type} [Fintype V] (R T : V → V → Prop) (q : V → V)
    (σ : Equiv.Perm (V × V))
    (hσ : ∀ a b, R a b → q a ≠ q b → σ (a, b) = (q a, q b))
    (hT : ∀ a b, R a b → q a ≠ q b → T (q a) (q b))
    (x y : V) (k : ℕ) : successes R x y k ≤ successes T (q x) (q y) k := by
  classical
  let e : (Fin k → V × V) ↪ (Fin k → V × V) :=
    ⟨fun w i => σ (w i), fun a b h => funext fun i => σ.injective (congrFun h i)⟩
  let A := Finset.univ.filter fun w => hit R x y k w
  let B := Finset.univ.filter fun w => hit T (q x) (q y) k w
  have hsub : A.map e ⊆ B := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact contracted_hit R T q σ hσ hT x y k w (Finset.mem_filter.mp hw).2
  change A.card ≤ B.card
  rw [← Finset.card_map e]
  exact Finset.card_mono hsub

private theorem summable_successes {V : Type} [Fintype V]
    (R : V → V → Prop) (x y : V) (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun k : ℕ => (successes R x y k : ℝ) * t ^ k / k.factorial) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _
    (Real.summable_pow_div_factorial ((Fintype.card V : ℝ) ^ 2 * t))
  intro k
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hbound : successes R x y k ≤ ((Fintype.card V) ^ 2) ^ k := by
    classical
    unfold successes
    simpa [Fintype.card_fun, Fintype.card_prod, pow_two] using
      (Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R x y k w))
  exact_mod_cast hbound

theorem OMA.solution : OMA.R_mo_264127_R2.H1 := by
  intro V _ R T q hT hinj x y t ht
  obtain ⟨σ, hσ⟩ := permutation_of_crossing R q hinj
  unfold prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (summable_successes R x y t ht).tsum_le_tsum _
    (summable_successes T (q x) (q y) t ht)
  intro k
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast success_count_le R T q σ hσ hT x y k
