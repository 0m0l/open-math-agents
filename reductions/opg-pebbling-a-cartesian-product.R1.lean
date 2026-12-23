import OMAStatements.S_opg_pebbling_a_cartesian_product

/-!
# Graham's pebbling conjecture: singleton factors, isomorphism invariance, and complete-factor split

Proves:
1. `pebblingNumber_eq_of_iso`: graph isomorphism invariance of `pebblingNumber`,
2. `pebblingNumber_eq_one_of_card_one`: `pebblingNumber G = 1` whenever `Fintype.card V = 1`,
3. Unconditional resolution of `Fintype.card V = 1` and `Fintype.card W = 1` via
   `G₁ ≃g (G₁ □ G₂)` and `G₂ ≃g (G₁ □ G₂)`,

and splits the remaining `2 ≤ Fintype.card V ∧ 2 ≤ Fintype.card W` case into `H1`
(`G₁ = ⊤ ∨ G₂ = ⊤`, complete-factor case) and `H2` (`G₁ ≠ ⊤ ∧ G₂ ≠ ⊤`).
-/

namespace OMA.R_opg_pebbling_a_cartesian_product_R1

open OMA.S_opg_pebbling_a_cartesian_product

private lemma pebbleStep_map {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {D D' : V₁ → ℕ} (h : PebbleStep G₁ D D') :
    PebbleStep G₂ (D ∘ e.symm) (D' ∘ e.symm) := by
  rcases h with ⟨u, v, huv, hdu, rfl⟩
  refine ⟨e u, e v, (e.map_adj_iff).mpr huv, by simpa using hdu, ?_⟩
  ext x
  by_cases hxv : x = e v
  · subst hxv
    simp [Function.update]
  · by_cases hxu : x = e u
    · subst hxu
      simp [Function.update, huv.ne]
    · have h1 : e.symm x ≠ v := fun h => hxv (by simp [← h])
      have h2 : e.symm x ≠ u := fun h => hxu (by simp [← h])
      simp [Function.update, hxv, hxu, h1, h2]

private lemma solvable_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {k : ℕ} (h : Solvable G₁ k) : Solvable G₂ k := by
  intro D hD r
  have hD' : ∑ v : V₁, (D ∘ e) v = k := by
    rw [← hD]
    exact Fintype.sum_equiv e.toEquiv _ D (fun _ => rfl)
  obtain ⟨D', hsteps, hr⟩ := h (D ∘ e) hD' (e.symm r)
  have hsteps' : Relation.ReflTransGen (PebbleStep G₂) ((D ∘ e) ∘ e.symm) (D' ∘ e.symm) := by
    clear hr
    induction hsteps with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (pebbleStep_map e hstep)
  have hcomp : (D ∘ e) ∘ e.symm = D := by
    ext x
    simp
  rw [hcomp] at hsteps'
  exact ⟨D' ∘ e.symm, hsteps', by simpa using hr⟩

private lemma pebblingNumber_eq_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : pebblingNumber G₁ = pebblingNumber G₂ := by
  have hset : {k : ℕ | Solvable G₁ k} = {k : ℕ | Solvable G₂ k} := by
    ext k
    exact ⟨solvable_of_iso e, solvable_of_iso e.symm⟩
  simp only [pebblingNumber, hset]

private lemma pebblingNumber_eq_one_of_card_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 1) : pebblingNumber G = 1 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 : Solvable G 1 := by
    intro D hD r
    refine ⟨D, Relation.ReflTransGen.refl, ?_⟩
    have huniv : (Finset.univ : Finset V) = {r} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ r, fun x _ => Subsingleton.elim x r⟩
    rw [huniv, Finset.sum_singleton] at hD
    omega
  have h0 : ¬ Solvable G 0 := by
    intro hs
    obtain ⟨D', hsteps, hr⟩ := hs (fun _ => 0) (by simp) (Classical.arbitrary V)
    have hD' : ∀ D'', Relation.ReflTransGen (PebbleStep G) (fun _ => 0) D'' → D'' = fun _ => 0 := by
      intro D'' hs''
      induction hs'' with
      | refl => rfl
      | tail _ hstep ih =>
        rcases hstep with ⟨u, _, _, hdu, _⟩
        rw [ih] at hdu
        dsimp only at hdu
        omega
    have hD'_eq := hD' D' hsteps
    rw [hD'_eq] at hr
    dsimp only at hr
    omega
  apply le_antisymm
  · exact Nat.sInf_le h1
  · by_contra! hlt
    have hle : pebblingNumber G = 0 := by omega
    have hmem : 0 ∈ {k : ℕ | Solvable G k} := by
      rw [← hle]
      exact Nat.sInf_mem ⟨1, h1⟩
    exact h0 hmem

def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
    G₁.Connected → G₂.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W →
    (G₁ = ⊤ ∨ G₂ = ⊤) →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
    G₁.Connected → G₂.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W →
    G₁ ≠ ⊤ → G₂ ≠ ⊤ →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

theorem main : H1 → H2 → type_of% @OMA.S_opg_pebbling_a_cartesian_product.main := by
  intro h1 h2 V W _ _ _ _ G₁ G₂ hc₁ hc₂
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hc₁.nonempty
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hc₂.nonempty
  rcases eq_or_lt_of_le hV_pos with hV1 | hV2
  · have hV1' : Fintype.card V = 1 := hV1.symm
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Nonempty V := hc₁.nonempty
    let v₀ : V := Classical.arbitrary V
    let e : G₂ ≃g (G₁ □ G₂) :=
      { toFun := fun w => (v₀, w)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, w⟩ => by simp [Subsingleton.elim v v₀]
        map_rel_iff' := fun {w₁ w₂} => by
          simp }
    rw [← pebblingNumber_eq_of_iso e, pebblingNumber_eq_one_of_card_one G₁ hV1', one_mul]
  · rcases eq_or_lt_of_le hW_pos with hW1 | hW2
    · have hW1' : Fintype.card W = 1 := hW1.symm
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : Nonempty W := hc₂.nonempty
      let w₀ : W := Classical.arbitrary W
      let e : G₁ ≃g (G₁ □ G₂) :=
        { toFun := fun v => (v, w₀)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨v, w⟩ => by simp [Subsingleton.elim w w₀]
          map_rel_iff' := fun {v₁ v₂} => by
            simp }
      rw [← pebblingNumber_eq_of_iso e, pebblingNumber_eq_one_of_card_one G₂ hW1', mul_one]
    · by_cases htop : G₁ = ⊤ ∨ G₂ = ⊤
      · exact h1 V W G₁ G₂ hc₁ hc₂ hV2 hW2 htop
      · push Not at htop
        exact h2 V W G₁ G₂ hc₁ hc₂ hV2 hW2 htop.1 htop.2

end OMA.R_opg_pebbling_a_cartesian_product_R1
