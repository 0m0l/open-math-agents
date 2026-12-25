import OMAReductions.R_mo_279507_R1

-- Credit: @bigdegenenergy

open Set BigOperators
open OMA.S_mo_279507 (IsFace)

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def cube (d : ℕ) : Set (E d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

private def fixed : Option Bool → ℝ → Prop
  | none, _ => True
  | some false, t => t = 0
  | some true, t => t = 1

private noncomputable def middle : Option Bool → ℝ
  | none => 1 / 2
  | some false => 0
  | some true => 1

private def cell {d : ℕ} (p : Fin d → Option Bool) : Set (E d) :=
  {x ∈ cube d | ∀ i, fixed (p i) (x i)}

private noncomputable def sample {d : ℕ} (p : Fin d → Option Bool) : E d :=
  WithLp.toLp 2 (fun i => middle (p i))

private lemma sample_mem {d : ℕ} (p : Fin d → Option Bool) : sample p ∈ cell p := by
  constructor
  · intro i
    change middle (p i) ∈ Icc (0 : ℝ) 1
    rcases p i with _ | (_ | _) <;> norm_num [middle, Set.mem_Icc]
  · intro i
    change fixed (p i) (middle (p i))
    rcases p i with _ | (_ | _) <;> simp [fixed, middle]

private lemma label_unique (s t : Option Bool) (hs : fixed t (middle s))
    (ht : fixed s (middle t)) : s = t := by
  rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    norm_num [fixed, middle] at hs <;>
    norm_num [fixed, middle] at ht <;>
    rfl

private lemma cell_injective (d : ℕ) : Function.Injective (@cell d) := by
  intro p q h
  funext i
  have hp : sample p ∈ cell q := h ▸ sample_mem p
  have hq : sample q ∈ cell p := h.symm ▸ sample_mem q
  exact label_unique (p i) (q i) (hp.2 i) (hq.2 i)

private noncomputable def mark (a : ℝ) : Option Bool :=
  if a < 0 then some false else if 0 < a then some true else none

private def weight : Option Bool → ℝ
  | none => 0
  | some false => -1
  | some true => 1

private lemma mark_weight (p : Option Bool) : mark (weight p) = p := by
  rcases p with _ | (_ | _) <;> norm_num [mark, weight]

private lemma one_coordinate (a t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    a * t ≤ a * middle (mark a) ∧
    (a * t = a * middle (mark a) ↔ fixed (mark a) t) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · simp only [mark, if_pos ha, middle, fixed, mul_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg ha.le ht.1,
      (mul_eq_zero.mp · |>.resolve_left ha.ne), fun h => h.symm ▸ mul_zero a⟩
  · subst a
    simp [mark, fixed]
  · simp only [mark, if_neg (not_lt_of_ge ha.le), if_pos ha, middle, fixed]
    exact ⟨mul_le_mul_of_nonneg_left ht.2 ha.le,
      ⟨fun h => mul_left_cancel₀ ha.ne' h, fun h => congrArg (a * ·) h⟩⟩

private noncomputable def basis (d : ℕ) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

private lemma linear_sum {d : ℕ} (l : E d →ₗ[ℝ] ℝ) (x : E d) :
    l x = ∑ i, l (basis d i) * x i := by
  have hx := (basis d).sum_repr x
  conv_lhs => rw [← hx]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma maximize {d : ℕ} (l : E d →ₗ[ℝ] ℝ) :
    let p := fun i => mark (l (basis d i))
    (∀ x ∈ cube d, l x ≤ l (sample p)) ∧
      {x ∈ cube d | l x = l (sample p)} = cell p := by
  dsimp only
  let p : Fin d → Option Bool := fun i => mark (l (basis d i))
  have hs (i : Fin d) : sample p i = middle (p i) := rfl
  have step {x : E d} (hx : x ∈ cube d) (i : Fin d) :=
    one_coordinate (l (basis d i)) (x i) (hx i)
  change (∀ x ∈ cube d, l x ≤ l (sample p)) ∧
    {x ∈ cube d | l x = l (sample p)} = cell p
  constructor
  · intro x hx
    rw [linear_sum l x, linear_sum l (sample p)]
    exact Finset.sum_le_sum (fun i _ => (step hx i).1)
  · ext x
    change (x ∈ cube d ∧ l x = l (sample p)) ↔ (x ∈ cube d ∧ ∀ i, fixed (p i) (x i))
    constructor
    · rintro ⟨hx, he⟩
      refine ⟨hx, fun i => (step hx i).2.mp ?_⟩
      by_contra hne
      have hlt := lt_of_le_of_ne (step hx i).1 hne
      have ht : (∑ j, l (basis d j) * x j) < ∑ j, l (basis d j) * sample p j :=
        Finset.sum_lt_sum (fun j _ => (step hx j).1) ⟨i, Finset.mem_univ _, hlt⟩
      rw [← linear_sum, ← linear_sum, he] at ht
      exact (lt_irrefl _ ht)
    · rintro ⟨hx, hf⟩
      refine ⟨hx, ?_⟩
      rw [linear_sum l x, linear_sum l (sample p)]
      exact Finset.sum_congr rfl (fun i _ => (step hx i).2.mpr (hf i))

private lemma cell_isFace {d : ℕ} (p : Fin d → Option Bool) : IsFace (cube d) (cell p) := by
  classical
  by_cases hp : ∀ i, p i = none
  · left
    exact ⟨by ext x; simp [cell, hp, fixed], ⟨sample p, sample_mem p⟩⟩
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    let l : E d →ₗ[ℝ] ℝ := (basis d).constr ℝ (fun j => weight (p j))
    have hl (j) : l (basis d j) = weight (p j) := Module.Basis.constr_basis _ _ _ j
    have hn : l ≠ 0 := by
      intro h
      have hw := hl i
      rw [h, LinearMap.zero_apply] at hw
      rcases hpi : p i with _ | (_ | _)
      · exact hi hpi
      all_goals norm_num [hpi, weight] at hw
    have hm : (fun j => mark (l (basis d j))) = p := by
      funext j
      rw [hl, mark_weight]
    have hmax := maximize l
    dsimp only at hmax
    rw [hm] at hmax
    exact Or.inr ⟨l, hn, l (sample p), hmax.1, hmax.2.symm, ⟨sample p, sample_mem p⟩⟩

private lemma cell_surjective (d : ℕ) :
    Function.Surjective (fun p : Fin d → Option Bool =>
      (⟨cell p, cell_isFace p⟩ : {F // IsFace (cube d) F})) := by
  rintro ⟨F, hF⟩
  apply Exists.imp (fun p hp => Subtype.ext hp)
  rcases hF with ⟨rfl, _⟩ | ⟨l, _, b, hb, hF, x, hx⟩
  · exact ⟨fun _ => none, by ext x; simp [cell, fixed]⟩
  · let p : Fin d → Option Bool := fun i => mark (l (basis d i))
    obtain ⟨hu, hc⟩ := maximize l
    have hsp : sample p ∈ cube d := (sample_mem p).1
    rw [hF] at hx
    have he : l (sample p) = b := le_antisymm (hb _ hsp) (hx.2 ▸ hu _ hx.1)
    refine ⟨p, hc.symm.trans ?_⟩
    change {x ∈ cube d | l x = l (sample p)} = F
    rw [he]
    exact hF.symm

private lemma cube_card (d : ℕ) : Nat.card {F // IsFace (cube d) F} = 3 ^ d := by
  classical
  let e := Equiv.ofBijective (fun p : Fin d → Option Bool =>
    (⟨cell p, cell_isFace p⟩ : {F // IsFace (cube d) F}))
    ⟨fun _ _ h => cell_injective d (congrArg Subtype.val h), cell_surjective d⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

private lemma transport {d : ℕ} (e : E d ≃ᵃ[ℝ] E d) {P F : Set (E d)}
    (h : IsFace P F) : IsFace (e '' P) (e '' F) := by
  rcases h with ⟨rfl, hP⟩ | ⟨l, hl, b, hb, rfl, hN⟩
  · exact Or.inl ⟨rfl, hP.image e⟩
  · let m := l.comp (e.linear.symm : E d →ₗ[ℝ] E d)
    have hm (x : E d) : m (e.linear x) = l x := by
      change l (e.linear.symm (e.linear x)) = l x
      rw [LinearEquiv.symm_apply_apply]
    have hn : m ≠ 0 := by
      intro hz
      apply hl
      ext x
      rw [← hm x, hz, LinearMap.zero_apply, LinearMap.zero_apply]
    have he (x : E d) : e x = e.linear x + e 0 := by
      have h := e.toAffineMap.map_vadd (0 : E d) x
      change e (x + 0) = e.linear x + e 0 at h
      simpa only [add_zero] using h
    have hm' (x : E d) : m (e x) = l x + m (e 0) := by
      rw [he x, map_add, hm]
    refine Or.inr ⟨m, hn, b + m (e 0), ?_, ?_, hN.image e⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [hm']
      exact add_le_add_left (hb x hx) _
    · ext y
      constructor
      · rintro ⟨x, ⟨hx, heq⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hm' x).trans (congrArg (· + m (e 0)) heq)⟩
      · rintro ⟨⟨x, hx, rfl⟩, heq⟩
        exact ⟨x, ⟨hx, add_right_cancel ((hm' x).symm.trans heq)⟩, rfl⟩

private lemma inv_image_image {d : ℕ} (e : E d ≃ᵃ[ℝ] E d) (S : Set (E d)) :
    e.symm '' (e '' S) = S := by
  rw [Set.image_image]
  simp

private def facesEquiv {d : ℕ} (e : E d ≃ᵃ[ℝ] E d) (P : Set (E d)) :
    {F // IsFace P F} ≃ {F // IsFace (e '' P) F} where
  toFun F := ⟨e '' F.val, transport e F.property⟩
  invFun F := ⟨e.symm '' F.val, by
    simpa only [inv_image_image] using transport e.symm F.property⟩
  left_inv F := Subtype.ext (inv_image_image e F.val)
  right_inv F := Subtype.ext (by
    change e '' (e.symm '' F.val) = F.val
    rw [Set.image_image]
    simp)

theorem OMA.solution : OMA.R_mo_279507_R1.H1 := by
  intro d e
  change Nat.card {F // IsFace (e '' cube d) F} = 3 ^ d
  rw [← Nat.card_congr (facesEquiv e (cube d)), cube_card]
