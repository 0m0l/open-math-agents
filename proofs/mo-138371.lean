import OMAStatements.S_mo_138371
import Mathlib

open Finset OMA.S_mo_138371

section
variable {V : Type}

theorem OMA.mo138371_memS (f : V → V) (S : Finset V) (hp : ∀ i, f i ∈ S ↔ i ∈ S) {x y : V}
    (h : Relation.EqvGen (fun i j => f i = j) x y) : (x ∈ S ↔ y ∈ S) := by
  induction h with
  | rel x y hxy => rw [← hxy, hp]
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

def OMA.mo138371_restr (f : V → V) (S : Finset V) (hp : ∀ i, f i ∈ S ↔ i ∈ S) : S → S :=
  fun i => ⟨f i, (hp i).2 i.2⟩

theorem OMA.mo138371_rel_restr (f : V → V) (S : Finset V) (hp : ∀ i, f i ∈ S ↔ i ∈ S) {x y : V}
    (h : Relation.EqvGen (fun i j => f i = j) x y) : ∀ (hx : x ∈ S) (hy : y ∈ S),
    Relation.EqvGen (fun i j => OMA.mo138371_restr f S hp i = j) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel x y hxy =>
    intro hx hy
    exact Relation.EqvGen.rel _ _ (Subtype.ext hxy)
  | refl x => intro hx hy; exact Relation.EqvGen.refl _
  | symm x y _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
  | trans x y z h1 _ ih1 ih2 =>
    intro hx hz
    have hy : y ∈ S := (OMA.mo138371_memS f S hp h1).1 hx
    exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)

theorem OMA.mo138371_rel_of_restr (f : V → V) (S : Finset V) (hp : ∀ i, f i ∈ S ↔ i ∈ S) {a b : S}
    (h : Relation.EqvGen (fun i j => OMA.mo138371_restr f S hp i = j) a b) :
    Relation.EqvGen (fun i j => f i = j) a.1 b.1 := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (congrArg Subtype.val hxy)
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem OMA.mo138371_char [DecidableEq V] (f : V → V) (S : Finset V) (u : V) (hu : u ∈ S) :
    (∀ v, subsetRel f u v ↔ v ∈ S) ↔
      ∃ hp : (∀ i, f i ∈ S ↔ i ∈ S), subsetConnected (OMA.mo138371_restr f S hp) := by
  constructor
  · intro h
    have hp : ∀ i, f i ∈ S ↔ i ∈ S := by
      intro i
      rw [← h, ← h]
      constructor
      · intro h1
        exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl))
      · intro h1
        exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ rfl)
    refine ⟨hp, ?_⟩
    intro a b
    have ha := (h a.1).2 a.2
    have hb := (h b.1).2 b.2
    exact OMA.mo138371_rel_restr f S hp
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha) hb) a.2 b.2
  · rintro ⟨hp, hc⟩ v
    constructor
    · intro h
      exact (OMA.mo138371_memS f S hp h).1 hu
    · intro hv
      exact OMA.mo138371_rel_of_restr f S hp (hc ⟨u, hu⟩ ⟨v, hv⟩)

end

open scoped Classical in
theorem OMA.mo138371_key {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (S : Finset V)
    (u : V) (hu : u ∈ S) :
    (∑ f : V → V, if (∀ v, subsetRel f u v ↔ v ∈ S) then mapWeight a f else 0) =
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) := by
  classical
  simp_rw [OMA.mo138371_char _ S u hu]
  rw [← Finset.sum_filter]
  unfold connectedTotal allMass
  rw [Fintype.prod_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let glue : (S → S) → (↥Sᶜ → ↥Sᶜ) → V → V := fun g h i =>
    if hi : i ∈ S then (g ⟨i, hi⟩).1 else (h ⟨i, Finset.mem_compl.mpr hi⟩).1
  have hglue_p : ∀ g h, ∀ i, glue g h i ∈ S ↔ i ∈ S := by
    intro g h i
    by_cases hi : i ∈ S
    · simp only [glue, dif_pos hi, hi, iff_true]; exact (g ⟨i, hi⟩).2
    · simp only [glue, dif_neg hi, hi, iff_false]
      exact Finset.mem_compl.mp (h ⟨i, Finset.mem_compl.mpr hi⟩).2
  have hglue_r : ∀ g h, OMA.mo138371_restr (glue g h) S (hglue_p g h) = g := by
    intro g h; funext i
    apply Subtype.ext
    simp [OMA.mo138371_restr, glue, i.2]
  refine Finset.sum_bij' (fun f hf => (⟨OMA.mo138371_restr f S (Finset.mem_filter.mp hf).2.choose,
        (Finset.mem_filter.mp hf).2.choose_spec⟩,
        fun x : ↥Sᶜ => (⟨f x, by
          have hp := (Finset.mem_filter.mp hf).2.choose
          rw [Finset.mem_compl, hp]; exact Finset.mem_compl.mp x.2⟩ : ↥Sᶜ)))
    (fun gh _ => glue gh.1.1 gh.2) ?_ ?_ ?_ ?_ ?_
  · intro f hf; exact Finset.mem_univ _
  · rintro ⟨⟨g, hg⟩, h⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hglue_p g h, ?_⟩
    rw [hglue_r]; exact hg
  · intro f hf
    funext i
    by_cases hi : i ∈ S
    · simp [glue, hi, OMA.mo138371_restr]
    · simp [glue, hi]
  · rintro ⟨⟨g, hg⟩, h⟩ _
    have hp := hglue_p g h
    ext i
    · simp [OMA.mo138371_restr, glue, i.2]
    · have : (i : V) ∉ S := Finset.mem_compl.mp i.2
      simp [glue, this]
  · intro f hf
    unfold mapWeight restrictMatrix
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
    rfl

open scoped Classical in
theorem OMA.mo138371_fib {V : Type} [Fintype V] [DecidableEq V] (u : V) (g : (V → V) → ℝ) :
    ∑ f : V → V, g f = ∑ S : Finset V, ∑ f : V → V,
      if (∀ w, subsetRel f u w ↔ w ∈ S) then g f else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  have hiff : ∀ S : Finset V, (∀ w, subsetRel f u w ↔ w ∈ S) ↔ (univ.filter (subsetRel f u) = S) := by
    intro S
    constructor
    · intro h; ext w; simp [h w]
    · intro h w; rw [← h]; simp
  simp_rw [hiff]
  rw [Finset.sum_ite_eq]
  simp

open scoped Classical in
theorem OMA.mo138371_X0 {V : Type} [Fintype V] [DecidableEq V] (u : V) (S : Finset V) (hu : u ∉ S) (g : (V → V) → ℝ) :
    (∑ f : V → V, if (∀ w, subsetRel f u w ↔ w ∈ S) then g f else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  rw [if_neg]
  intro h
  exact hu ((h u).1 (Relation.EqvGen.refl u))

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_138371.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ a u
    have hall : allMass a = ∑ f : V → V, mapWeight a f := by
      unfold allMass mapWeight; rw [Fintype.prod_sum]
    rw [hall, OMA.mo138371_fib u]
    have hXuniv : (∑ f : V → V, if (∀ w, subsetRel f u w ↔ w ∈ (univ : Finset V)) then mapWeight a f else 0)
        = connectedTotal a := by
      unfold connectedTotal
      rw [← Finset.sum_subtype (univ.filter subsetConnected) (by simp) (fun f => mapWeight a f),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      apply if_congr _ rfl rfl
      simp only [Finset.mem_univ, iff_true]
      constructor
      · intro h x y
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h x)) (h y)
      · intro h w; exact h u w
    have hsplit : ∀ S : Finset V, (∑ f : V → V, if (∀ w, subsetRel f u w ↔ w ∈ S) then mapWeight a f else 0) =
        (if S = univ then connectedTotal a else 0) +
        (if u ∈ S ∧ S ≠ univ then connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ)
          else 0) := by
      intro S
      by_cases hS : S = univ
      · subst hS; rw [hXuniv]; simp
      · rw [if_neg hS, zero_add]
        by_cases hu : u ∈ S
        · rw [if_pos ⟨hu, hS⟩, OMA.mo138371_key a S u hu]
        · rw [if_neg (fun h => hu h.1), OMA.mo138371_X0 u S hu]
    rw [Finset.sum_congr rfl (fun S _ => hsplit S), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  · intro n a hnn hrow
    refine ⟨⟨fun f => Finset.prod_nonneg fun i _ => hnn _ _, ?_⟩, ?_, ?_⟩
    · unfold mass; rw [← Fintype.prod_sum]; simp [hrow]
    · intro P
      let h : Setoid (Vertex n) → ℝ := fun P => ∑ f : Vertex n → Vertex n,
        if component f = P then mass a f else 0
      have hg : ∀ Q, internalMass a Q = ∑ P ∈ Iic Q, h P := by
        intro Q
        unfold internalMass
        rw [Fintype.prod_sum]
        simp only [h]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.sum_ite_eq]
        by_cases hQ : ∀ i, Q i (f i)
        · have hle : component f ≤ Q :=
            Setoid.eqvGen_le (r := fun u v => f u = v) (fun x y (hxy : f x = y) => hxy ▸ hQ x)
          rw [if_pos (Finset.mem_Iic.mpr hle)]
          unfold mass
          exact Finset.prod_congr rfl fun i _ => if_pos (hQ i)
        · push Not at hQ
          obtain ⟨i, hi⟩ := hQ
          have hn : ¬ component f ∈ Iic Q := fun hle =>
            hi ((Finset.mem_Iic.mp hle : component f ≤ Q) (Relation.EqvGen.rel i (f i) rfl))
          rw [if_neg hn]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      exact IncidenceAlgebra.moebius_inversion_bot h (internalMass a) hg P
    · intro u v
      unfold pairProbability
      rw [OMA.mo138371_fib u]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hu : u ∈ S
      · rw [← OMA.mo138371_key a S u hu]
        by_cases hv : v ∈ S
        · rw [if_pos ⟨hv, hu⟩]
          apply Finset.sum_congr rfl
          intro f _
          by_cases hc : ∀ w, subsetRel f u w ↔ w ∈ S
          · rw [if_pos hc, if_pos hc, if_pos (show (component f) u v from (hc v).2 hv)]; rfl
          · rw [if_neg hc, if_neg hc]
        · rw [if_neg (fun h => hv h.1)]
          apply Finset.sum_eq_zero
          intro f _
          by_cases hc : ∀ w, subsetRel f u w ↔ w ∈ S
          · rw [if_pos hc, if_neg (show ¬ (component f) u v from fun h => hv ((hc v).1 h))]
          · rw [if_neg hc]
      · rw [if_neg (fun h => hu h.2)]
        exact OMA.mo138371_X0 u S hu _
