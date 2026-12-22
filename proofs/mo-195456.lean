import OMAStatements.S_mo_195456
import Mathlib

/-!
For a chart of `B` with representative `w`, factor `b ∈ B` along the ordering `surviving ++ rest`
(a permutation of the roots): `b * w = word surviving * w * (w⁻¹ * word rest * w) * (w⁻¹ * d * w)`
and the last two factors lie in `Q` (transported roots are positive or Levi, the torus is in `Q`).
So the cell is the image of `A`. The matrix condition is `(ρ (D y * ...))` block-upper form, i.e.
`(D y)⁻¹ * A z ∈ Q`, i.e. both points of `G ⧸ Q` coincide; the second claim follows.
-/

theorem OMA.solution : type_of% @OMA.S_mo_195456.main := by
  intro G R ι _ _ _ u B Bminus T Q w v c e positive levi ρ block _ hTQ hroot hQ A D
  have hcell : ∀ (B' : Subgroup G) (w' : G) (c' : OMA.S_mo_195456.Chart u B' T w'),
      OMA.S_mo_195456.cell B' Q w' = {x | ∃ z, (QuotientGroup.mk
        (OMA.S_mo_195456.word u (OMA.S_mo_195456.surviving c' positive levi) z * w') : G ⧸ Q)
          = x} := by
    intro B' w' c'
    have hrest : ∀ (l : List R) (z : R → ℂ),
        (∀ r ∈ l, (positive (c'.invAct r) || levi (c'.invAct r)) = true) →
        w'⁻¹ * OMA.S_mo_195456.word u l z * w' ∈ Q := by
      intro l z
      induction l with
      | nil => intro _; simp [OMA.S_mo_195456.word]
      | cons r t ih =>
        intro h
        have h1 : w'⁻¹ * u r (Multiplicative.ofAdd (z r)) * w' ∈ Q :=
          (hroot _).2 (h r List.mem_cons_self) (c'.transport r _)
        have h2 := ih (fun s hs => h s (List.mem_cons_of_mem r hs))
        have e : w'⁻¹ * OMA.S_mo_195456.word u (r :: t) z * w' =
            (w'⁻¹ * u r (Multiplicative.ofAdd (z r)) * w') *
              (w'⁻¹ * OMA.S_mo_195456.word u t z * w') := by
          simp only [OMA.S_mo_195456.word, List.map_cons, List.prod_cons]
          group
        rw [e]
        exact Q.mul_mem h1 h2
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hperm : (OMA.S_mo_195456.surviving c' positive levi ++
          c'.roots.filter (fun r => !!(positive (c'.invAct r) || levi (c'.invAct r)))).Perm
            c'.roots := List.filter_append_perm _ _
      obtain ⟨z, d, hd, rfl⟩ := c'.factor _ hperm b hb
      refine ⟨z, QuotientGroup.eq.2 ?_⟩
      have hr := hrest
        (c'.roots.filter (fun r => !!(positive (c'.invAct r) || levi (c'.invAct r)))) z
        (fun r hr => by simpa using (List.mem_filter.1 hr).2)
      have halg : ∀ l1 l2 : List R, (OMA.S_mo_195456.word u l1 z * w')⁻¹ *
          (OMA.S_mo_195456.word u (l1 ++ l2) z * d * w')
          = (w'⁻¹ * OMA.S_mo_195456.word u l2 z * w') * (w'⁻¹ * d * w') := by
        intro l1 l2
        simp only [OMA.S_mo_195456.word, List.map_append, List.prod_append]
        group
      rw [halg]
      exact Q.mul_mem hr (hTQ (c'.torus d hd))
    · rintro ⟨z, rfl⟩
      refine ⟨_, B'.list_prod_mem ?_, rfl⟩
      intro g hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
      exact c'.inside r (List.mem_of_mem_filter hr) ((u r).mem_range.2 ⟨_, rfl⟩)
  have hk : ∀ g h : G, (∀ i j, block j < block i →
      (∑ k, ((ρ g)⁻¹).val i k * (ρ h).val k j) = 0) ↔ g⁻¹ * h ∈ Q := by
    intro g h
    rw [hQ, map_mul, map_inv]
    simp only [Units.val_mul, Matrix.mul_apply]
  refine ⟨hcell B w c, ?_⟩
  rw [hcell B w c, hcell Bminus v e]
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨y, hy⟩⟩
    exact ⟨z, y, rfl, (hk _ _).2 (QuotientGroup.eq.1 hy)⟩
  · rintro ⟨z, y, rfl, hzy⟩
    exact ⟨⟨z, rfl⟩, ⟨y, QuotientGroup.eq.2 ((hk _ _).1 hzy)⟩⟩
