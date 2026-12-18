import OMAStatements.S_mo_288477

open OMA.S_mo_288477

lemma mo288477_table_iso {G H : Type} [Group G] [Group H]
    {n m : ℕ} (e : Fin n ≃ G) (f : Fin m ≃ H)
    (ht : table G e = table H f) : Nonempty (G ≃* H) := by
  have hc : n = m := by
    simpa [table] using congrArg List.length ht
  subst m
  have hentry (i j : Fin n) : e.symm (e i * e j) = f.symm (f i * f j) := by
    apply Fin.ext
    have hh := congrArg (fun l : List (List ℕ) =>
      (l[i.val]?).bind fun r => r[j.val]?) ht
    simpa [table, List.getElem?_ofFn, i.isLt, j.isLt] using hh
  refine ⟨{ e.symm.trans f with map_mul' := ?_ }⟩
  intro x y
  change f (e.symm (x * y)) = f (e.symm x) * f (e.symm y)
  simpa using congrArg f (hentry (e.symm x) (e.symm y))

lemma mo288477_table_transport {G H : Type} [Group G] [Group H]
    (E : G ≃* H) {n m : ℕ} (h : n = m) (e : Fin n ≃ G) :
    table G e = table H ((finCongr h.symm).trans (e.trans E.toEquiv)) := by
  subst m
  unfold table
  congr 1
  funext i
  congr 1
  funext j
  simp [← map_mul]

lemma mo288477_tables_subset {G H : Type} [Group G] [Group H]
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] (E : G ≃* H) : tables G ⊆ tables H := by
  classical
  intro t ht
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr
    ⟨_, Finset.mem_univ _, (mo288477_table_transport E (Fintype.card_congr E.toEquiv) e).symm⟩

lemma mo288477_least_mem (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    least G ∈ tables G := by
  classical
  have h : (tables G).Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨(Fintype.equivFin G).symm, Finset.mem_univ _, rfl⟩⟩
  simpa only [least, dif_pos h] using Finset.min'_mem (tables G) h

theorem OMA.solution : type_of% @OMA.S_mo_288477.main := by
  intro G H _ _ _ _ _ _
  constructor
  · intro h
    have hcode : Encodable.encode (least G) = Encodable.encode (least H) := by
      simpa [normalForm] using congrArg (fun s : String => s.toList.length) h
    have hleast := Encodable.encode_injective hcode
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp (mo288477_least_mem G)
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (mo288477_least_mem H)
    exact mo288477_table_iso e f (he.trans (hleast.trans hf.symm))
  · rintro ⟨E⟩
    have ht : tables G = tables H :=
      Finset.Subset.antisymm (mo288477_tables_subset E) (mo288477_tables_subset E.symm)
    have hleast : least G = least H := by
      unfold least
      rw [ht]
    simp only [normalForm, hleast]
