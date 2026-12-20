import OMAStatements.S_mo_489206

open OMA.S_mo_489206

namespace OMA.P_mo_489206

private def proj {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ) (i : Node n) :
    V R a →ₗ[R] block R a i where
  toFun x :=
    ⟨fun t => if i.l ≤ t ∧ t ≤ i.r then x t else 0, by
      intro t ht
      simp [ht]⟩
  map_add' x y := by
    ext t
    by_cases ht : i.l ≤ t ∧ t ≤ i.r <;> simp [ht]
  map_smul' c x := by
    ext t
    by_cases ht : i.l ≤ t ∧ t ≤ i.r <;> simp [ht]

private lemma proj_subtype {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ) (i : Node n)
    (y : block R a i) : proj R a i ((block R a i).subtype y) = y := by
  ext t k
  by_cases ht : i.l ≤ t ∧ t ≤ i.r
  · change (if i.l ≤ t ∧ t ≤ i.r then y.val t else 0) k = y.val t k
    simp [ht]
  · change (if i.l ≤ t ∧ t ≤ i.r then y.val t else 0) k = y.val t k
    simp [ht, y.property t ht]

private lemma subtype_proj_of_mem {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ) (i : Node n)
    {x : V R a} (hx : x ∈ block R a i) :
    (block R a i).subtype (proj R a i x) = x := by
  ext t k
  by_cases ht : i.l ≤ t ∧ t ≤ i.r
  · change (if i.l ≤ t ∧ t ≤ i.r then x t else 0) k = x t k
    simp [ht]
  · change (if i.l ≤ t ∧ t ≤ i.r then x t else 0) k = x t k
    simp [ht, hx t ht]

private lemma frame_map_iff {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ) (i : Node n)
    (d : ℕ) (U : Submodule R (block R a i)) :
    Frame R d U ↔ Frame R d (U.map (block R a i).subtype) := by
  constructor
  · rintro ⟨u, q, hqu, hmem⟩
    refine ⟨(block R a i).subtype.comp u, q.comp (proj R a i), ?_, ?_⟩
    · intro x
      change q (proj R a i ((block R a i).subtype (u x))) = x
      rw [proj_subtype, hqu]
    · intro y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases (hmem z).mp hz with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨u x, (hmem (u x)).mpr ⟨x, rfl⟩, rfl⟩
  · rintro ⟨u, q, hqu, hmem⟩
    have hu_mem : ∀ x, u x ∈ block R a i := by
      intro x
      rcases (hmem (u x)).mpr ⟨x, rfl⟩ with ⟨z, _, hz⟩
      rw [← hz]
      exact z.property
    refine ⟨(proj R a i).comp u, q.comp (block R a i).subtype, ?_, ?_⟩
    · intro x
      change q ((block R a i).subtype (proj R a i (u x))) = x
      rw [subtype_proj_of_mem R a i (hu_mem x), hqu]
    · intro y
      constructor
      · intro hy
        have hy' : (block R a i).subtype y ∈ U.map (block R a i).subtype := ⟨y, hy, rfl⟩
        rcases (hmem _).mp hy' with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        change proj R a i (u x) = y
        rw [hx, proj_subtype]
      · rintro ⟨x, hx⟩
        have hux : u x = (block R a i).subtype y := by
          rw [← subtype_proj_of_mem R a i (hu_mem x)]
          exact congrArg (block R a i).subtype hx
        have hy' : (block R a i).subtype y ∈ U.map (block R a i).subtype :=
          (hmem _).mpr ⟨x, hux⟩
        rcases hy' with ⟨z, hz, hz_eq⟩
        have : z = y := Subtype.ext hz_eq
        rwa [← this]

private lemma quiverGrass_iff_arrayLocus {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ)
    (U : Diagram R a) :
    QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U) := by
  constructor
  · rintro ⟨hframe, harrow⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (frame_map_iff R a i (size a i) (U i)).mp (hframe i)
    · intro i j h y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨arrowMap R a h x, harrow i j h x hx, rfl⟩
    · intro i _ y hy t ht
      rcases hy with ⟨x, _, rfl⟩
      exact x.property t (fun hc => not_lt_of_ge hc.2 ht)
    · intro i _ y hy t ht
      rcases hy with ⟨x, _, rfl⟩
      exact x.property t (fun hc => not_lt_of_ge hc.1 ht)
  · rintro ⟨hframe, harrow, _, _⟩
    refine ⟨?_, ?_⟩
    · intro i
      exact (frame_map_iff R a i (size a i) (U i)).mpr (hframe i)
    · intro i j h x hx
      have hmem : (block R a i).subtype x ∈ ambient R a U j :=
        harrow i j h ⟨x, hx, rfl⟩
      rcases hmem with ⟨z, hz, hz_eq⟩
      have : z = arrowMap R a h x := Subtype.ext hz_eq
      rwa [← this]

private lemma le_block_of_arrayLocus {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ)
    {W : Node n → Submodule R (V R a)} (hW : ArrayLocus R a W) (i : Node n) :
    W i ≤ block R a i := by
  intro x hx t ht
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.l.isLt
  by_cases htl : t < i.l
  · let j : Node n :=
      ⟨i.l, ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩,
        Nat.lt_of_lt_of_le i.lt (Nat.le_sub_one_of_lt i.r.isLt)⟩
    have hij : Arrow i j := ⟨le_rfl, Nat.le_sub_one_of_lt i.r.isLt⟩
    have hjr : j.r.val + 1 = n := Nat.sub_add_cancel hpos
    exact hW.2.2.2 j hjr x (hW.2.1 i j hij hx) t htl
  · have htr : i.r < t := lt_of_not_ge fun hle => ht ⟨le_of_not_gt htl, hle⟩
    let j : Node n :=
      ⟨⟨0, hpos⟩, i.r,
        by
          show 0 < i.r.val
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.lt⟩
    have hij : Arrow i j := ⟨Nat.zero_le _, le_rfl⟩
    exact hW.2.2.1 j rfl x (hW.2.1 i j hij hx) t htr

end OMA.P_mo_489206

theorem OMA.solution : type_of% @OMA.S_mo_489206.main := by
  intro n R _ a
  constructor
  · intro U
    exact OMA.P_mo_489206.quiverGrass_iff_arrayLocus R a U
  · intro W hW
    let U : Diagram R a := fun i => (W i).comap (block R a i).subtype
    have h_amb : ambient R a U = W := by
      funext i
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        have hxb : x ∈ block R a i := OMA.P_mo_489206.le_block_of_arrayLocus R a hW i hx
        exact ⟨⟨x, hxb⟩, hx, rfl⟩
    refine ⟨U, ⟨?_, h_amb⟩, ?_⟩
    · exact (OMA.P_mo_489206.quiverGrass_iff_arrayLocus R a U).mpr (by rwa [h_amb])
    · rintro U' ⟨_, hU'_amb⟩
      funext i
      have hi : (U' i).map (block R a i).subtype = (U i).map (block R a i).subtype := by
        change ambient R a U' i = ambient R a U i
        rw [hU'_amb, h_amb]
      exact Submodule.map_injective_of_injective (block R a i).subtype_injective hi
