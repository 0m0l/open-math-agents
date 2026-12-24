import OMAStatements.S_mo_498082

open OMA.S_mo_498082 Cardinal

private def part (c : Set ℕ) (i : ℕ) : Set ℕ :=
  {j | Nat.pair i j + 1 ∈ c}

private def pack (b : Bool) (f : ℕ → Set ℕ) : Set ℕ :=
  {n | match n with
       | 0 => b = true
       | k+1 => (Nat.unpair k).2 ∈ f (Nat.unpair k).1}

private theorem unpack (b : Bool) (f : ℕ → Set ℕ) (i : ℕ) :
    part (pack b f) i = f i := by
  ext j
  simp [part, pack, Nat.unpair_pair]

private noncomputable def decode (V : ℕ → Set ℝ) : ℕ → Set ℕ → Set ℝ
  | 0, c => {x | ∃ i ∈ c, x ∈ V i}
  | n+1, c => by
    classical
    exact if 0 ∈ c then ⋃ i, decode V n (part c i) else ⋂ i, decode V n (part c i)

private theorem coding (sel : SelectCodes) : ∃ D : ℕ → Set ℕ → Set ℝ,
    (∀ w A, Level w A → ∃ c, D w.length c = A) ∧
    ∃ B : Set ℝ, ∀ n c, D n c ≠ B := by
  obtain ⟨V,hV⟩ := TopologicalSpace.exists_seq_basis ℝ
  refine ⟨decode V, ?_, ?_⟩
  · intro w
    induction w with
    | nil =>
      intro A h
      refine ⟨{i | V i ⊆ A}, ?_⟩
      apply Set.ext
      intro x
      change (∃ i, V i ⊆ A ∧ x ∈ V i) ↔ x ∈ A
      constructor
      · rintro ⟨i,hi,hx⟩
        exact hi hx
      · intro hx
        obtain ⟨_,⟨i,rfl⟩,hi,hs⟩ := hV.isOpen_iff.mp h x hx
        exact ⟨i,hs,hi⟩
    | cons b w ih =>
      intro A h
      rw [Level] at h
      obtain ⟨U,hU,rfl⟩ := h
      obtain ⟨f,hf⟩ := sel (fun i => {c | decode V w.length c = U i})
        (fun i => ih _ (hU i))
      change ∀ i, decode V w.length (f i) = U i at hf
      refine ⟨pack b f, ?_⟩
      rw [List.length_cons, decode]
      have tag : 0 ∈ pack b f ↔ b = true := Iff.rfl
      cases b <;> simp [tag, unpack, hf]
  · have hc : #(ℕ × Set ℕ) = #ℝ := by
      rw [mk_prod, lift_id, lift_id, mk_nat, mk_set_nat, aleph0_mul_continuum, mk_real]
    obtain ⟨e⟩ := Cardinal.eq.mp hc
    let B : Set ℝ := {x | x ∉ decode V (e.symm x).1 (e.symm x).2}
    refine ⟨B, ?_⟩
    intro n c he
    have bad : e (n,c) ∈ B ↔ e (n,c) ∉ decode V n c := by simp [B]
    rw [he] at bad
    have no : e (n,c) ∉ B := fun h => bad.mp h h
    exact no (bad.mpr no)

theorem OMA.solution : type_of% @OMA.S_mo_498082.main := by
  refine ⟨coding, ?_⟩
  have sel : SelectCodes := by
    intro F h
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  obtain ⟨D,code,B,miss⟩ := coding sel
  refine ⟨B, ?_⟩
  intro w h
  obtain ⟨c,hc⟩ := code w B h
  exact miss w.length c hc
