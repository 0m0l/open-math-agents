import OMAStatements.S_mo_301386

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

private theorem seq_left {A B D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] (f : A →+ B) (g : B →+ D) (h : f.range = g.ker)
    [Subsingleton A] : Function.Injective g := by
  intro x y e
  have hm : x - y ∈ f.range := by
    rw [h, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact e
  obtain ⟨a, ha⟩ := hm
  rw [Subsingleton.elim a 0, map_zero] at ha
  exact sub_eq_zero.mp ha.symm

private theorem seq_right {A B D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] (f : A →+ B) (g : B →+ D) (h : f.range = g.ker)
    [Subsingleton D] : Function.Surjective f := by
  intro b
  have hm : b ∈ f.range := by
    rw [h, AddMonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  exact hm

private theorem seq_finite {A B D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] (f : A →+ B) (g : B →+ D) (h : f.range = g.ker)
    [Finite A] [Finite D] : Finite B := by
  classical
  haveI : Finite f.range :=
    Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  haveI : Finite g.ker := h ▸ (inferInstance : Finite f.range)
  choose r hr using g.rangeRestrict_surjective
  let s (b : B) := r (g.rangeRestrict b)
  have hs (b : B) : g (s b) = g b :=
    congrArg Subtype.val (hr (g.rangeRestrict b))
  let k (b : B) : g.ker := ⟨b - s b, by simp [AddMonoidHom.mem_ker, hs]⟩
  refine Finite.of_injective (fun b => (g b, k b)) ?_
  intro x y e
  have eg : g x = g y := congrArg Prod.fst e
  have es : s x = s y := congrArg r (Subtype.ext eg)
  have ek : x - s x = y - s y := congrArg (fun p : D × g.ker => p.2.val) e
  rw [es] at ek
  simpa only [sub_add_cancel] using congrArg (fun b => b + s y) ek

theorem OMA.solution : type_of% @OMA.S_mo_301386.main := by
  intro C _ _ _ _ _ _ T hT W
  let F := preadditiveCoyoneda.obj (Opposite.op W)
  let α (n : ℤ) : (W ⟶ T.obj₁⟦n⟧) →+ (W ⟶ T.obj₂⟦n⟧) := ((F.shift n).map T.mor₁).hom
  let β (n : ℤ) : (W ⟶ T.obj₂⟦n⟧) →+ (W ⟶ T.obj₃⟦n⟧) := ((F.shift n).map T.mor₂).hom
  let δ (n : ℤ) : (W ⟶ T.obj₃⟦n⟧) →+ (W ⟶ T.obj₁⟦n + 1⟧) := (F.homologySequenceδ T n (n + 1) rfl).hom
  have h₁ (n : ℤ) : (α n).range = (β n).ker :=
    (F.homologySequence_exact₂ T hT n).ab_range_eq_ker
  have h₂ (n : ℤ) : (β n).range = (δ n).ker :=
    (F.homologySequence_exact₃ T hT n (n + 1) rfl).ab_range_eq_ker
  have h₃ (n : ℤ) : (δ n).range = (α (n + 1)).ker :=
    (F.homologySequence_exact₁ T hT n (n + 1) rfl).ab_range_eq_ker
  refine ⟨α, β, δ, fun _ _ => rfl, fun _ _ => rfl, ?_, h₁, h₂, h₃,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f
    exact preadditiveCoyoneda_homologySequenceδ_apply T n (n + 1) rfl f
  · intro h n
    letI := h n
    letI := h (n - 1)
    have e : n - 1 + 1 = n := by omega
    have hi := seq_left _ _ (h₃ (n - 1))
    rw [e] at hi
    exact ⟨hi, seq_right _ _ (h₁ n)⟩
  · intro h n
    letI := h n
    letI := h (n + 1)
    exact ⟨seq_left _ _ (h₂ n), seq_right _ _ (h₃ n)⟩
  · intro h n
    letI := h n
    letI := h (n + 1)
    exact ⟨seq_left _ _ (h₁ n), seq_right _ _ (h₂ n)⟩
  · intro hB hD n
    letI := hB n
    letI := hD (n - 1)
    have e : n - 1 + 1 = n := by omega
    have hf := seq_finite _ _ (h₃ (n - 1))
    rwa [e] at hf
  · intro hA hD n
    letI := hA n
    letI := hD n
    exact seq_finite _ _ (h₁ n)
  · intro hA hB n
    letI := hB n
    letI := hA (n + 1)
    exact seq_finite _ _ (h₂ n)
