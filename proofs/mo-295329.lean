import OMAStatements.S_mo_295329
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

theorem OMA.solution : type_of% @OMA.S_mo_295329.main := by
  intro G Ω _ _ _ _ _ B hB hblock
  classical
  have hsmul_inj : ∀ g : G, Function.Injective (fun x : Ω => g • x) :=
    fun g => MulAction.injective g
  have himage_mul : ∀ g h : G, (B.image (h • ·)).image (g • ·) = B.image ((g * h) • ·) := by
    intro g h
    ext x
    simp only [Finset.mem_image, mul_smul]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨h • b, ⟨b, hb, rfl⟩, rfl⟩
  have hcover : ∀ x : Ω, ∃ g : G, x ∈ B.image (g • ·) := by
    intro x
    obtain ⟨b₀, hb₀⟩ := hB
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G b₀ x
    exact ⟨g, Finset.mem_image.mpr ⟨b₀, hb₀, hg⟩⟩
  have hdisj : ∀ g h : G, B.image (g • ·) = B.image (h • ·) ∨
      Disjoint (B.image (g • ·)) (B.image (h • ·)) := by
    intro g h
    rcases hblock (g⁻¹ * h) with heq | hdis
    · left
      have h1 := congrArg (fun S => S.image (g • ·)) heq
      rw [himage_mul, mul_inv_cancel_left] at h1
      exact h1.symm
    · right
      rw [Finset.disjoint_left]
      intro x hxg xh
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hxg
      obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_image.mp xh
      have hmem : b₁ ∈ B.image ((g⁻¹ * h) • ·) := by
        refine Finset.mem_image.mpr ⟨b₂, hb₂, ?_⟩
        rw [mul_smul, h2, inv_smul_smul]
      exact Finset.disjoint_left.mp hdis hmem hb₁
  have hcard : ∀ g : G, (B.image (g • ·)).card = B.card :=
    fun g => Finset.card_image_of_injective B (hsmul_inj g)
  refine ⟨hcover, hdisj, hcard, ?_⟩
  let f : Ω → Finset Ω := fun x => B.image ((Classical.choose (hcover x)) • ·)
  let T : Finset (Finset Ω) := Finset.univ.image f
  have hT_eq : T.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x),
      Classical.choose_spec (hcover x)⟩
  have hT_disj : (T : Set (Finset Ω)).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    exact (hdisj _ _).resolve_left hne
  have htot : Fintype.card Ω = T.card * B.card := by
    calc Fintype.card Ω
        = (Finset.univ : Finset Ω).card := rfl
      _ = (T.biUnion id).card := by rw [hT_eq]
      _ = ∑ S ∈ T, S.card := Finset.card_biUnion hT_disj
      _ = ∑ _ ∈ T, B.card := by
          refine Finset.sum_congr rfl fun S hS => ?_
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hS
          exact hcard _
      _ = T.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
  exact ⟨T.card, by rw [htot, mul_comm]⟩
