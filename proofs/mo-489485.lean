import OMAStatements.S_mo_489485
import Mathlib.GroupTheory.GroupAction.ConjAct

open OMA.S_mo_489485 MulAction

namespace OrbitProof

variable {G K : Type} [Group G] [Field K] (N : Subgroup G)

section
variable [N.Normal]

lemma inner_conj [Fintype N] (g : G) (α β : N → K) :
    charInner N (conjFn N g α) (conjFn N g β) = charInner N α β := by
  let e : MulAut N := MulAut.conjNormal g⁻¹
  have he (f : N → K) (x : N) : conjFn N g f x = f (e x) := by
    apply congrArg f
    apply Subtype.ext
    simp [e]
  unfold charInner
  simp only [he, map_inv]
  exact congrArg ((Fintype.card N : K)⁻¹ * ·)
    (Equiv.sum_comp e.toEquiv (fun x : N => α x * β x⁻¹))

omit [Field K] in
lemma orbit_card (θ₀ : N → K) (O : Finset (N → K))
    (hO : ∀ θ : N → K, θ ∈ O ↔ ∃ g : G, θ = conjFn N g θ₀) :
    O.card = (inertiaSubgroup N θ₀).index := by
  let act : MulAction G (N → K) :=
    { smul := conjFn N
      one_smul := by
        intro θ
        change conjFn N 1 θ = θ
        funext x
        simp [conjFn]
      mul_smul := by
        intro a b θ
        change conjFn N (a * b) θ = conjFn N a (conjFn N b θ)
        funext x
        simp only [conjFn, mul_inv_rev, mul_assoc] }
  have ho : (O : Set (N → K)) = orbit G θ₀ := by
    ext θ
    change θ ∈ O ↔ ∃ g : G, conjFn N g θ₀ = θ
    rw [hO]
    exact exists_congr fun _ => eq_comm
  change O.card = (stabilizer G θ₀).index
  rw [index_stabilizer, ← ho, Set.ncard_coe_finset]

end

variable [Fintype N] (O : Finset (N → K)) (m : (N → K) → K)
    (f : N → K) (hf : ∀ n : N, f n = ∑ θ ∈ O, m θ * θ n)

include hf in
lemma expand_left (β : N → K) :
    charInner N f β = ∑ θ ∈ O, m θ * charInner N θ β := by
  unfold charInner
  simp only [hf, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by
    rw [mul_left_comm (m θ)]
    simp only [Finset.mul_sum]

include hf in
lemma expand_right (α : N → K) :
    charInner N α f = ∑ θ ∈ O, m θ * charInner N α θ := by
  unfold charInner
  simp only [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm (α x), mul_left_comm _ (m θ)]

end OrbitProof

open OrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_489485.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G Ω _ _ _ _ _ ω₀
    have hi (ω : Ω) : (stabilizer G ω).index = Fintype.card Ω := by
      rw [index_stabilizer_of_transitive, Nat.card_eq_fintype_card]
    have hc (ω : Ω) : Nat.card (stabilizer G ω) * Fintype.card Ω = Nat.card G := by
      rw [← hi ω, Subgroup.card_mul_index]
    refine ⟨fun ω => Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨ω₀⟩)
      ((hc ω).trans (hc ω₀).symm), (hi ω₀).symm, ?_⟩
    intro m d hm hd
    have const (u : Ω → ℕ) (hu : ∀ (g : G) (ω : Ω), u (g • ω) = u ω)
        (ω : Ω) : u ω = u ω₀ := by
      obtain ⟨g, rfl⟩ := exists_smul_eq G ω₀ ω
      exact hu g ω₀
    refine ⟨const m hm, const d hd, ?_⟩
    simp only [const m hm, const d hd, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, hi]
    exact mul_comm _ _
  · intro G Ω _ _ _ _ _ I hI ω₀
    have hc (ω : Ω) : Nat.card (I ω) = Nat.card (I ω₀) := by
      obtain ⟨g, rfl⟩ := exists_smul_eq G ω₀ ω
      let e : I ω₀ ≃ I (g • ω₀) :=
        Equiv.subtypeEquiv (MulAut.conj g).toEquiv (hI.2 g ω₀)
      exact (Nat.card_congr e).symm
    have prod (ω : Ω) :
        Nat.card (I ω) * (I ω).relIndex (stabilizer G ω) * Fintype.card Ω =
          Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← index_stabilizer_of_transitive G ω,
        mul_assoc, Subgroup.relIndex_mul_index (hI.1 ω), Subgroup.card_mul_index,
        Nat.card_eq_fintype_card]
    refine ⟨hc, ?_, prod ω₀⟩
    intro ω
    have he := (prod ω).trans (prod ω₀).symm
    rw [hc ω] at he
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨ω₀⟩) he)
  · intro G K _ _ _ N _ _
    have at_one (g : G) (α : N → K) : conjFn N g α 1 = α 1 := by
      apply congrArg α
      apply Subtype.ext
      simp
    refine ⟨inner_conj N, at_one, ?_⟩
    intro _ χ θ₀ O m hχ hθ hO orth dec
    let f : N → K := fun n => χ n.1
    have le : N ≤ inertiaSubgroup N θ₀ := by
      intro g hg
      change conjFn N g θ₀ = θ₀
      funext x
      exact hθ ⟨g, hg⟩ x
    have card := orbit_card N θ₀ O hO
    have inv (g : G) : conjFn N g f = f := by
      funext n
      exact hχ g n.1
    have coeff (θ : N → K) (h : θ ∈ O) : charInner N f θ = m θ := by
      rw [expand_left N O m f dec θ]
      rw [Finset.sum_eq_single_of_mem θ h]
      · rw [orth θ h θ h, if_pos rfl, mul_one]
      · intro ψ hψ hne
        rw [orth ψ hψ θ h, if_neg hne, mul_zero]
    have mult (θ : N → K) (h : θ ∈ O) : m θ = charInner N f θ₀ := by
      rw [← coeff θ h]
      obtain ⟨g, rfl⟩ := (hO θ).mp h
      simpa only [inv g] using inner_conj N g f θ₀
    refine ⟨le, mult, card, ?_, ?_, ?_⟩
    · change χ (1 : N).1 = charInner N f θ₀ * θ₀ 1 * _
      rw [dec, ← card, mul_comm _ (O.card : K), ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun θ h => ?_
      rw [mult θ h]
      obtain ⟨g, rfl⟩ := (hO θ).mp h
      rw [at_one]
    · change charInner N f f = _ * (charInner N f θ₀) ^ 2
      rw [expand_right N O m f dec f, ← card, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun θ h => ?_
      rw [coeff θ h, mult θ h, pow_two]
    · rw [card, Subgroup.relIndex_mul_index le]
