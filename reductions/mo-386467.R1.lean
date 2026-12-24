import OMAStatements.S_mo_386467
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Data.Countable.Defs
import Mathlib.ModelTheory.ElementaryMaps

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_386467_R1

open FirstOrder OMA.S_mo_386467

/-- The complete theory of a global-selector expansion of the well-founded seed
carries the set axioms and the ordinal and hierarchy laws used below. -/
def H1 : Prop :=
  ∃ I : globalChoiceLanguage.Structure ZFSet.{0},
    letI := I
    (∀ x y : ZFSet.{0}, IsMem ZFSet.{0} x y ↔ x ∈ y) ∧
    ∀ (M : Type) [globalChoiceLanguage.Structure M],
      M ≅[globalChoiceLanguage] ZFSet.{0} →
      ModelsZFGlobalChoice M ∧
      (∀ a : M, IsVonNeumannOrdinal M a → ∃ v s w : M,
        IsVonNeumannStage M a v ∧ IsSuccessorSet M s a ∧ IsVonNeumannStage M s w) ∧
      (∀ a b v w : M, IsVonNeumannStage M a v → IsVonNeumannStage M b w →
        IsMem M a b → IsProperSubsetSet M v w) ∧
      (∀ a b s t : M, IsVonNeumannOrdinal M b → IsMem M a b →
        IsSuccessorSet M s a → IsSuccessorSet M t b → IsMem M s t) ∧
      (∀ a b s : M, IsLimitOrdinal M b → IsMem M a b →
        IsSuccessorSet M s a → IsMem M s b) ∧
      (∀ a v x : M, IsLimitOrdinal M a → IsVonNeumannStage M a v → IsMem M x v →
        ∃ b u : M, IsMem M b a ∧ IsVonNeumannStage M b u ∧ IsMem M x u) ∧
      (∀ a : M, IsCountableLimitOrdinal M a →
        ∃ e : M, IsEmptySet M e ∧ IsOrdinalSum M a e a)

/-- A countable model of the seed theory with a point whose parameter-free unary
formulas recur cofinally below it. -/
def H2 : Prop :=
  ∀ [globalChoiceLanguage.Structure ZFSet.{0}],
    (∀ x y : ZFSet.{0}, IsMem ZFSet.{0} x y ↔ x ∈ y) →
    ∃ (M : Type) (_ : Countable M) (I : globalChoiceLanguage.Structure M),
      letI := I
      M ≅[globalChoiceLanguage] ZFSet.{0} ∧
      ∃ a : M, IsCountableLimitOrdinal M a ∧
        ∀ (φ : globalChoiceLanguage.Formula (Fin 1)), φ.Realize (fun _ => a) →
          ∀ b d : M, IsMem M b a → IsMem M d a → ∃ c : M,
            IsMem M b c ∧ IsMem M d c ∧ IsMem M c a ∧ φ.Realize (fun _ => c)

/-- Cofinal type recurrence can be turned into a cofinal downward orbit in a
countable elementary extension, here formulated using an elementary embedding. -/
def H3 : Prop :=
  ∀ (M : Type) [Countable M] [globalChoiceLanguage.Structure M] (a : M),
    IsCountableLimitOrdinal M a →
    (∀ (φ : globalChoiceLanguage.Formula (Fin 1)), φ.Realize (fun _ => a) →
      ∀ b d : M, IsMem M b a → IsMem M d a → ∃ c : M,
        IsMem M b c ∧ IsMem M d c ∧ IsMem M c a ∧ φ.Realize (fun _ => c)) →
    ∃ (N : Type) (_ : Countable N) (I : globalChoiceLanguage.Structure N),
      letI := I
      ∃ f : M ↪ₑ[globalChoiceLanguage] N,
        IsCountableLimitOrdinal N (f a) ∧
        ∀ d e : N, IsMem N d (f a) → IsMem N e (f a) →
          ∃ g : N ≃[globalChoiceLanguage] N,
            IsMem N d (g (f a)) ∧ IsMem N e (g (f a)) ∧ IsMem N (g (f a)) (f a)

lemma ordinal_of_mem {M : Type} [globalChoiceLanguage.Structure M] {a b : M}
    (ha : IsVonNeumannOrdinal M a) (hb : IsMem M b a) : IsVonNeumannOrdinal M b :=
  ⟨ha.2 b hb, fun c hc => ha.2 c (ha.1 b c hb hc)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_386467.main := by
  classical
  intro h₁ h₂ h₃
  obtain ⟨I, hmem, htransfer⟩ := h₁
  letI := I
  obtain ⟨M, hM, J, hseed, a, ha, hrec⟩ := h₂ hmem
  letI := hM
  letI := J
  obtain ⟨N, hN, K, f, hα, horbit⟩ := h₃ M a ha hrec
  letI := hN
  letI := K
  let α := f a
  have hlim : IsLimitOrdinal N α := hα.1
  obtain ⟨hz, hex, hproper, hsucc, hbelow, hunion, hsum⟩ :=
    htransfer N (f.elementarilyEquivalent.symm.trans hseed)
  obtain ⟨β, _, hβ⟩ := hsum α hα
  obtain ⟨vα, _, _, hvα, _, _⟩ := hex α hlim.1
  let D := {x : N // IsMem N x α}
  haveI : Nonempty D := by
    obtain ⟨x, hx⟩ := hlim.2.1
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat D
  let G := {g : N ≃[globalChoiceLanguage] N // IsMem N (g α) α}
  have pick (d e : D) : ∃ g : G, IsMem N d.1 (g.1 α) ∧ IsMem N e.1 (g.1 α) := by
    obtain ⟨g, hd, he, hg⟩ := horbit d.1 e.1 d.2 e.2
    exact ⟨⟨g, hg⟩, hd, he⟩
  let step (d e : D) : G := Classical.choose (pick d e)
  have hstep (d e : D) : IsMem N d.1 ((step d e).1 α) ∧ IsMem N e.1 ((step d e).1 α) :=
    Classical.choose_spec (pick d e)
  let seq : ℕ → G := Nat.rec (step (enum 0) (enum 0))
    (fun n g => step ⟨g.1 α, g.2⟩ (enum (n + 1)))
  let j (n : ℕ) := (seq n).1
  have hj (n : ℕ) : IsMem N (j n α) α := (seq n).2
  have hinc (n : ℕ) : IsMem N (j n α) (j (n + 1) α) :=
    (hstep ⟨j n α, hj n⟩ (enum (n + 1))).1
  have hcof (b : N) (hb : IsMem N b α) : ∃ n, IsMem N b (j n α) := by
    obtain ⟨n, hn⟩ := henum ⟨b, hb⟩
    have hval : (enum n).1 = b := congrArg Subtype.val hn
    rw [← hval]
    refine ⟨n, ?_⟩
    cases n with
    | zero => exact (hstep (enum 0) (enum 0)).2
    | succ n => exact (hstep ⟨j n α, hj n⟩ (enum (n + 1))).2
  have hord (n : ℕ) : IsVonNeumannOrdinal N (j n α) := ordinal_of_mem hlim.1 (hj n)
  have hst (n : ℕ) := hex (j n α) (hord n)
  choose v s w hv hs hw using hst
  refine ⟨N, ⟨α⟩, K, hz, j, α, β, α, vα, v, w, hlim, hβ.2.1, hα, hβ, hvα, ?_, ?_⟩
  · intro n
    exact ⟨hj n, hv n, hproper _ _ _ _ (hv n) hvα (hj n), ⟨s n, hs n, hw n⟩,
      hproper _ _ _ _ (hw n) (hw (n + 1))
        (hsucc _ _ _ _ (hord (n + 1)) (hinc n) (hs n) (hs (n + 1)))⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨b, u, hb, hu, hxu⟩ := hunion α vα x hlim hvα hx
      obtain ⟨n, hbn⟩ := hcof b hb
      have hb' : IsMem N b (s n) := (hs n b).2 (Or.inl hbn)
      exact ⟨n, (hproper _ _ _ _ hu (hw n) hb').1 x hxu⟩
    · rintro ⟨n, hx⟩
      exact (hproper _ _ _ _ (hw n) hvα (hbelow _ _ _ hlim (hj n) (hs n))).1 x hx

end OMA.R_mo_386467_R1
