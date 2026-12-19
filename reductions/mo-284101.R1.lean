import OMAStatements.S_mo_284101
import Mathlib

-- Credit: @matteson (the separated-positive-sets implication).
namespace OMA.R_mo_284101_R1
open Set Filter Metric OMA.S_mo_284101

private theorem separated_not_cauchy {X : Type} [MetricSpace X] {F : Filter X}
    {A B : Set X} (hA : IsPositive F A) (hB : IsPositive F B) {r : ℝ} (hr : 0 < r)
    (sep : ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b) : ¬ Cauchy F := by
  intro hc
  obtain ⟨U,hU,small⟩ := (Metric.cauchy_iff.mp hc).2 r hr
  obtain ⟨a,ha,au⟩ := hA U hU
  obtain ⟨b,hb,bu⟩ := hB U hU
  exact (not_lt_of_ge (sep a ha b hb)) (small a au b bu)

private theorem positive_iff {X : Type} (F : Filter X) (A : Set X) :
    IsPositive F A ↔ Aᶜ ∉ F := by
  constructor
  · intro hp hc
    obtain ⟨_,hm,hn⟩ := hp _ hc
    exact hn hm
  · intro hc U hu
    by_contra hn
    apply hc
    exact mem_of_superset hu fun x hx ha => hn ⟨x, ha,hx⟩

/-- If a positive small ball has a positive far exterior, it already gives
the required pair. Otherwise the doubled ball belongs to the filter. -/
private theorem escape_scale {X : Type} [MetricSpace X] (F : Filter X) (ne : NeBot F)
    (nc : ¬ Cauchy F)
    (no : ¬ ∃ A B : Set X, IsPositive F A ∧ IsPositive F B ∧
      ∃ r : ℝ, 0 < r ∧ ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, (ball x r)ᶜ ∈ F := by
  by_contra! small
  apply nc
  refine Metric.cauchy_iff.mpr ⟨ne,?_⟩
  intro ε he
  let r := ε/5
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨x,hx⟩ := small r hr
  have pos := (positive_iff F _).2 hx
  have larg : ball x (2*r) ∈ F := by
    by_contra h
    apply no
    refine ⟨ball x r,(ball x (2*r))ᶜ,pos,(positive_iff F _).2 (by simpa using h),r,hr,?_⟩
    intro a ha b hb
    change dist a x < r at ha
    change ¬ dist b x < 2*r at hb
    linarith [dist_triangle b a x,dist_comm a b]
  refine ⟨_,larg,fun a ha b hb => ?_⟩
  change dist a x < 2*r at ha
  change dist b x < 2*r at hb
  dsimp [r] at ha hb
  linarith [dist_triangle a x b,dist_comm x b]

/-- An escaping filter with a countable basis has a separated sequence
eventually in each filter member. Even and odd terms give two positive sets. -/
private theorem split_countable_basis {X : Type} [MetricSpace X] (F : Filter X)
    [F.IsCountablyGenerated] [NeBot F] {r : ℝ} (hr : 0 < r)
    (esc : ∀ x : X, (ball x r)ᶜ ∈ F) :
    ∃ A B : Set X, IsPositive F A ∧ IsPositive F B ∧
      ∃ t : ℝ, 0 < t ∧ ∀ a ∈ A, ∀ b ∈ B, t ≤ dist a b := by
  classical
  obtain ⟨s,hs⟩ := F.exists_antitone_basis
  have pick (n : ℕ) (v : Fin n → X) :
      ∃ x ∈ s n, ∀ j : Fin n, r ≤ dist x (v j) := by
    have h : (s n ∩ ⋂ j : Fin n, (ball (v j) r)ᶜ) ∈ F :=
      inter_mem (hs.1.mem_of_mem trivial) (Filter.iInter_mem.mpr fun j => esc _)
    obtain ⟨x,hx,hv⟩ := Filter.nonempty_of_mem h
    exact ⟨x,hx,fun j => le_of_not_gt (mem_iInter.mp hv j)⟩
  choose g hg1 hg2 using pick
  let x (n : ℕ) : X := Nat.strongRecOn n (fun j prev => g j (fun i => prev i i.isLt))
  have x_eq (n : ℕ) : x n = g n (fun i : Fin n => x i) := by
    unfold x
    rw [Nat.strongRecOn_eq]
  have early (i j : ℕ) (h : i < j) : r ≤ dist (x j) (x i) := by
    rw [x_eq j]; exact hg2 j _ ⟨i,h⟩
  have pos (k : ℕ) : IsPositive F (range fun n => x (2*n+k)) := by
    intro U hu
    obtain ⟨n,_,sn⟩ := hs.1.mem_iff.mp hu
    have xx : x (2*n+k) ∈ s (2*n+k) := by rw [x_eq]; exact hg1 _ _
    exact ⟨_,⟨n,rfl⟩,sn (hs.2 (show n ≤ 2*n+k by omega) xx)⟩
  refine ⟨_,_,pos 0,pos 1,r,hr,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  by_cases h : 2*j+1 < 2*i+0
  · exact early _ _ h
  · rw [dist_comm]; exact early _ _ (by omega)

/-- Restricting a filter to a positive set is continuous at the level of
Boolean codes: off that set every input bit is replaced by true. -/
private theorem analytic_trace {X : Type} [Countable X] (F : Filter X)
    (hF : IsAnalyticFilter F) (S : Set X) : IsAnalyticFilter (F ⊓ 𝓟 S) := by
  classical
  let : PolishSpace (X → Bool) := { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  let fill (b : X → Bool) (x : X) := if x ∈ S then b x else true
  have cont : Continuous fill := continuous_pi fun x => by
    by_cases h : x ∈ S
    · simpa [fill,h] using (continuous_apply x : Continuous fun b : X → Bool => b x)
    · simpa [fill,h] using (continuous_const : Continuous fun _ : X → Bool => true)
  have ident (b : X → Bool) : representedSet (fill b) = Sᶜ ∪ representedSet b := by
    ext x
    by_cases h : x ∈ S <;> simp [representedSet,fill,h]
  change MeasureTheory.AnalyticSet {b : X → Bool | representedSet b ∈ F ⊓ 𝓟 S}
  convert (show MeasureTheory.AnalyticSet {b : X → Bool | representedSet b ∈ F} from hF).preimage cont using 1
  ext b
  change representedSet b ∈ F ⊓ 𝓟 S ↔ representedSet (fill b) ∈ F
  rw [ident,mem_inf_principal']

/-- A free analytic filter on a countable set has two complementary positive sets. -/
def H1 : Prop := ∀ (X : Type) [Countable X] (F : Filter X), NeBot F →
    IsAnalyticFilter F → (∀ x : X, ({x} : Set X)ᶜ ∈ F) →
    ∃ T : Set X, IsPositive F T ∧ IsPositive F Tᶜ

/-- The remaining metric case escapes all balls at one fixed radius and
assigns no positive mass in the filter sense to any uniformly separated set. -/
def H2 : Prop := ∀ (X : Type) [MetricSpace X] [Countable X] (F : Filter X), NeBot F →
    IsAnalyticFilter F → ¬ F.IsCountablyGenerated →
    (∃ r : ℝ, 0 < r ∧ ∀ x : X, (ball x r)ᶜ ∈ F) →
    (∀ S : Set X, (∃ t : ℝ, 0 < t ∧ S.Pairwise (fun a b => t ≤ dist a b)) → Sᶜ ∈ F) →
    ∃ A B : Set X, IsPositive F A ∧ IsPositive F B ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ A, ∀ b ∈ B, ε ≤ dist a b

theorem main : H1 → H2 → type_of% @OMA.S_mo_284101.main := by
  intro split diffuse X _ _ F ne an
  let : F.NeBot := ne
  refine ⟨?_,?_⟩
  · intro nc
    by_contra no
    obtain ⟨r,hr,esc⟩ := escape_scale F ne nc no
    by_cases cg : F.IsCountablyGenerated
    · let : F.IsCountablyGenerated := cg
      exact no (split_countable_basis F hr esc)
    apply no (diffuse X F ne an cg ⟨r,hr,esc⟩ ?_)
    intro S hS
    by_contra h
    have ps := (positive_iff F S).2 h
    have tne : NeBot (F ⊓ 𝓟 S) := by
      refine Filter.neBot_iff.mpr ?_
      intro bot
      have empty : (∅ : Set X) ∈ F ⊓ 𝓟 S := by rw [bot]; simp
      exact h (by simpa [mem_inf_principal'] using empty)
    have co (x : X) : ({x} : Set X)ᶜ ∈ F ⊓ 𝓟 S := by
      apply mem_inf_of_left
      exact mem_of_superset (esc x) (compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_ball_self hr)))
    obtain ⟨T,pt,pc⟩ := split X (F ⊓ 𝓟 S) tne (analytic_trace F an S) co
    have restrict {D : Set X} (pd : IsPositive (F ⊓ 𝓟 S) D) : IsPositive F (D ∩ S) := by
      intro U hu
      obtain ⟨x,xd,xu,xs⟩ := pd (U ∩ S) (inter_mem_inf hu (mem_principal_self _))
      exact ⟨x,⟨xd,xs⟩,xu⟩
    obtain ⟨t,ht,sep⟩ := hS
    apply no
    refine ⟨_,_,restrict pt,restrict pc,t,ht,?_⟩
    intro a ha b hb
    exact sep ha.2 hb.2 (fun eq => hb.1 (eq ▸ ha.1))
  · rintro ⟨A,B,ha,hb,r,hr,hs⟩
    exact separated_not_cauchy ha hb hr hs

end OMA.R_mo_284101_R1
