-- Credit: @longvvy
import OMAReductions.R_mo_115427_R2
import Mathlib

namespace OMA.P_mo_115427_R2_H2

open Set Filter Metric Topology
open OMA.S_mo_115427

abbrev Lat (n : ℕ) := Fin n → ℤ

noncomputable def latToSpace {n : ℕ} (v : Lat n) : Space n :=
  WithLp.toLp 2 (fun i : Fin n => (v i : ℝ))

@[simp] lemma latToSpace_apply {n : ℕ} (v : Lat n) (i : Fin n) :
    latToSpace v i = (v i : ℝ) := rfl

lemma latToSpace_injective {n : ℕ} : Function.Injective (latToSpace (n := n)) := by
  intro u v h
  funext i
  have hi : (u i : ℝ) = (v i : ℝ) := congrArg (fun x : Space n => x i) h
  exact_mod_cast hi

/-! ### Part 1: Compact connected carrier -/

lemma isPathConnected_of_isOpen_isConnected {n : ℕ} {U : Set (Space n)}
    (hU : IsOpen U) (hc : IsConnected U) : IsPathConnected U := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  refine ⟨x₀, hx₀, ?_⟩
  let S : Set (Space n) := {y ∈ U | JoinedIn U x₀ y}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hyJ⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    refine Filter.mem_of_superset (Metric.ball_mem_nhds y hr) ?_
    intro z hz
    have hzU : z ∈ U := hball hz
    have hseg : JoinedIn U y z := by
      have hconv : Convex ℝ (Metric.ball y r) := convex_ball y r
      have hj : JoinedIn (Metric.ball y r) y z :=
        hconv.isPathConnected ⟨y, Metric.mem_ball_self hr⟩ |>.joinedIn y
          (Metric.mem_ball_self hr) z hz
      exact hj.mono hball
    exact ⟨hzU, hyJ.trans hseg⟩
  have hSc_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hyNS⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    refine Filter.mem_of_superset (Metric.ball_mem_nhds y hr) ?_
    intro z hz
    refine ⟨hball hz, fun ⟨_, hzJ⟩ => hyNS ⟨hyU, ?_⟩⟩
    have hconv : Convex ℝ (Metric.ball y r) := convex_ball y r
    have hj : JoinedIn (Metric.ball y r) z y :=
      (hconv.isPathConnected ⟨y, Metric.mem_ball_self hr⟩).joinedIn z hz y
        (Metric.mem_ball_self hr)
    exact hzJ.trans (hj.mono hball)
  intro y hyU
  by_contra hyNS
  have hcov : U ⊆ S ∪ (U \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hne1 : (U ∩ S).Nonempty := ⟨x₀, hx₀, hx₀, JoinedIn.refl hx₀⟩
  have hne2 : (U ∩ (U \ S)).Nonempty := ⟨y, hyU, hyU, fun h => hyNS h.2⟩
  obtain ⟨z, _, hzS, hzNS⟩ := hc.isPreconnected S (U \ S) hS_open hSc_open hcov hne1 hne2
  exact hzNS.2 hzS

lemma exists_compact_connected_carrier {n : ℕ} {U K : Set (Space n)}
    (hU : IsOpen U) (hc : IsConnected U) (hK : IsCompact K) (hKU : K ⊆ U) (hKne : K.Nonempty) :
    ∃ C₀ : Set (Space n), IsCompact C₀ ∧ IsConnected C₀ ∧ C₀ ⊆ U ∧ K ⊆ interior C₀ := by
  classical
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hball
  have hcov : K ⊆ ⋃ x : K, ball x.1 (r x.1 x.2 / 2) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by have := hr_pos x hx; positivity)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball x.1 (r x.1 x.2 / 2))
    (fun _ => isOpen_ball) hcov
  obtain ⟨x₀, hx₀⟩ := hKne
  have hsne : s.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs hx₀)
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hsne
  have hpath := isPathConnected_of_isOpen_isConnected hU hc
  have hjoin : ∀ i : K, ∃ γ : Path i₀.1 i.1, range γ ⊆ U := by
    intro i
    obtain ⟨γ, hγ⟩ := hpath.joinedIn i₀.1 (hKU i₀.2) i.1 (hKU i.2)
    exact ⟨γ, by rintro _ ⟨t, rfl⟩; exact hγ t⟩
  choose γ hγ using hjoin
  let C₀ : Set (Space n) :=
    (⋃ i ∈ s, closedBall i.1 (r i.1 i.2)) ∪ (⋃ i ∈ s, range (γ i))
  refine ⟨C₀, ?_, ?_, ?_, ?_⟩
  · refine IsCompact.union ?_ ?_
    · exact s.isCompact_biUnion fun i _ => isCompact_closedBall i.1 (r i.1 i.2)
    · exact s.isCompact_biUnion fun i _ => isCompact_range (γ i).continuous
  · refine ⟨⟨i₀.1, Or.inl (mem_biUnion hi₀ (mem_closedBall_self (hr_pos i₀.1 i₀.2).le))⟩, ?_⟩
    -- Every piece contains i₀.1 or meets range (γ i) which contains i₀.1 and i.1
    have hbase : i₀.1 ∈ C₀ :=
      Or.inl (mem_biUnion hi₀ (mem_closedBall_self (hr_pos i₀.1 i₀.2).le))
    have hpiece : ∀ i ∈ s,
        IsPreconnected (closedBall i.1 (r i.1 i.2) ∪ range (γ i)) ∧
        i₀.1 ∈ closedBall i.1 (r i.1 i.2) ∪ range (γ i) := by
      intro i _
      have hc1 : IsPreconnected (closedBall i.1 (r i.1 i.2)) :=
        (convex_closedBall i.1 (r i.1 i.2)).isPreconnected
      have hc2 : IsPreconnected (range (γ i)) :=
        isPreconnected_range (γ i).continuous
      have hmeet : (closedBall i.1 (r i.1 i.2) ∩ range (γ i)).Nonempty :=
        ⟨i.1, mem_closedBall_self (hr_pos i.1 i.2).le, ⟨1, (γ i).target⟩⟩
      exact ⟨hc1.union' hmeet hc2, Or.inr ⟨0, (γ i).source⟩⟩
    have hC₀eq : C₀ = ⋃₀ ((fun i : K => closedBall i.1 (r i.1 i.2) ∪ range (γ i)) '' (s : Set K)) := by
      ext y
      simp only [C₀, mem_union, mem_iUnion, mem_sUnion, mem_image, Finset.mem_coe, exists_prop]
      constructor
      · rintro (⟨i, hi, hy⟩ | ⟨i, hi, hy⟩)
        · exact ⟨_, ⟨i, hi, rfl⟩, Or.inl hy⟩
        · exact ⟨_, ⟨i, hi, rfl⟩, Or.inr hy⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hy | hy⟩
        · exact Or.inl ⟨i, hi, hy⟩
        · exact Or.inr ⟨i, hi, hy⟩
    rw [hC₀eq]
    refine isPreconnected_sUnion i₀.1 _ ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩; exact (hpiece i hi).2
    · rintro _ ⟨i, hi, rfl⟩; exact (hpiece i hi).1
  · refine union_subset ?_ ?_
    · exact iUnion₂_subset fun i _ => hr_sub i.1 i.2
    · exact iUnion₂_subset fun i _ => hγ i
  · have hopen : IsOpen (⋃ i ∈ s, ball i.1 (r i.1 i.2 / 2)) :=
      isOpen_biUnion fun _ _ => isOpen_ball
    have hsub : (⋃ i ∈ s, ball i.1 (r i.1 i.2 / 2)) ⊆ C₀ :=
      iUnion₂_subset fun i hi => by
        intro y hy
        have h1 : dist y i.1 ≤ r i.1 i.2 := by
          have := Metric.mem_ball.mp hy
          have := hr_pos i.1 i.2
          linarith
        exact Or.inl (mem_biUnion hi (Metric.mem_closedBall.mpr h1))
    exact hs.trans (interior_maximal hsub hopen)

/-! ### Part 2: Kuhn (Freudenthal) triangulation of `ℝⁿ` -/

/-- Closed-form continuous Kuhn barycentric coordinate of lattice vertex `v` at point `x`. -/
noncomputable def phi {n : ℕ} [NeZero n] (v : Lat n) (x : Space n) : ℝ :=
  max 0 (min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (v i : ℝ))) -
         max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (v i : ℝ))))

lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
        funext x; exact Finset.inf'_insert ht (fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
        funext x; exact Finset.sup'_insert ht (fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

lemma continuous_phi {n : ℕ} [NeZero n] (v : Lat n) : Continuous (phi v) := by
  unfold phi
  have hcoord : ∀ i : Fin n, Continuous (fun x : Space n => x i - (v i : ℝ)) := fun i =>
    (EuclideanSpace.proj i).continuous.sub continuous_const
  have hinf : Continuous (fun x : Space n =>
      Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (v i : ℝ))) :=
    continuous_finset_inf' Finset.univ Finset.univ_nonempty _ (fun i _ => hcoord i)
  have hsup : Continuous (fun x : Space n =>
      Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (v i : ℝ))) :=
    continuous_finset_sup' Finset.univ Finset.univ_nonempty _ (fun i _ => hcoord i)
  exact continuous_const.max
    ((continuous_const.min (continuous_const.add hinf)).sub (continuous_const.max hsup))

lemma phi_nonneg {n : ℕ} [NeZero n] (v : Lat n) (x : Space n) : 0 ≤ phi v x :=
  le_max_left 0 _

/-- The `k`-th vertex (`k : Fin (n + 1)`) of the Kuhn simplex `(c, π)`. -/
def kuhnVert {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Lat n :=
  fun i => c i + if (π.symm i).val < k.val then 1 else 0

/-- The vertex set (`Finset`) of the Kuhn simplex `(c, π)`. -/
def kuhnSet {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Finset (Lat n) :=
  Finset.univ.image (kuhnVert c π)

lemma kuhnVert_injective {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    Function.Injective (kuhnVert c π) := by
  have haux : ∀ k₁ k₂ : Fin (n + 1), k₁.val < k₂.val → kuhnVert c π k₁ ≠ kuhnVert c π k₂ := by
    intro k₁ k₂ hlt h
    have hk1 : k₁.val < n := by omega
    have hi := congrFun h (π ⟨k₁.val, hk1⟩)
    simp only [kuhnVert, Equiv.symm_apply_apply] at hi
    rw [if_neg (lt_irrefl _), if_pos hlt] at hi
    omega
  intro k₁ k₂ h
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · exact absurd h (haux k₁ k₂ hlt)
  · exact Fin.ext heq
  · exact absurd h.symm (haux k₂ k₁ hgt)

lemma card_kuhnSet {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    (kuhnSet c π).card = n + 1 := by
  rw [kuhnSet, Finset.card_image_of_injective _ (kuhnVert_injective c π), Finset.card_fin]

/-- The closed Kuhn `n`-simplex `(c, π)` defined by linear inequalities. -/
def kuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Set (Space n) :=
  {x | (∀ i : Fin n, (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1) ∧
       (∀ a b : Fin n, a ≤ b → x (π b) - (c (π b) : ℝ) ≤ x (π a) - (c (π a) : ℝ))}

lemma isClosed_kuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    IsClosed (kuhnSimp c π) := by
  have h1 : IsClosed {x : Space n | ∀ i : Fin n, (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (EuclideanSpace.proj i).continuous
    · exact isClosed_le (EuclideanSpace.proj i).continuous continuous_const
  have h2 : IsClosed {x : Space n | ∀ a b : Fin n, a ≤ b →
      x (π b) - (c (π b) : ℝ) ≤ x (π a) - (c (π a) : ℝ)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact isClosed_le ((EuclideanSpace.proj (π b)).continuous.sub continuous_const)
      ((EuclideanSpace.proj (π a)).continuous.sub continuous_const)
  exact h1.inter h2

lemma convex_kuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    Convex ℝ (kuhnSimp c π) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun j₁ j₂ hle => ?_⟩
  · obtain ⟨hxi1, hxi2⟩ := hx.1 i
    obtain ⟨hyi1, hyi2⟩ := hy.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hxi1 ha
      have h2 := mul_le_mul_of_nonneg_left hyi1 hb
      have h3 : a * (c i : ℝ) + b * (c i : ℝ) = (c i : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hxi2 ha
      have h2 := mul_le_mul_of_nonneg_left hyi2 hb
      have h3 : a * ((c i : ℝ) + 1) + b * ((c i : ℝ) + 1) = (c i : ℝ) + 1 := by
        rw [← add_mul, hab, one_mul]
      linarith
  · have hxj := hx.2 j₁ j₂ hle; have hyj := hy.2 j₁ j₂ hle
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hxj ha
    have h2 := mul_le_mul_of_nonneg_left hyj hb
    have h3 : a * (c (π j₁) : ℝ) + b * (c (π j₁) : ℝ) = (c (π j₁) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    have h4 : a * (c (π j₂) : ℝ) + b * (c (π j₂) : ℝ) = (c (π j₂) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    linarith

lemma latToSpace_kuhnVert_mem {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    latToSpace (kuhnVert c π k) ∈ kuhnSimp c π := by
  refine ⟨fun i => ?_, fun a b hle => ?_⟩
  · simp only [latToSpace_apply, kuhnVert]
    split_ifs <;> push_cast <;> constructor <;> linarith
  · simp only [latToSpace_apply, kuhnVert, Equiv.symm_apply_apply]
    have hab : a.val ≤ b.val := hle
    split_ifs with h1 h2 h2 <;> push_cast <;> linarith

lemma latToSpace_mem_kuhnSimp_of_mem {n : ℕ} {c : Lat n} {π : Equiv.Perm (Fin n)} {v : Lat n}
    (hv : v ∈ kuhnSet c π) : latToSpace v ∈ kuhnSimp c π := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  exact latToSpace_kuhnVert_mem c π k

/-- Exact formula for `phi` at each vertex of a Kuhn simplex containing `x`. -/
lemma phi_kuhnVert_eq {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) (k : Fin (n + 1)) :
    phi (kuhnVert c π k) x =
      (if hk : 0 < k.val then x (π ⟨k.val - 1, by omega⟩) - (c (π ⟨k.val - 1, by omega⟩) : ℝ) else 1) -
      (if hk : k.val < n then x (π ⟨k.val, hk⟩) - (c (π ⟨k.val, hk⟩) : ℝ) else 0) := by
  let f : Fin n → ℝ := fun j => x (π j) - (c (π j) : ℝ)
  have hf_bounds : ∀ j : Fin n, 0 ≤ f j ∧ f j ≤ 1 := fun j => by
    have := hx.1 (π j); dsimp [f]; constructor <;> linarith
  have hf_anti : ∀ a b : Fin n, a ≤ b → f b ≤ f a := fun a b h => hx.2 a b h
  have hdiff : ∀ i : Fin n,
      x i - ((kuhnVert c π k i : ℤ) : ℝ) =
        f (π.symm i) - (if (π.symm i).val < k.val then (1 : ℝ) else 0) := by
    intro i
    simp only [f, Equiv.apply_symm_apply, kuhnVert]
    split_ifs <;> push_cast <;> ring
  have hinf_eq :
      min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ))) =
      (if hk : 0 < k.val then f ⟨k.val - 1, by omega⟩ else 1) := by
    split_ifs with hk
    · have hle_inf : f ⟨k.val - 1, by omega⟩ ≤
          1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ)) := by
        rw [← sub_le_iff_le_add', Finset.le_inf'_iff]
        intro i _
        rw [hdiff i]
        by_cases hi : (π.symm i).val < k.val
        · rw [if_pos hi]
          have : (π.symm i) ≤ ⟨k.val - 1, by omega⟩ := by
            change (π.symm i).val ≤ k.val - 1; omega
          linarith [hf_anti _ _ this]
        · rw [if_neg hi]
          linarith [(hf_bounds (π.symm i)).1, (hf_bounds ⟨k.val - 1, by omega⟩).2]
      have hge_inf : 1 + Finset.univ.inf' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) ≤ f ⟨k.val - 1, by omega⟩ := by
        have hmem := Finset.inf'_le (fun i => x i - (kuhnVert c π k i : ℝ))
          (Finset.mem_univ (π ⟨k.val - 1, by omega⟩))
        rw [hdiff, Equiv.symm_apply_apply] at hmem
        have hlt_k : (⟨k.val - 1, by omega⟩ : Fin n).val < k.val := by
          change k.val - 1 < k.val; omega
        rw [if_pos hlt_k] at hmem
        linarith
      have h1 : f ⟨k.val - 1, by omega⟩ ≤ 1 := (hf_bounds _).2
      have heq : 1 + Finset.univ.inf' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) = f ⟨k.val - 1, by omega⟩ :=
        le_antisymm hge_inf hle_inf
      rw [heq, min_eq_right h1]
    · have hge1 : 1 ≤ 1 + Finset.univ.inf' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) := by
        have h0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
            (fun i => x i - (kuhnVert c π k i : ℝ)) := by
          rw [Finset.le_inf'_iff]
          intro i _
          rw [hdiff i, if_neg (by omega)]
          linarith [(hf_bounds (π.symm i)).1]
        linarith
      exact min_eq_left hge1
  have hsup_eq :
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ))) =
      (if hk : k.val < n then f ⟨k.val, hk⟩ else 0) := by
    split_ifs with hk
    · have hge_sup : Finset.univ.sup' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) ≤ f ⟨k.val, hk⟩ := by
        rw [Finset.sup'_le_iff]
        intro i _
        rw [hdiff i]
        by_cases hi : (π.symm i).val < k.val
        · rw [if_pos hi]
          linarith [(hf_bounds (π.symm i)).2, (hf_bounds ⟨k.val, hk⟩).1]
        · rw [if_neg hi]
          have : (⟨k.val, hk⟩ : Fin n) ≤ π.symm i := by
            change k.val ≤ (π.symm i).val; omega
          linarith [hf_anti _ _ this]
      have hle_sup : f ⟨k.val, hk⟩ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ)) := by
        have hmem := Finset.le_sup' (fun i => x i - (kuhnVert c π k i : ℝ))
          (Finset.mem_univ (π ⟨k.val, hk⟩))
        rw [hdiff, Equiv.symm_apply_apply, if_neg (lt_irrefl _)] at hmem
        linarith
      have h0 : 0 ≤ f ⟨k.val, hk⟩ := (hf_bounds _).1
      have heq : Finset.univ.sup' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) = f ⟨k.val, hk⟩ :=
        le_antisymm hge_sup hle_sup
      rw [heq, max_eq_right h0]
    · have hle0 : Finset.univ.sup' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) ≤ 0 := by
        rw [Finset.sup'_le_iff]
        intro i _
        rw [hdiff i, if_pos (by have := (π.symm i).isLt; omega)]
        linarith [(hf_bounds (π.symm i)).2]
      exact max_eq_left hle0
  unfold phi
  rw [hinf_eq, hsup_eq]
  apply max_eq_right
  split_ifs with h1 h2 h2
  · have : (⟨k.val - 1, by omega⟩ : Fin n) ≤ ⟨k.val, h2⟩ := Fin.mk_le_mk.mpr (by omega)
    linarith [hf_anti _ _ this]
  · linarith [(hf_bounds ⟨k.val - 1, by omega⟩).1]
  · linarith [(hf_bounds ⟨k.val, h2⟩).2]
  · linarith

/-- Every vertex outside a Kuhn simplex containing `x` has `phi v x = 0`. -/
lemma phi_eq_zero_of_notMem_kuhnSet {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)}
    {x : Space n} (hx : x ∈ kuhnSimp c π) {v : Lat n} (hv : v ∉ kuhnSet c π) :
    phi v x = 0 := by
  unfold phi
  apply max_eq_left
  rw [sub_nonpos]
  by_cases hbox : ∀ i : Fin n, v i = c i ∨ v i = c i + 1
  · -- Then S = {j | v (π j) = c (π j) + 1} is NOT an initial segment of Fin n,
    -- so there exist j₁ < j₂ with j₁ ∉ S and j₂ ∈ S.
    have hex : ∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ v (π j₁) = c (π j₁) ∧ v (π j₂) = c (π j₂) + 1 := by
      by_contra hall
      push Not at hall
      -- Let k be the number of j with v (π j) = c (π j) + 1; then v = kuhnVert c π k!
      let S : Finset (Fin n) := Finset.univ.filter (fun j => v (π j) = c (π j) + 1)
      have hinit : ∀ j₁ j₂ : Fin n, j₁ < j₂ → j₂ ∈ S → j₁ ∈ S := by
        intro j₁ j₂ hlt hj₂
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂ ⊢
        rcases hbox (π j₁) with h | h
        · exact absurd hj₂ (hall j₁ j₂ hlt h)
        · exact h
      have hlt_iff : ∀ j : Fin n, j ∈ S ↔ j.val < S.card := by
        intro j
        constructor
        · intro hj
          have hsub : Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val) ⊆ S := by
            intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            rcases eq_or_lt_of_le hj' with heq | hlt
            · exact (Fin.ext heq) ▸ hj
            · exact hinit j' j hlt hj
          have hcard : (Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val)).card = j.val + 1 := by
            have heq : Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val) =
                (Finset.range (j.val + 1)).attach.image
                  (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
              ext j'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro h; exact ⟨j'.val, by omega, Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩; simp; omega
            rw [heq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
          have := Finset.card_le_card hsub
          omega
        · intro hj
          by_contra hnj
          have hsub : S ⊆ Finset.univ.filter (fun j' : Fin n => j'.val < j.val) := by
            intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
            · exact hnj ((Fin.ext heq) ▸ hj')
            · exact hnj (hinit j j' hlt hj')
          have hcard : (Finset.univ.filter (fun j' : Fin n => j'.val < j.val)).card = j.val := by
            have heq : Finset.univ.filter (fun j' : Fin n => j'.val < j.val) =
                (Finset.range j.val).attach.image
                  (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
              ext j'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro h; exact ⟨j'.val, h, Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩; exact ha
            rw [heq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
          have := Finset.card_le_card hsub
          omega
      have hScard : S.card < n + 1 := by
        have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
      apply hv
      rw [kuhnSet, Finset.mem_image]
      refine ⟨⟨S.card, hScard⟩, Finset.mem_univ _, ?_⟩
      funext i
      simp only [kuhnVert]
      by_cases hi : (π.symm i).val < S.card
      · rw [if_pos hi]
        have hm := (hlt_iff (π.symm i)).mpr hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hm
        exact hm.symm
      · rw [if_neg hi, add_zero]
        have hnm : π.symm i ∉ S := fun h => hi ((hlt_iff _).mp h)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hnm
        rcases hbox i with h | h
        · exact h.symm
        · exact absurd h hnm
    obtain ⟨j₁, j₂, hlt, hj₁, hj₂⟩ := hex
    have h1 := Finset.inf'_le (fun i => x i - (v i : ℝ)) (Finset.mem_univ (π j₂))
    have h2 := Finset.le_sup' (fun i => x i - (v i : ℝ)) (Finset.mem_univ (π j₁))
    have hmono := hx.2 j₁ j₂ hlt.le
    rw [hj₂] at h1; rw [hj₁] at h2
    push_cast at h1
    have hle : 1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (v i : ℝ)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (v i : ℝ)) := by linarith
    exact (min_le_right _ _).trans (hle.trans (le_max_right _ _))
  · push Not at hbox
    obtain ⟨i, h1, h2⟩ := hbox
    have hxi := hx.1 i
    by_cases hlt : v i < c i
    · have hle : (v i : ℝ) + 1 ≤ (c i : ℝ) := by exact_mod_cast (show v i + 1 ≤ c i by omega)
      have hsup := Finset.le_sup' (fun j => x j - (v j : ℝ)) (Finset.mem_univ i)
      exact (min_le_left _ _).trans ((show (1 : ℝ) ≤ x i - (v i : ℝ) by linarith).trans
        (hsup.trans (le_max_right _ _)))
    · have hge : (c i : ℝ) + 2 ≤ (v i : ℝ) := by exact_mod_cast (show c i + 2 ≤ v i by omega)
      have hinf := Finset.inf'_le (fun j => x j - (v j : ℝ)) (Finset.mem_univ i)
      exact (min_le_right _ _).trans
        ((show 1 + Finset.univ.inf' Finset.univ_nonempty (fun j => x j - (v j : ℝ)) ≤ 0 by
          linarith).trans (le_max_left _ _))

lemma sum_phi_kuhnVert_le {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) (m : ℕ) (hm : m ≤ n) :
    ∑ k : Fin (n + 1) with k.val ≤ m, phi (kuhnVert c π k) x =
      1 - (if hm' : m < n then x (π ⟨m, hm'⟩) - (c (π ⟨m, hm'⟩) : ℝ) else 0) := by
  induction m with
  | zero =>
    have hfilt : (Finset.univ.filter fun k : Fin (n + 1) => k.val ≤ 0) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h), fun h => by subst h; simp⟩
    rw [hfilt, Finset.sum_singleton, phi_kuhnVert_eq hx 0]
    have h0 : (0 : Fin (n + 1)).val = 0 := rfl
    simp only [h0, lt_irrefl, ↓reduceDIte]
  | succ m ih =>
    have hfilt : (Finset.univ.filter fun k : Fin (n + 1) => k.val ≤ m + 1) =
        insert ⟨m + 1, by omega⟩ (Finset.univ.filter fun k : Fin (n + 1) => k.val ≤ m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m + 1, by omega⟩ : Fin (n + 1)) ∉
        Finset.univ.filter (fun k : Fin (n + 1) => k.val ≤ m) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih (by omega), phi_kuhnVert_eq hx ⟨m + 1, by omega⟩]
    have hmlt : m < n := by omega
    simp only [hmlt, Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte]
    ring

lemma sum_phi_kuhnSet {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) :
    ∑ v ∈ kuhnSet c π, phi v x = 1 := by
  rw [kuhnSet, Finset.sum_image (fun a _ b _ h => kuhnVert_injective c π h)]
  have hall : (Finset.univ : Finset (Fin (n + 1))) =
      Finset.univ.filter (fun k : Fin (n + 1) => k.val ≤ n) := by
    ext k; simp [Nat.le_of_lt_succ k.isLt]
  rw [hall, sum_phi_kuhnVert_le hx n le_rfl]
  simp

lemma sum_phi_smul_kuhnSet {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) :
    ∑ v ∈ kuhnSet c π, phi v x • latToSpace v = x := by
  ext i
  rw [kuhnSet, Finset.sum_image (fun a _ b _ h => kuhnVert_injective c π h)]
  have heval : (∑ k : Fin (n + 1), phi (kuhnVert c π k) x • latToSpace (kuhnVert c π k)) i =
      ∑ k : Fin (n + 1), phi (kuhnVert c π k) x * (kuhnVert c π k i : ℝ) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      latToSpace_apply]
  rw [heval]
  let j₀ := π.symm i
  have hsplit : ∀ k : Fin (n + 1),
      phi (kuhnVert c π k) x * (kuhnVert c π k i : ℝ) =
        phi (kuhnVert c π k) x * (c i : ℝ) +
        (if j₀.val < k.val then phi (kuhnVert c π k) x else 0) := by
    intro k
    simp only [kuhnVert, j₀]
    split_ifs <;> push_cast <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum1 : ∑ k : Fin (n + 1), phi (kuhnVert c π k) x = 1 := by
    have := sum_phi_kuhnSet hx
    rwa [kuhnSet, Finset.sum_image (fun a _ b _ h => kuhnVert_injective c π h)] at this
  rw [hsum1, one_mul]
  have hpart :
      ∑ k : Fin (n + 1), phi (kuhnVert c π k) x =
      (∑ k : Fin (n + 1) with k.val ≤ j₀.val, phi (kuhnVert c π k) x) +
      (∑ k : Fin (n + 1) with j₀.val < k.val, phi (kuhnVert c π k) x) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
  have hle_m := sum_phi_kuhnVert_le hx j₀.val j₀.isLt.le
  rw [dif_pos j₀.isLt] at hle_m
  have htail : ∑ k : Fin (n + 1) with j₀.val < k.val, phi (kuhnVert c π k) x =
      x (π ⟨j₀.val, j₀.isLt⟩) - (c (π ⟨j₀.val, j₀.isLt⟩) : ℝ) := by linarith
  rw [← Finset.sum_filter, htail]
  have heq : π ⟨j₀.val, j₀.isLt⟩ = i := by simp [j₀]
  rw [heq]
  ring

/-- Every point `x : Space n` belongs to at least one Kuhn simplex `(c, π)` with `c i = ⌊x i⌋`. -/
lemma exists_kuhnSimp_mem {n : ℕ} (x : Space n) :
    ∃ (c : Lat n) (π : Equiv.Perm (Fin n)), x ∈ kuhnSimp c π := by
  let c : Lat n := fun i => ⌊x i⌋
  let f : Fin n → ℝ := fun i => -(x i - (c i : ℝ))
  let π : Equiv.Perm (Fin n) := Tuple.sort f
  refine ⟨c, π, fun i => ?_, fun a b hle => ?_⟩
  · exact ⟨Int.floor_le (x i), (Int.lt_floor_add_one (x i)).le⟩
  · have hmono := Tuple.monotone_sort f hle
    simp only [Function.comp_apply, f, neg_le_neg_iff] at hmono
    exact hmono

/-- Every point in a cube `[-N, N]^n` (with `1 ≤ N`) belongs to a Kuhn simplex inside `[-N, N]^n`. -/
lemma exists_kuhnSimp_mem_cube {n : ℕ} (N : ℕ) (hN : 1 ≤ N) {x : Space n}
    (hx : ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)) :
    ∃ (c : Lat n) (π : Equiv.Perm (Fin n)),
      (∀ i : Fin n, -(N : ℤ) ≤ c i ∧ c i < (N : ℤ)) ∧ x ∈ kuhnSimp c π := by
  let c : Lat n := fun i => if x i = (N : ℝ) then (N : ℤ) - 1 else ⌊x i⌋
  let f : Fin n → ℝ := fun i => -(x i - (c i : ℝ))
  let π : Equiv.Perm (Fin n) := Tuple.sort f
  refine ⟨c, π, fun i => ?_, fun i => ?_, fun a b hle => ?_⟩
  · dsimp [c]
    split_ifs with h
    · omega
    · have h1 : -(N : ℤ) ≤ ⌊x i⌋ := Int.le_floor.mpr (by exact_mod_cast (hx i).1)
      have h2 : ⌊x i⌋ < (N : ℤ) := by
        have hlt : x i < (N : ℝ) := lt_of_le_of_ne (hx i).2 h
        exact Int.floor_lt.mpr (by exact_mod_cast hlt)
      exact ⟨h1, h2⟩
  · dsimp [c]
    split_ifs with h
    · rw [h]; push_cast; constructor <;> linarith
    · exact ⟨Int.floor_le (x i), (Int.lt_floor_add_one (x i)).le⟩
  · have hmono := Tuple.monotone_sort f hle
    simp only [Function.comp_apply, f, neg_le_neg_iff] at hmono
    exact hmono


/-- Standard probability simplex `Δ(V)`. -/
def Delta (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {lam | (∀ v, 0 ≤ lam v) ∧ ∑ v, lam v = 1}

/-- Positive support of a vector `lam : V → ℝ`. -/
noncomputable def bSupp {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => 0 < lam v)

/-- Closed geometric simplex `|τ|` inside `Δ(V)`. -/
def geomSimp {V : Type*} [Fintype V] (τ : Finset V) : Set (V → ℝ) :=
  {lam ∈ Delta V | ∀ v, v ∉ τ → lam v = 0}

/-- Boundary `∂|τ|` of a geometric simplex `|τ|`. -/
def geomBdry {V : Type*} [Fintype V] (τ : Finset V) : Set (V → ℝ) :=
  {lam ∈ geomSimp τ | ∃ v ∈ τ, lam v = 0}

lemma isClosed_Delta {V : Type*} [Fintype V] : IsClosed (Delta V) := by
  have h1 : IsClosed {lam : V → ℝ | ∀ v, 0 ≤ lam v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have h2 : IsClosed {lam : V → ℝ | ∑ v, lam v = 1} :=
    isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  exact h1.inter h2

lemma isClosed_geomSimp {V : Type*} [Fintype V] (τ : Finset V) : IsClosed (geomSimp τ) := by
  have h2 : IsClosed {lam : V → ℝ | ∀ v, v ∉ τ → lam v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const
  exact isClosed_Delta.inter h2

lemma mem_geomSimp_iff_bSupp {V : Type*} [Fintype V] [DecidableEq V] {τ : Finset V}
    {lam : V → ℝ} (hlam : lam ∈ Delta V) :
    lam ∈ geomSimp τ ↔ bSupp lam ⊆ τ := by
  constructor
  · intro ⟨_, h0⟩ v hv
    by_contra hnt
    have hpos := (Finset.mem_filter.mp hv).2
    linarith [h0 v hnt]
  · intro hsub
    refine ⟨hlam, fun v hnt => ?_⟩
    have hle : lam v ≤ 0 := by
      by_contra hgt
      exact hnt (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩))
    exact le_antisymm hle (hlam.1 v)

lemma sum_over_geomSimp {V : Type*} [Fintype V] [DecidableEq V] {τ : Finset V}
    {lam : V → ℝ} (hlam : lam ∈ geomSimp τ) :
    ∑ v ∈ τ, lam v = 1 := by
  rw [← hlam.1.2]
  exact Finset.sum_subset (Finset.subset_univ τ) (fun v _ hv => hlam.2 v hv)


abbrev KuhnIdx (n : ℕ) := Lat n × Equiv.Perm (Fin n)

lemma kuhnVert_zero {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    kuhnVert c π 0 = c := by
  funext i; simp [kuhnVert]

lemma kuhnVert_ge_base {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (i : Fin n) :
    c i ≤ kuhnVert c π k i := by
  simp only [kuhnVert]; split_ifs <;> omega

lemma kuhnVert_height {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    ∑ i : Fin n, (kuhnVert c π k i - c i) = (k.val : ℤ) := by
  have h1 : ∀ i : Fin n, kuhnVert c π k i - c i = if (π.symm i).val < k.val then 1 else 0 := by
    intro i; simp [kuhnVert]
  simp_rw [h1]
  rw [← Equiv.sum_comp π]
  simp only [Equiv.symm_apply_apply, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun j : Fin n => j.val < k.val)).card = k.val := by
    have heq : Finset.univ.filter (fun j : Fin n => j.val < k.val) =
        (Finset.range k.val).attach.image
          (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨j.val, h, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ => by subst h; exact ha⟩
    rw [heq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  rw [hcard]

lemma kuhnVert_eq_of_height {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) {v : Lat n}
    (hv : v ∈ kuhnSet c π) (k : Fin (n + 1)) (hh : ∑ i : Fin n, (v i - c i) = (k.val : ℤ)) :
    v = kuhnVert c π k := by
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
  have hm := kuhnVert_height c π m
  have heq : m = k := Fin.ext (by omega)
  rw [heq]

lemma kuhnSet_injective {n : ℕ} {c₁ c₂ : Lat n} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : kuhnSet c₁ π₁ = kuhnSet c₂ π₂) : c₁ = c₂ ∧ π₁ = π₂ := by
  have hc : c₁ = c₂ := by
    funext i
    have h1 : c₁ ∈ kuhnSet c₂ π₂ := h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₁ π₁⟩
    have h2 : c₂ ∈ kuhnSet c₁ π₁ := h.symm ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₂ π₂⟩
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp h1
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp h2
    have le1 : c₂ i ≤ c₁ i := hk₂ ▸ kuhnVert_ge_base c₂ π₂ k₂ i
    have le2 : c₁ i ≤ c₂ i := hk₁ ▸ kuhnVert_ge_base c₁ π₁ k₁ i
    omega
  subst hc
  refine ⟨rfl, ?_⟩
  have hveq : ∀ k : Fin (n + 1), kuhnVert c₁ π₁ k = kuhnVert c₁ π₂ k := fun k => by
    have hm : kuhnVert c₁ π₁ k ∈ kuhnSet c₁ π₂ :=
      h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    exact kuhnVert_eq_of_height c₁ π₂ hm k (kuhnVert_height c₁ π₁ k)
  ext j
  by_contra hne
  have h1 := congrFun (hveq ⟨j.val, by omega⟩) (π₁ j)
  have h2 := congrFun (hveq ⟨j.val + 1, by omega⟩) (π₁ j)
  simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero,
    Nat.lt_succ_self] at h1 h2
  have hlt1 : ¬ (π₂.symm (π₁ j)).val < j.val := by
    intro hl; rw [if_pos hl] at h1; omega
  have hlt2 : (π₂.symm (π₁ j)).val < j.val + 1 := by
    by_contra hl; rw [if_neg hl] at h2; omega
  have heq : π₂.symm (π₁ j) = j := Fin.ext (by omega)
  have heq' : π₁ j = π₂ j := by simpa using congrArg π₂ heq
  exact hne (congrArg Fin.val heq')

/-! ### Explicit facet-neighbor moves -/

def cycleLeft {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun j := ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv j := by
    apply Fin.ext
    change ((j.val + 1) % n + n - 1) % n = j.val
    by_cases h : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show j.val + 1 + n - 1 = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj : j.val + 1 = n := by omega
      rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv j := by
    apply Fin.ext
    change ((j.val + n - 1) % n + 1) % n = j.val
    by_cases h : j.val = 0
    · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h, zero_add, hmod, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hmod : (j.val + n - 1) % n = j.val - 1 := by
        rw [show j.val + n - 1 = (j.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]

def eVec {n : ℕ} (i : Fin n) : Lat n := fun j => if j = i then 1 else 0

/-- The unique facet-adjacent Kuhn simplex obtained by flipping vertex `k` of `(c, π)`. -/
def adjMove {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) : KuhnIdx n :=
  if hk0 : k.val = 0 then
    (fun i => σ.1 i + eVec (σ.2 ⟨0, hn⟩) i, σ.2 * cycleLeft hn)
  else if hkn : k.val = n then
    (fun i => σ.1 i - eVec (σ.2 ⟨n - 1, by omega⟩) i, σ.2 * (cycleLeft hn).symm)
  else
    (σ.1, σ.2 * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩)

/-- The facet index of the opposite vertex in `adjMove hn σ k`. -/
def adjOpp {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) :=
  if k.val = 0 then ⟨n, Nat.lt_succ_self n⟩
  else if k.val = n then ⟨0, Nat.succ_pos n⟩
  else k

lemma kuhnVert_adjMove_zero {n : ℕ} (hn : 0 < n) (c : Lat n) (π : Equiv.Perm (Fin n))
    (m : Fin n) :
    kuhnVert (fun i => c i + eVec (π ⟨0, hn⟩) i) (π * cycleLeft hn) ⟨m.val, by omega⟩ =
      kuhnVert c π ⟨m.val + 1, by omega⟩ := by
  funext i
  simp only [kuhnVert, eVec, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  change c i + (if i = π ⟨0, hn⟩ then 1 else 0) +
      (if ((cycleLeft hn).symm (π.symm i)).val < m.val then 1 else 0) =
    c i + (if (π.symm i).val < m.val + 1 then 1 else 0)
  by_cases hi : i = π ⟨0, hn⟩
  · subst hi
    simp only [↓reduceIte, Equiv.symm_apply_apply]
    have hcl : ((cycleLeft hn).symm ⟨0, hn⟩).val = n - 1 := by
      change (0 + n - 1) % n = n - 1
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hcl, if_neg (by omega), if_pos (by simp)]
    omega
  · rw [if_neg hi, add_zero]
    have hpos : 0 < (π.symm i).val := by
      by_contra h0
      have hz : π.symm i = ⟨0, hn⟩ := Fin.ext (by change (π.symm i).val = 0; omega)
      exact hi (by simpa using congrArg π hz)
    have hcl : ((cycleLeft hn).symm (π.symm i)).val = (π.symm i).val - 1 := by
      change ((π.symm i).val + n - 1) % n = (π.symm i).val - 1
      rw [show (π.symm i).val + n - 1 = ((π.symm i).val - 1) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hcl]
    have hiff : (π.symm i).val - 1 < m.val ↔ (π.symm i).val < m.val + 1 := by omega
    by_cases h : (π.symm i).val < m.val + 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

lemma kuhnVert_adjMove_last {n : ℕ} (hn : 0 < n) (c : Lat n) (π : Equiv.Perm (Fin n))
    (m : Fin n) :
    kuhnVert (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i) (π * (cycleLeft hn).symm)
        ⟨m.val + 1, by omega⟩ =
      kuhnVert c π ⟨m.val, by omega⟩ := by
  let c' : Lat n := fun i => c i - eVec (π ⟨n - 1, by omega⟩) i
  let π' : Equiv.Perm (Fin n) := π * (cycleLeft hn).symm
  have h1 : π' * cycleLeft hn = π := by
    ext x; simp [π', Equiv.Perm.coe_mul]
  have h2 : π' ⟨0, hn⟩ = π ⟨n - 1, by omega⟩ := by
    simp only [π', Equiv.Perm.coe_mul, Function.comp_apply]
    congr 1; apply Fin.ext
    change (0 + n - 1) % n = n - 1
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have h3 : (fun i => c' i + eVec (π' ⟨0, hn⟩) i) = c := by
    funext i; simp [c', h2]
  have := kuhnVert_adjMove_zero hn c' π' m
  rw [h1, h3] at this
  exact this.symm

lemma adjMove_facet_eq {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    (kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).erase
      (kuhnVert (adjMove hn σ k).1 (adjMove hn σ k).2 (adjOpp k)) =
    (kuhnSet σ.1 σ.2).erase (kuhnVert σ.1 σ.2 k) := by
  rcases σ with ⟨c, π⟩
  by_cases hk0 : k.val = 0
  · simp only [adjMove, adjOpp, hk0, ↓reduceDIte, ↓reduceIte]
    have hk : k = 0 := Fin.ext hk0
    subst hk
    ext v
    simp only [Finset.mem_erase, kuhnSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, m, rfl⟩
      have hmlt : m.val < n := by
        by_contra hge
        have hm : m = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change m.val = n; omega)
        exact hne (hm ▸ rfl)
      have heq := kuhnVert_adjMove_zero hn c π ⟨m.val, hmlt⟩
      refine ⟨?_, ⟨m.val + 1, by omega⟩, heq.symm⟩
      rw [heq]
      exact fun h => by
        have := congrArg Fin.val (kuhnVert_injective c π h)
        simp at this
    · rintro ⟨hne, m, rfl⟩
      have hmpos : 0 < m.val := by
        by_contra h0
        have hm : m = 0 := Fin.ext (by change m.val = 0; omega)
        exact hne (hm ▸ rfl)
      have heq := kuhnVert_adjMove_zero hn c π ⟨m.val - 1, by omega⟩
      have hm' : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m :=
        Fin.ext (by change m.val - 1 + 1 = m.val; omega)
      rw [hm'] at heq
      refine ⟨?_, ⟨m.val - 1, by omega⟩, heq⟩
      rw [← heq]
      exact fun h => by
        have := congrArg Fin.val (kuhnVert_injective _ _ h)
        simp at this; omega
  · by_cases hkn : k.val = n
    · have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      have hne0 : n ≠ 0 := by omega
      have hLHS : adjMove hn (c, π) k =
          (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i, π * (cycleLeft hn).symm) := by
        unfold adjMove; rw [dif_neg hk0, dif_pos hkn]
      have hopp : adjOpp k = ⟨0, Nat.succ_pos n⟩ := by
        unfold adjOpp; rw [if_neg hk0, if_pos hkn]
      have hkv : kuhnVert (c, π).1 (c, π).2 k = kuhnVert c π ⟨n, Nat.lt_succ_self n⟩ :=
        congrArg (kuhnVert c π) hk
      rw [hLHS, hopp, hkv]
      ext v
      simp only [Finset.mem_erase, kuhnSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, m, rfl⟩
        have hmpos : 0 < m.val := by
          by_contra h0
          have hm : m = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by change m.val = 0; omega)
          exact hne (hm ▸ rfl)
        have heq := kuhnVert_adjMove_last hn c π ⟨m.val - 1, by omega⟩
        have hm' : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m :=
          Fin.ext (by change m.val - 1 + 1 = m.val; omega)
        rw [hm'] at heq
        refine ⟨?_, ⟨m.val - 1, by omega⟩, heq.symm⟩
        rw [heq]
        exact fun h => by
          have := congrArg Fin.val (kuhnVert_injective c π h)
          simp at this; omega
      · rintro ⟨hne, m, rfl⟩
        have hmlt : m.val < n := by
          by_contra hge
          have hm : m = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change m.val = n; omega)
          exact hne (hm ▸ rfl)
        have heq := kuhnVert_adjMove_last hn c π ⟨m.val, hmlt⟩
        refine ⟨?_, ⟨m.val + 1, by omega⟩, heq⟩
        rw [← heq]
        exact fun h => by
          have := congrArg Fin.val (kuhnVert_injective _ _ h)
          simp at this
    · have hLHS : adjMove hn (c, π) k =
          (c, π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) := by
        simp only [adjMove, hk0, hkn, ↓reduceDIte]
      have hopp : adjOpp k = k := by
        simp only [adjOpp, hk0, hkn, ↓reduceIte]
      rw [hLHS, hopp]
      let sw := Equiv.swap (⟨k.val - 1, by omega⟩ : Fin n) ⟨k.val, by omega⟩
      have hvert : ∀ m : Fin (n + 1), m ≠ k → kuhnVert c (π * sw) m = kuhnVert c π m := by
        intro m hm
        funext i
        simp only [kuhnVert, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
        change c i + (if (sw.symm (π.symm i)).val < m.val then 1 else 0) =
          c i + (if (π.symm i).val < m.val then 1 else 0)
        have hsw_symm : sw.symm = sw := Equiv.symm_swap _ _
        rw [hsw_symm]
        have hmval : m.val ≠ k.val := fun h => hm (Fin.ext h)
        have hiff : (sw (π.symm i)).val < m.val ↔ (π.symm i).val < m.val := by
          dsimp [sw]
          by_cases h1 : π.symm i = ⟨k.val - 1, by omega⟩
          · rw [h1, Equiv.swap_apply_left]; simp; omega
          · by_cases h2 : π.symm i = ⟨k.val, by omega⟩
            · rw [h2, Equiv.swap_apply_right]; simp; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        by_cases h : (π.symm i).val < m.val
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (mt hiff.mp h), if_neg h]
      ext v
      simp only [Finset.mem_erase, kuhnSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, m, rfl⟩
        have hmk : m ≠ k := fun h => hne (congrArg (kuhnVert c (π * sw)) h)
        rw [hvert m hmk]
        exact ⟨fun h => hmk (kuhnVert_injective c π h), m, rfl⟩
      · rintro ⟨hne, m, rfl⟩
        have hmk : m ≠ k := fun h => hne (congrArg (kuhnVert c π) h)
        rw [← hvert m hmk]
        exact ⟨fun h => hmk (kuhnVert_injective c (π * sw) h), m, rfl⟩

lemma adjMove_ne_self {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    adjMove hn σ k ≠ σ := by
  rcases σ with ⟨c, π⟩
  unfold adjMove
  split_ifs with hk0 hkn
  · intro h
    have hc := congrFun (congrArg Prod.fst h) (π ⟨0, hn⟩)
    simp [eVec] at hc
  · intro h
    have hc := congrFun (congrArg Prod.fst h) (π ⟨n - 1, by omega⟩)
    simp [eVec] at hc
  · intro h
    have hπ := congrArg Prod.snd h
    have h1 := Equiv.Perm.ext_iff.mp hπ ⟨k.val - 1, by omega⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at h1
    have h2 := π.injective h1
    have h3 := congrArg Fin.val h2
    simp at h3; omega

lemma adjMove_involutive {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    adjMove hn (adjMove hn σ k) (adjOpp k) = σ := by
  rcases σ with ⟨c, π⟩
  by_cases hk0 : k.val = 0
  · have h1 : adjMove hn (c, π) k =
        (fun i => c i + eVec (π ⟨0, hn⟩) i, π * cycleLeft hn) := by
      unfold adjMove; rw [dif_pos hk0]
    have hopp : adjOpp k = ⟨n, Nat.lt_succ_self n⟩ := by
      unfold adjOpp; rw [if_pos hk0]
    rw [h1, hopp]
    have hne0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val ≠ 0 := by change n ≠ 0; omega
    have h2 : adjMove hn (fun i => c i + eVec (π ⟨0, hn⟩) i, π * cycleLeft hn)
        ⟨n, Nat.lt_succ_self n⟩ =
        (fun i => (c i + eVec (π ⟨0, hn⟩) i) - eVec ((π * cycleLeft hn) ⟨n - 1, by omega⟩) i,
          (π * cycleLeft hn) * (cycleLeft hn).symm) := by
      unfold adjMove; rw [dif_neg hne0, dif_pos rfl]
    rw [h2]
    have hπ : (π * cycleLeft hn) ⟨n - 1, by omega⟩ = π ⟨0, hn⟩ := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      congr 1; apply Fin.ext
      change (n - 1 + 1) % n = 0
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    refine Prod.ext ?_ ?_
    · funext i; simp [hπ]
    · ext x; simp [Equiv.Perm.coe_mul]
  · by_cases hkn : k.val = n
    · have h1 : adjMove hn (c, π) k =
          (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i, π * (cycleLeft hn).symm) := by
        unfold adjMove; rw [dif_neg hk0, dif_pos hkn]
      have hopp : adjOpp k = ⟨0, Nat.succ_pos n⟩ := by
        unfold adjOpp; rw [if_neg hk0, if_pos hkn]
      rw [h1, hopp]
      have h2 : adjMove hn (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i, π * (cycleLeft hn).symm)
          ⟨0, Nat.succ_pos n⟩ =
          (fun i => (c i - eVec (π ⟨n - 1, by omega⟩) i) +
              eVec ((π * (cycleLeft hn).symm) ⟨0, hn⟩) i,
            (π * (cycleLeft hn).symm) * cycleLeft hn) := by
        unfold adjMove; rw [dif_pos rfl]
      rw [h2]
      have hπ : (π * (cycleLeft hn).symm) ⟨0, hn⟩ = π ⟨n - 1, by omega⟩ := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        congr 1; apply Fin.ext
        change (0 + n - 1) % n = n - 1
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      refine Prod.ext ?_ ?_
      · funext i; simp [hπ]
      · ext x; simp [Equiv.Perm.coe_mul]
    · have h1 : adjMove hn (c, π) k =
          (c, π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) := by
        unfold adjMove; rw [dif_neg hk0, dif_neg hkn]
      have hopp : adjOpp k = k := by
        unfold adjOpp; rw [if_neg hk0, if_neg hkn]
      rw [h1, hopp]
      have h2 : adjMove hn (c, π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) k =
          (c, (π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) *
            Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) := by
        unfold adjMove; rw [dif_neg hk0, dif_neg hkn]
      rw [h2]
      refine Prod.ext rfl ?_
      ext j
      simp

/-- Uniqueness of the opposite coface: any Kuhn simplex containing the facet `F(σ₁, k₁)`
is either `σ₁` itself or `adjMove hn σ₁ k₁`. -/
lemma kuhn_facet_unique_neighbor {n : ℕ} (hn : 0 < n) (σ₁ σ₂ : KuhnIdx n) (k₁ : Fin (n + 1))
    (hsub : (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁) ⊆ kuhnSet σ₂.1 σ₂.2) :
    σ₂ = σ₁ ∨ σ₂ = adjMove hn σ₁ k₁ := by
  have hpos : ∀ (τ₁ τ₂ : KuhnIdx n) (m₁ m₂ : Fin (n + 1)),
      0 < m₁.val → 0 < m₂.val →
      (kuhnSet τ₁.1 τ₁.2).erase (kuhnVert τ₁.1 τ₁.2 m₁) =
        (kuhnSet τ₂.1 τ₂.2).erase (kuhnVert τ₂.1 τ₂.2 m₂) →
      τ₂ = τ₁ ∨ τ₂ = adjMove hn τ₁ m₁ := by
    intro ⟨c₁, π₁⟩ ⟨c₂, π₂⟩ m₁ m₂ hm₁ hm₂ hfeq
    -- Both c₁ and c₂ belong to F and are coordinatewise minimum of F, so c₁ = c₂
    have hc₁F : c₁ ∈ (kuhnSet c₁ π₁).erase (kuhnVert c₁ π₁ m₁) := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₁ π₁⟩⟩
      intro h
      have h' : kuhnVert c₁ π₁ 0 = kuhnVert c₁ π₁ m₁ := (kuhnVert_zero c₁ π₁).trans h
      have := congrArg Fin.val (kuhnVert_injective c₁ π₁ h'); simp at this; omega
    have hc₂F : c₂ ∈ (kuhnSet c₂ π₂).erase (kuhnVert c₂ π₂ m₂) := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₂ π₂⟩⟩
      intro h
      have h' : kuhnVert c₂ π₂ 0 = kuhnVert c₂ π₂ m₂ := (kuhnVert_zero c₂ π₂).trans h
      have := congrArg Fin.val (kuhnVert_injective c₂ π₂ h'); simp at this; omega
    have hc : c₁ = c₂ := by
      funext i
      have h1 : c₁ ∈ kuhnSet c₂ π₂ := Finset.mem_of_mem_erase (hfeq ▸ hc₁F)
      have h2 : c₂ ∈ kuhnSet c₁ π₁ := Finset.mem_of_mem_erase (hfeq.symm ▸ hc₂F)
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp h1
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp h2
      have le1 := hr₂ ▸ kuhnVert_ge_base c₂ π₂ r₂ i
      have le2 := hr₁ ▸ kuhnVert_ge_base c₁ π₁ r₁ i
      omega
    subst hc
    -- Heights in F determine m₁ = m₂
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      have hmem : kuhnVert c₁ π₂ m₁ ∈ (kuhnSet c₁ π₂).erase (kuhnVert c₁ π₂ m₂) := by
        rw [Finset.mem_erase]
        exact ⟨fun h => hne (kuhnVert_injective c₁ π₂ h),
          Finset.mem_image.mpr ⟨m₁, Finset.mem_univ _, rfl⟩⟩
      rw [← hfeq, Finset.mem_erase] at hmem
      have hEq := kuhnVert_eq_of_height c₁ π₁ hmem.2 m₁ (kuhnVert_height c₁ π₂ m₁)
      exact hmem.1 hEq
    subst hm_eq
    -- All vertices m ≠ m₁ match!
    have hveq : ∀ m : Fin (n + 1), m ≠ m₁ → kuhnVert c₁ π₂ m = kuhnVert c₁ π₁ m := by
      intro m hm
      have hmem : kuhnVert c₁ π₂ m ∈ (kuhnSet c₁ π₂).erase (kuhnVert c₁ π₂ m₁) :=
        Finset.mem_erase.mpr ⟨fun h => hm (kuhnVert_injective c₁ π₂ h),
          Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩
      rw [← hfeq, Finset.mem_erase] at hmem
      exact kuhnVert_eq_of_height c₁ π₁ hmem.2 m (kuhnVert_height c₁ π₂ m)
    -- If m₁ = n, then all vertices m < n match, forcing π₂ = π₁
    by_cases hmn : m₁.val = n
    · left; congr 1
      ext j
      by_cases hj : j.val + 1 < n
      · have h1 := congrFun (hveq ⟨j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        have h2 := congrFun (hveq ⟨j.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero,
          Nat.lt_succ_self] at h1 h2
        have a1 : ¬ (π₁.symm (π₂ j)).val < j.val := by intro hl; rw [if_pos hl] at h1; omega
        have a2 : (π₁.symm (π₂ j)).val < j.val + 1 := by by_contra hl; rw [if_neg hl] at h2; omega
        have : π₁.symm (π₂ j) = j := Fin.ext (by omega)
        exact congrArg Fin.val (by simpa using congrArg π₁ this)
      · -- j = n - 1: unique remaining index not equal to π₁ j' for j' < n - 1
        have h1 := congrFun (hveq ⟨j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero] at h1
        have a1 : ¬ (π₁.symm (π₂ j)).val < j.val := by intro hl; rw [if_pos hl] at h1; omega
        have hj' : j.val = n - 1 := by omega
        have : π₁.symm (π₂ j) = j := Fin.ext (by have := (π₁.symm (π₂ j)).isLt; omega)
        exact congrArg Fin.val (by simpa using congrArg π₁ this)
    · -- 0 < m₁ < n: for all j ∉ {m₁ - 1, m₁}, π₂ j = π₁ j, and the two remaining swap or stay
      have hother : ∀ j : Fin n, j.val ≠ m₁.val - 1 → j.val ≠ m₁.val → π₂ j = π₁ j := by
        intro j hj1 hj2
        have h1 := congrFun (hveq ⟨j.val, by omega⟩ (fun h => hj2 (congrArg Fin.val h))) (π₂ j)
        have h2 := congrFun (hveq ⟨j.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero,
          Nat.lt_succ_self] at h1 h2
        have a1 : ¬ (π₁.symm (π₂ j)).val < j.val := by intro hl; rw [if_pos hl] at h1; omega
        have a2 : (π₁.symm (π₂ j)).val < j.val + 1 := by by_contra hl; rw [if_neg hl] at h2; omega
        have : π₁.symm (π₂ j) = j := Fin.ext (by omega)
        simpa using congrArg π₁ this
      -- Also for j ∈ {m₁ - 1, m₁}, π₁.symm (π₂ j) ∈ {m₁ - 1, m₁}
      have hpair : ∀ j : Fin n, (j.val = m₁.val - 1 ∨ j.val = m₁.val) →
          (π₁.symm (π₂ j)).val = m₁.val - 1 ∨ (π₁.symm (π₂ j)).val = m₁.val := by
        intro j hj
        have h1 := congrFun (hveq ⟨m₁.val - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        have h2 := congrFun (hveq ⟨m₁.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply] at h1 h2
        rw [if_neg (by omega)] at h1
        rw [if_pos (by omega)] at h2
        have a1 : ¬ (π₁.symm (π₂ j)).val < m₁.val - 1 := by intro hl; rw [if_pos hl] at h1; omega
        have a2 : (π₁.symm (π₂ j)).val < m₁.val + 1 := by by_contra hl; rw [if_neg hl] at h2; omega
        omega
      let jA : Fin n := ⟨m₁.val - 1, by omega⟩
      let jB : Fin n := ⟨m₁.val, by omega⟩
      rcases hpair jA (Or.inl rfl) with hA | hA
      · left; congr 1
        ext j
        by_cases h1 : j = jA
        · subst h1
          have : π₁.symm (π₂ jA) = jA := Fin.ext hA
          exact congrArg Fin.val (by simpa using congrArg π₁ this)
        · by_cases h2 : j = jB
          · subst h2
            rcases hpair jB (Or.inr rfl) with hB | hB
            · exfalso
              have heq : π₁.symm (π₂ jA) = π₁.symm (π₂ jB) := Fin.ext (hA.trans hB.symm)
              have := π₂.injective (π₁.symm.injective heq)
              have := congrArg Fin.val this; simp [jA, jB] at this; omega
            · have : π₁.symm (π₂ jB) = jB := Fin.ext hB
              exact congrArg Fin.val (by simpa using congrArg π₁ this)
          · exact congrArg Fin.val (hother j (fun h => h1 (Fin.ext h)) (fun h => h2 (Fin.ext h)))
      · right
        have hm0 : m₁.val ≠ 0 := by omega
        simp only [adjMove, hm0, hmn, ↓reduceDIte]
        congr 1
        ext j
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases h1 : j = jA
        · subst h1
          rw [Equiv.swap_apply_left]
          have : π₁.symm (π₂ jA) = jB := Fin.ext hA
          exact congrArg Fin.val (by simpa using congrArg π₁ this)
        · by_cases h2 : j = jB
          · subst h2
            rw [Equiv.swap_apply_right]
            rcases hpair jB (Or.inr rfl) with hB | hB
            · have : π₁.symm (π₂ jB) = jA := Fin.ext hB
              exact congrArg Fin.val (by simpa using congrArg π₁ this)
            · exfalso
              have heq : π₁.symm (π₂ jA) = π₁.symm (π₂ jB) := Fin.ext (hA.trans hB.symm)
              have := π₂.injective (π₁.symm.injective heq)
              have := congrArg Fin.val this; simp [jA, jB] at this; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact congrArg Fin.val (hother j (fun h => h1 (Fin.ext h)) (fun h => h2 (Fin.ext h)))
  -- Now reduce general (k₁, k₂) to hpos by finding k₂ from card and flipping 0 -> n!
  let F := (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁)
  have hFcard : F.card = n := by
    have hmem : kuhnVert σ₁.1 σ₁.2 k₁ ∈ kuhnSet σ₁.1 σ₁.2 :=
      Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩
    dsimp only [F]
    rw [Finset.card_erase_of_mem hmem, card_kuhnSet]
    omega
  have hdiff : (kuhnSet σ₂.1 σ₂.2 \ F).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_kuhnSet, hFcard]
    omega
  obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp hdiff
  have hv₂mem : v₂ ∈ kuhnSet σ₂.1 σ₂.2 := (Finset.mem_sdiff.mp (hv₂ ▸ Finset.mem_singleton_self v₂)).1
  obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hv₂mem
  have hFeq : F = (kuhnSet σ₂.1 σ₂.2).erase (kuhnVert σ₂.1 σ₂.2 k₂) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_erase]
      refine ⟨fun he => ?_, hsub hx⟩
      have hmem : x ∈ kuhnSet σ₂.1 σ₂.2 \ F := by rw [hv₂, Finset.mem_singleton]; exact he
      exact (Finset.mem_sdiff.mp hmem).2 hx
    · intro hx
      rw [Finset.mem_erase] at hx
      by_contra hnx
      have hmem : x ∈ kuhnSet σ₂.1 σ₂.2 \ F := Finset.mem_sdiff.mpr ⟨hx.2, hnx⟩
      rw [hv₂, Finset.mem_singleton] at hmem
      exact hx.1 hmem
  -- Now handle k₁ = 0 / k₂ = 0 using adjMove_facet_eq + adjMove_involutive
  by_cases hk₁ : k₁.val = 0
  · let σ₁' := adjMove hn σ₁ k₁
    have h1' : (kuhnSet σ₁'.1 σ₁'.2).erase (kuhnVert σ₁'.1 σ₁'.2 ⟨n, Nat.lt_succ_self n⟩) = F := by
      have := adjMove_facet_eq hn σ₁ k₁
      have hopp : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
      rwa [hopp] at this
    by_cases hk₂ : k₂.val = 0
    · let σ₂' := adjMove hn σ₂ k₂
      have h2' : (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) = F := by
        have := adjMove_facet_eq hn σ₂ k₂
        have hopp : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp] at this; exact this.trans hFeq.symm
      rcases hpos σ₁' σ₂' ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ hn hn (h1'.trans h2'.symm) with h | h
      · -- σ₂' = σ₁' → apply adjMove _ n to both sides!
        have hinv1 := adjMove_involutive hn σ₁ k₁
        have hinv2 := adjMove_involutive hn σ₂ k₂
        have hopp1 : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
        have hopp2 : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp1] at hinv1; rw [hopp2] at hinv2
        left; calc σ₂ = adjMove hn σ₂' ⟨n, Nat.lt_succ_self n⟩ := hinv2.symm
          _ = adjMove hn σ₁' ⟨n, Nat.lt_succ_self n⟩ := by rw [h]
          _ = σ₁ := hinv1
      · -- σ₂' = adjMove σ₁' n = σ₁ → impossible since k₂' = n gives c₂' = c₁' = ... wait: σ₂' = σ₁ means σ₂ = adjMove σ₁ k₁!
        have hinv1 := adjMove_involutive hn σ₁ k₁
        have hopp1 : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
        rw [hopp1] at hinv1
        rw [hinv1] at h
        -- h : adjMove σ₂ 0 = σ₁, wait then σ₂ = adjMove σ₁ n, not adjMove σ₁ 0!
        -- Wait: hpos with m₁ = n ONLY returns Left (because in hpos, m₁ = n only goes left!)
        -- Wait: adjMove σ₁' n = σ₁! Check if σ₂' = σ₁ can even happen when k₂ = 0:
        -- Actually if σ₂' = σ₁, then F(σ₁, n) = F(σ₂', n) = F = F(σ₁, 0), IMPOSSIBLE since kuhnVert σ₁ n ≠ kuhnVert σ₁ 0!
        exfalso
        have hEq : (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩) =
            (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁) := by
          calc (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩)
              = (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) := by rw [h]
            _ = F := h2'
            _ = (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁) := rfl
        have hm0 : kuhnVert σ₁.1 σ₁.2 k₁ ∈ (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩) := by
          rw [Finset.mem_erase]
          exact ⟨fun he => by have := congrArg Fin.val (kuhnVert_injective _ _ he); simp [hk₁] at this; omega,
            Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩⟩
        rw [hEq] at hm0
        exact (Finset.mem_erase.mp hm0).1 rfl
    · rcases hpos σ₁' σ₂ ⟨n, Nat.lt_succ_self n⟩ k₂ hn (by omega) (h1'.trans hFeq) with h | h
      · right; exact h
      · left
        have hinv1 := adjMove_involutive hn σ₁ k₁
        have hopp1 : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
        rw [hopp1] at hinv1
        exact h.trans hinv1
  · by_cases hk₂ : k₂.val = 0
    · let σ₂' := adjMove hn σ₂ k₂
      have h2' : (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) = F := by
        have := adjMove_facet_eq hn σ₂ k₂
        have hopp : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp] at this; exact this.trans hFeq.symm
      rcases hpos σ₁ σ₂' k₁ ⟨n, Nat.lt_succ_self n⟩ (by omega) hn h2'.symm with h | h
      · -- σ₂' = σ₁, and since m₁ = m₂ in hpos we had k₁ = n, so σ₂ = adjMove σ₂' n = adjMove σ₁ k₁!
        have hinv2 := adjMove_involutive hn σ₂ k₂
        have hopp2 : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp2] at hinv2
        have hk₁n : k₁ = ⟨n, Nat.lt_succ_self n⟩ := by
          by_contra hne
          have hmem : kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩ ∈ F := by
            rw [Finset.mem_erase]
            exact ⟨fun he => hne (kuhnVert_injective _ _ he).symm,
              Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, rfl⟩⟩
          rw [← h2', h] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        right
        rw [hk₁n, ← h]; exact hinv2.symm
      · -- σ₂' = adjMove σ₁ k₁; impossible if k₁ < n because then F(σ₂', n) = F(σ₁, k₁) gives n = k₁
        exfalso
        have hk₁n : k₁.val = n := by
          by_contra hne
          -- If k₁ < n, adjMove σ₁ k₁ has same base c₁, so c₁ ∈ F(σ₂', n) and height n missing from F(σ₂', n) = F(σ₁, k₁), contradicting k₁ < n
          have hmem : kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩ ∈ F := by
            rw [Finset.mem_erase]
            exact ⟨fun he => hne (by have := congrArg Fin.val (kuhnVert_injective _ _ he); simp at this; exact this.symm),
              Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, rfl⟩⟩
          have hsame : (adjMove hn σ₁ k₁).1 = σ₁.1 := by simp [adjMove, hk₁, hne]
          have htop : kuhnVert (adjMove hn σ₁ k₁).1 (adjMove hn σ₁ k₁).2 ⟨n, Nat.lt_succ_self n⟩ =
              kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩ := by
            funext i; simp only [kuhnVert, hsame]
            rw [if_pos (by exact ((adjMove hn σ₁ k₁).2.symm i).isLt), if_pos (by exact (σ₁.2.symm i).isLt)]
          rw [← h2', h, htop] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        -- Wait: if k₁ = n, then h : σ₂' = adjMove σ₁ n means σ₂' = σ₁' with c₂' = c₁ - e, and F(σ₂', n) = F = F(σ₁, n) = F(adjMove σ₁ n, 0) = F(σ₂', 0), impossible!
        have hEq : (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) =
            (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 0) := by
          rw [h2', h]
          have := adjMove_facet_eq hn σ₁ k₁
          have hopp : adjOpp k₁ = 0 := Fin.ext (by simp [adjOpp, hk₁n])
          rw [hopp] at this; exact this.symm
        have hm0 : kuhnVert σ₂'.1 σ₂'.2 0 ∈ (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) := by
          rw [Finset.mem_erase]
          exact ⟨fun he => by have := congrArg Fin.val (kuhnVert_injective _ _ he); simp at this; omega,
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        rw [hEq] at hm0
        exact (Finset.mem_erase.mp hm0).1 rfl
    · exact hpos σ₁ σ₂ k₁ k₂ (by omega) (by omega) hFeq

/-! ### Facet-connectivity of `star(τ)` -/

/-- Two Kuhn simplices are facet-adjacent if their vertex sets intersect in `n` vertices. -/
def FacetAdj {n : ℕ} (σ₁ σ₂ : KuhnIdx n) : Prop :=
  (kuhnSet σ₁.1 σ₁.2 ∩ kuhnSet σ₂.1 σ₂.2).card = n

lemma facetAdj_adjMove {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    FacetAdj σ (adjMove hn σ k) := by
  unfold FacetAdj
  have hsub : (kuhnSet σ.1 σ.2).erase (kuhnVert σ.1 σ.2 k) ⊆
      kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 := by
    intro v hv
    rw [Finset.mem_inter]
    refine ⟨Finset.mem_of_mem_erase hv, ?_⟩
    rw [← adjMove_facet_eq hn σ k] at hv
    exact Finset.mem_of_mem_erase hv
  have hne : kuhnSet σ.1 σ.2 ≠ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 := fun h =>
    adjMove_ne_self hn σ k (Prod.ext (kuhnSet_injective h).1.symm (kuhnSet_injective h).2.symm)
  have hlt : (kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).card < n + 1 := by
    by_contra hge
    have hle : (kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).card ≤
        (kuhnSet σ.1 σ.2).card := Finset.card_le_card Finset.inter_subset_left
    rw [card_kuhnSet] at hle
    have heq1 : kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 = kuhnSet σ.1 σ.2 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [card_kuhnSet]; omega)
    have hsub1 : kuhnSet σ.1 σ.2 ⊆ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 :=
      heq1 ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hsub1 (by rw [card_kuhnSet, card_kuhnSet]))
  have hge : n ≤ (kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).card := by
    have hmem : kuhnVert σ.1 σ.2 k ∈ kuhnSet σ.1 σ.2 :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem, card_kuhnSet] at this
    omega
  omega

/-- Every simplex containing a nonempty face `τ` is facet-connected (inside `star(τ)`) to a
simplex whose base vertex is the coordinatewise minimum of `τ`. -/
lemma star_shift_to_min {n : ℕ} (hn : 0 < n) (τ : Finset (Lat n)) (hτ : τ.Nonempty) :
    ∀ σ : KuhnIdx n, τ ⊆ kuhnSet σ.1 σ.2 →
      ∃ π' : Equiv.Perm (Fin n),
        ∃ u₀ ∈ τ, (∀ v ∈ τ, ∀ i, u₀ i ≤ v i) ∧
        τ ⊆ kuhnSet u₀ π' ∧
        Relation.ReflTransGen (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          σ (u₀, π') := by
  classical
  -- Induct on minimum index k of a vertex of τ in σ
  have haux : ∀ m : ℕ, ∀ σ : KuhnIdx n, τ ⊆ kuhnSet σ.1 σ.2 →
      (∃ k : Fin (n + 1), k.val = m ∧ kuhnVert σ.1 σ.2 k ∈ τ) →
      (∀ k : Fin (n + 1), kuhnVert σ.1 σ.2 k ∈ τ → m ≤ k.val) →
      ∃ π' : Equiv.Perm (Fin n),
        ∃ u₀ ∈ τ, (∀ v ∈ τ, ∀ i, u₀ i ≤ v i) ∧
        τ ⊆ kuhnSet u₀ π' ∧
        Relation.ReflTransGen (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          σ (u₀, π') := by
    intro m
    induction m with
    | zero =>
      intro ⟨c, π⟩ hsub ⟨k, hk, hmem⟩ _
      have hk0 : k = 0 := Fin.ext hk
      rw [hk0, kuhnVert_zero] at hmem
      refine ⟨π, c, hmem, ?_, hsub, Relation.ReflTransGen.refl⟩
      intro v hv i
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsub hv)
      exact kuhnVert_ge_base c π r i
    | succ m ih =>
      intro σ hsub ⟨k, hk, hmem⟩ hmin
      let σ' := adjMove hn σ 0
      have h0not : kuhnVert σ.1 σ.2 0 ∉ τ := by
        intro h0; have := hmin 0 h0; simp at this
      have hsub' : τ ⊆ kuhnSet σ'.1 σ'.2 := by
        intro v hv
        have hv1 : v ∈ (kuhnSet σ.1 σ.2).erase (kuhnVert σ.1 σ.2 0) :=
          Finset.mem_erase.mpr ⟨fun he => h0not (he ▸ hv), hsub hv⟩
        rw [← adjMove_facet_eq hn σ 0] at hv1
        exact Finset.mem_of_mem_erase hv1
      have hstep : Relation.ReflTransGen
          (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          σ σ' :=
        Relation.ReflTransGen.single ⟨hsub, hsub', facetAdj_adjMove hn σ 0⟩
      have hshift : ∀ r : Fin n,
          kuhnVert σ'.1 σ'.2 ⟨r.val, by omega⟩ = kuhnVert σ.1 σ.2 ⟨r.val + 1, by omega⟩ := by
        intro r
        have h0eq : (0 : Fin (n + 1)).val = 0 := rfl
        simp only [σ', adjMove, h0eq, ↓reduceDIte]
        exact kuhnVert_adjMove_zero hn σ.1 σ.2 r
      have hex' : ∃ k' : Fin (n + 1), k'.val = m ∧ kuhnVert σ'.1 σ'.2 k' ∈ τ := by
        have hmlt : m < n := by omega
        refine ⟨⟨m, by omega⟩, rfl, ?_⟩
        rw [hshift ⟨m, hmlt⟩]
        have heq : (⟨m + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
        rwa [heq]
      have hmin' : ∀ k' : Fin (n + 1), kuhnVert σ'.1 σ'.2 k' ∈ τ → m ≤ k'.val := by
        intro k' hk'
        by_cases hlt : k'.val < n
        · rw [show k' = ⟨k'.val, by omega⟩ from rfl, hshift ⟨k'.val, hlt⟩] at hk'
          have := hmin ⟨k'.val + 1, by omega⟩ hk'
          simp at this; omega
        · omega
      obtain ⟨π', u₀, hu₀, hle, hsub'', hpath⟩ := ih σ' hsub' hex' hmin'
      exact ⟨π', u₀, hu₀, hle, hsub'', hstep.trans hpath⟩
  intro σ hsub
  let S : Finset ℕ := (Finset.univ.filter (fun k : Fin (n + 1) => kuhnVert σ.1 σ.2 k ∈ τ)).image Fin.val
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hτ
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hsub hv)
    exact ⟨k.val, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
  let m := S.min' hSne
  have hm_mem : m ∈ S := Finset.min'_mem S hSne
  obtain ⟨k, hk, hkm⟩ := Finset.mem_image.mp hm_mem
  refine haux m σ hsub ⟨k, hkm, (Finset.mem_filter.mp hk).2⟩ ?_
  intro k' hk'
  exact Finset.min'_le S k'.val
    (Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩)

/-- Two simplices with the same base vertex `u₀` containing `τ` are facet-connected inside `star(τ)`
by adjacent transpositions (decreasing permutation inversions). -/
lemma star_same_base_connected {n : ℕ} (hn : 0 < n) (τ : Finset (Lat n)) (u₀ : Lat n)
    (π₁ π₂ : Equiv.Perm (Fin n)) (h₁ : τ ⊆ kuhnSet u₀ π₁) (h₂ : τ ⊆ kuhnSet u₀ π₂) :
    Relation.ReflTransGen
      (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
      (u₀, π₁) (u₀, π₂) := by
  classical
  let invSet (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ π₂.symm (π p.2) < π₂.symm (π p.1))
  have hmain : ∀ M : ℕ, ∀ π : Equiv.Perm (Fin n),
      τ ⊆ kuhnSet u₀ π → (invSet π).card = M →
      Relation.ReflTransGen
        (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
        (u₀, π) (u₀, π₂) := by
    intro M
    induction M with
    | zero =>
      intro π _ hcard
      have hemp : invSet π = ∅ := Finset.card_eq_zero.mp hcard
      have hmono : StrictMono (fun j : Fin n => π₂.symm (π j)) := by
        intro a b hab
        by_contra hge
        have hlt : π₂.symm (π b) < π₂.symm (π a) :=
          lt_of_le_of_ne (not_lt.mp hge) (fun he => hab.ne (π.injective (π₂.symm.injective he.symm)))
        have hmem : (a, b) ∈ invSet π :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have hid : ∀ j : Fin n, π₂.symm (π j) = j := by
        -- StrictMono bijection Fin n → Fin n is id
        have hge_id : ∀ j : Fin n, j.val ≤ (π₂.symm (π j)).val := by
          have haux_j : ∀ m : ℕ, ∀ (hm : m < n), m ≤ (π₂.symm (π ⟨m, hm⟩)).val := by
            intro m
            induction m with
            | zero => intro _; exact Nat.zero_le _
            | succ m ihm =>
              intro hm
              have h1 := ihm (by omega)
              have hlt : π₂.symm (π ⟨m, by omega⟩) < π₂.symm (π ⟨m + 1, hm⟩) :=
                hmono (by change m < m + 1; omega)
              change (π₂.symm (π ⟨m, by omega⟩)).val < (π₂.symm (π ⟨m + 1, hm⟩)).val at hlt
              omega
          intro j; exact haux_j j.val j.isLt
        have hle_id : ∀ j : Fin n, (π₂.symm (π j)).val ≤ j.val := by
          intro j
          by_contra hgt
          -- Sum of values over Fin n is equal for permutation
          have hsum : ∑ i : Fin n, (π₂.symm (π i)).val = ∑ i : Fin n, i.val :=
            Equiv.sum_comp (π.trans π₂.symm) Fin.val
          have hlt_sum : ∑ i : Fin n, i.val < ∑ i : Fin n, (π₂.symm (π i)).val :=
            Finset.sum_lt_sum (fun i _ => hge_id i) ⟨j, Finset.mem_univ _, not_le.mp hgt⟩
          omega
        intro j; exact Fin.ext (le_antisymm (hle_id j) (hge_id j))
      have heq : π = π₂ := by
        ext j; exact congrArg Fin.val (by simpa using congrArg π₂ (hid j))
      rw [heq]
    | succ M ih =>
      intro π hsub hcard
      -- There exists an adjacent inversion j with j + 1 < n and π₂⁻¹(π(j+1)) < π₂⁻¹(π(j))
      have hadj_inv : ∃ j : Fin n, ∃ hj : j.val + 1 < n,
          π₂.symm (π ⟨j.val + 1, hj⟩) < π₂.symm (π j) := by
        by_contra hall
        push Not at hall
        have hmono : ∀ a b : Fin n, a ≤ b → π₂.symm (π a) ≤ π₂.symm (π b) := by
          intro a b hab
          have hdiff : ∀ d : ℕ, ∀ a : Fin n, ∀ h : a.val + d < n,
              π₂.symm (π a) ≤ π₂.symm (π ⟨a.val + d, h⟩) := by
            intro d
            induction d with
            | zero => intro a _; exact le_rfl
            | succ d ihd =>
              intro a h
              have h1 := ihd a (by omega)
              have h2 := hall ⟨a.val + d, by omega⟩ (by change a.val + d + 1 < n; omega)
              have heq : (⟨(⟨a.val + d, by omega⟩ : Fin n).val + 1, by change a.val + d + 1 < n; omega⟩ : Fin n) =
                  ⟨a.val + (d + 1), h⟩ := Fin.ext (by change a.val + d + 1 = a.val + (d + 1); omega)
              rw [heq] at h2
              exact h1.trans h2
          have hd := hdiff (b.val - a.val) a (by omega)
          have heqb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b :=
            Fin.ext (by change a.val + (b.val - a.val) = b.val; have : a.val ≤ b.val := hab; omega)
          rwa [heqb] at hd
        have hne : (invSet π).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨⟨a, b⟩, hab⟩ := hne
        obtain ⟨_, hlt1, hlt2⟩ := Finset.mem_filter.mp hab
        exact (not_le_of_gt hlt2) (hmono a b hlt1.le)
      obtain ⟨j, hj, hinv⟩ := hadj_inv
      let k : Fin (n + 1) := ⟨j.val + 1, by omega⟩
      -- Prove kuhnVert u₀ π k ∉ τ!
      have hknot : kuhnVert u₀ π k ∉ τ := by
        intro hmem
        have hmem2 : kuhnVert u₀ π k ∈ kuhnSet u₀ π₂ := h₂ hmem
        have heq2 : kuhnVert u₀ π k = kuhnVert u₀ π₂ k :=
          kuhnVert_eq_of_height u₀ π₂ hmem2 k (kuhnVert_height u₀ π k)
        have ha := congrFun heq2 (π j)
        have hb := congrFun heq2 (π ⟨j.val + 1, hj⟩)
        simp only [kuhnVert, Equiv.symm_apply_apply, k] at ha hb
        rw [if_pos (Nat.lt_succ_self j.val)] at ha
        rw [if_neg (lt_irrefl _)] at hb
        have h1 : (π₂.symm (π j)).val < j.val + 1 := by
          by_contra hl; rw [if_neg hl] at ha; omega
        have h2 : ¬ (π₂.symm (π ⟨j.val + 1, hj⟩)).val < j.val + 1 := by
          intro hl; rw [if_pos hl] at hb; omega
        have hinv' : (π₂.symm (π ⟨j.val + 1, hj⟩)).val < (π₂.symm (π j)).val := hinv
        omega
      let σ' := adjMove hn (u₀, π) k
      have hk0 : k.val ≠ 0 := by simp [k]
      have hkn : k.val ≠ n := by simp [k]; omega
      let j1 : Fin n := ⟨j.val, j.isLt⟩
      let j2 : Fin n := ⟨j.val + 1, hj⟩
      let sw := Equiv.swap j1 j2
      have hσ' : σ' = (u₀, π * sw) := by
        simp only [σ', adjMove, hk0, hkn, ↓reduceDIte, Prod.mk.injEq, true_and]
        congr 1
      have hsub' : τ ⊆ kuhnSet u₀ (π * sw) := by
        intro v hv
        have hv1 : v ∈ (kuhnSet u₀ π).erase (kuhnVert u₀ π k) :=
          Finset.mem_erase.mpr ⟨fun he => hknot (he ▸ hv), hsub hv⟩
        rw [← adjMove_facet_eq hn (u₀, π) k] at hv1
        change v ∈ (kuhnSet σ'.1 σ'.2).erase (kuhnVert σ'.1 σ'.2 (adjOpp k)) at hv1
        rw [hσ'] at hv1
        exact Finset.mem_of_mem_erase hv1
      have hstep : Relation.ReflTransGen
          (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          (u₀, π) (u₀, π * sw) := by
        rw [← hσ']
        exact Relation.ReflTransGen.single ⟨hsub, hσ' ▸ hsub', facetAdj_adjMove hn (u₀, π) k⟩
      -- Show (invSet (π * sw)).card = M
      have hcard' : (invSet (π * sw)).card = M := by
        let φ : Fin n × Fin n → Fin n × Fin n := fun p => (sw p.1, sw p.2)
        have hbij : invSet (π * sw) = ((invSet π).erase (j1, j2)).image φ := by
          ext ⟨a, b⟩
          have hmemL : (a, b) ∈ invSet (π * sw) ↔
              a < b ∧ π₂.symm (π (sw b)) < π₂.symm (π (sw a)) := by
            dsimp only [invSet]
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply]
          have hmemR : (a, b) ∈ ((invSet π).erase (j1, j2)).image φ ↔
              ∃ x y : Fin n, ((x, y) ≠ (j1, j2) ∧ x < y ∧ π₂.symm (π y) < π₂.symm (π x)) ∧
                sw x = a ∧ sw y = b := by
            dsimp only [invSet, φ]
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
          rw [hmemL, hmemR]
          have hsw_inv : ∀ x, sw (sw x) = x := fun x => Equiv.swap_apply_self j1 j2 x
          have hord : ∀ x y : Fin n, x < y → (x = j1 ∧ y = j2) ∨ sw x < sw y := by
            intro x y hxy
            by_cases hx1 : x = j1
            · subst hx1
              by_cases hy2 : y = j2
              · left; exact ⟨rfl, hy2⟩
              · right; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hxy) hy2]
                change j2.val < y.val; have : j1.val < y.val := hxy; have : y.val ≠ j2.val := fun h => hy2 (Fin.ext h)
                simp [j1, j2] at *; omega
            · by_cases hx2 : x = j2
              · subst hx2
                right; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; exact not_lt_of_gt hxy (by change j1.val < j2.val; simp [j1, j2])) (ne_of_gt hxy)]
                change j1.val < y.val; have : j2.val < y.val := hxy; simp [j1, j2] at *; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
                by_cases hy1 : y = j1
                · subst hy1; right; rw [Equiv.swap_apply_left]
                  change x.val < j2.val; have : x.val < j1.val := hxy; simp [j1, j2] at *; omega
                · by_cases hy2 : y = j2
                  · subst hy2; right; rw [Equiv.swap_apply_right]
                    change x.val < j1.val; have : x.val < j2.val := hxy; have : x.val ≠ j1.val := fun h => hx1 (Fin.ext h)
                    simp [j1, j2] at *; omega
                  · right; rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hxy
          constructor
          · rintro ⟨hab, hlt⟩
            refine ⟨sw a, sw b, ⟨?_, ?_, ?_⟩, hsw_inv a, hsw_inv b⟩
            · intro he
              have ha : sw a = j1 := congrArg Prod.fst he
              have hb : sw b = j2 := congrArg Prod.snd he
              have ha' : a = j2 := by rw [← hsw_inv a, ha]; exact Equiv.swap_apply_left j1 j2
              have hb' : b = j1 := by rw [← hsw_inv b, hb]; exact Equiv.swap_apply_right j1 j2
              subst ha' hb'
              have : j2.val < j1.val := hab; simp [j1, j2] at this
            · rcases hord a b hab with ⟨rfl, rfl⟩ | hlt'
              · exfalso
                rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
                exact (not_lt_of_gt hinv) hlt
              · exact hlt'
            · exact hlt
          · rintro ⟨x, y, ⟨hne, hxy, hlt⟩, rfl, rfl⟩
            refine ⟨?_, by simp [hsw_inv, hlt]⟩
            rcases hord x y hxy with ⟨rfl, rfl⟩ | hlt'
            · exact absurd rfl hne
            · exact hlt'
        have hinj : Function.Injective φ := fun p q h => by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          exact Prod.ext (sw.injective h1) (sw.injective h2)
        have hmem_pair : (j1, j2) ∈ invSet π :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j1.val < j2.val; simp [j1, j2], hinv⟩
        rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hmem_pair, hcard]
        omega
      exact hstep.trans (ih (π * sw) hsub' hcard')
  exact hmain (invSet π₁).card π₁ h₁ rfl

/-- Full facet-connectivity of `star(τ)` for any nonempty face `τ`. -/
lemma star_facet_connected {n : ℕ} (hn : 0 < n) (τ : Finset (Lat n)) (hτ : τ.Nonempty)
    (σ₁ σ₂ : KuhnIdx n) (h₁ : τ ⊆ kuhnSet σ₁.1 σ₁.2) (h₂ : τ ⊆ kuhnSet σ₂.1 σ₂.2) :
    Relation.ReflTransGen
      (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
      σ₁ σ₂ := by
  obtain ⟨π₁', u₁, hu₁, hle₁, hsub₁', hp₁⟩ := star_shift_to_min hn τ hτ σ₁ h₁
  obtain ⟨π₂', u₂, hu₂, hle₂, hsub₂', hp₂⟩ := star_shift_to_min hn τ hτ σ₂ h₂
  have hu : u₁ = u₂ := by
    funext i; exact le_antisymm (hle₁ u₂ hu₂ i) (hle₂ u₁ hu₁ i)
  subst hu
  have hmid := star_same_base_connected hn τ u₁ π₁' π₂' hsub₁' hsub₂'
  have hp₂_symm : Relation.ReflTransGen
      (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
      (u₁, π₂') σ₂ := by
    have hsymm : ∀ a b : KuhnIdx n,
        Relation.ReflTransGen
          (fun x y : KuhnIdx n => τ ⊆ kuhnSet x.1 x.2 ∧ τ ⊆ kuhnSet y.1 y.2 ∧ FacetAdj x y) a b →
        Relation.ReflTransGen
          (fun x y : KuhnIdx n => τ ⊆ kuhnSet x.1 x.2 ∧ τ ⊆ kuhnSet y.1 y.2 ∧ FacetAdj x y) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.head ?_ ih
        refine ⟨hstep.2.1, hstep.1, ?_⟩
        unfold FacetAdj at *; rw [Finset.inter_comm]; exact hstep.2.2
    exact hsymm σ₂ (u₁, π₂') hp₂
  exact hp₁.trans (hmid.trans hp₂_symm)

/-! ### Spanning-tree ordering of a finite facet-connected set -/

lemma exists_spanning_order {α : Type*} [DecidableEq α] (R : α → α → Prop)
    (S : Finset α) (hSne : S.Nonempty)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) a b) :
    ∃ L : List α, L.Nodup ∧ L.toFinset = S ∧ L ≠ [] ∧
      ∀ (j : ℕ) (hj : j < L.length), 0 < j →
        ∃ (p : ℕ) (hp : p < j), R (L[p]'(hp.trans hj)) (L[j]'hj) := by
  classical
  -- Grow a prefix L ⊆ S by adding one vertex adjacent to L at each step
  have hgrow : ∀ k : ℕ, k ≤ S.card → 1 ≤ k →
      ∃ L : List α, L.Nodup ∧ L.length = k ∧ L.toFinset ⊆ S ∧
        ∀ (j : ℕ) (hj : j < L.length), 0 < j →
          ∃ (p : ℕ) (hp : p < j), R (L[p]'(hp.trans hj)) (L[j]'hj) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hle _
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨a, ha⟩ := hSne
        refine ⟨[a], List.nodup_singleton a, rfl, by simp [ha], fun j hj hpos => by simp at hj; omega⟩
      · obtain ⟨L, hnd, hlen, hsub, htree⟩ := ih (by omega) (by omega)
        have hssub : L.toFinset ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by
            have := congrArg Finset.card he
            rw [List.toFinset_card_of_nodup hnd, hlen] at this; omega⟩
        obtain ⟨b, hbS, hbL⟩ := Finset.exists_of_ssubset hssub
        have hLne : L ≠ [] := by intro h; simp [h] at hlen; omega
        let a := L[0]'(by omega)
        have haL : a ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hpath := hconn a (hsub haL) b hbS
        -- Find first edge crossing from L.toFinset to S \ L.toFinset
        have hcross : ∀ x y : α,
            Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ R u v) x y →
            x ∈ L.toFinset → y ∉ L.toFinset →
            ∃ u ∈ L.toFinset, ∃ v ∈ S, v ∉ L.toFinset ∧ R u v := by
          intro x y hp
          induction hp with
          | refl => intro hx hnx; exact absurd hx hnx
          | @tail y' z _ hstep ihp =>
            intro hx hnz
            by_cases hy' : y' ∈ L.toFinset
            · exact ⟨y', hy', z, hstep.2.1, hnz, hstep.2.2⟩
            · exact ihp hx hy'
        obtain ⟨u, huL, v, hvS, hvL, huv⟩ := hcross a b hpath haL hbL
        have hu_mem : u ∈ L := List.mem_toFinset.mp huL
        obtain ⟨p, hp, hup⟩ := List.getElem_of_mem hu_mem
        have hv_not : v ∉ L := fun h => hvL (List.mem_toFinset.mpr h)
        refine ⟨L ++ [v], ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton v, fun x hx y hy he => by
            simp at hy; subst hy; exact hv_not (he ▸ hx)⟩
        · simp [hlen]
        · intro x hx
          simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hsub (List.mem_toFinset.mpr hx)
          · exact hvS
        · intro j hj hpos
          by_cases hlt : j < L.length
          · obtain ⟨p', hp', hr⟩ := htree j hlt hpos
            refine ⟨p', hp', ?_⟩
            simp only [List.getElem_append_left (hp'.trans hlt), List.getElem_append_left hlt]
            exact hr
          · have hjeq : j = L.length := by simp at hj; omega
            refine ⟨p, by omega, ?_⟩
            simp only [List.getElem_append_left hp, hjeq, List.getElem_append_right le_rfl,
              Nat.sub_self, List.getElem_singleton]
            rwa [hup]
  obtain ⟨L, hnd, hlen, hsub, htree⟩ := hgrow S.card le_rfl (Finset.card_pos.mpr hSne)
  refine ⟨L, hnd, ?_, ?_, htree⟩
  · exact Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hnd, hlen])
  · intro h; simp [h] at hlen; exact (Finset.card_pos.mpr hSne).ne' hlen.symm

/-! ### Global 1-line elementary collapse retraction on `Δ(V)` -/

/-- Global 1-line elementary collapse of a facet `F` (with opposite vertex `a`) onto the horn. -/
noncomputable def collapseStep {V : Type*} [DecidableEq V] (F : Finset V) (hF : F.Nonempty)
    (a : V) (lam : V → ℝ) : V → ℝ :=
  let m := F.inf' hF lam
  fun v => if v ∈ F then lam v - m else if v = a then lam a + (F.card : ℝ) * m else lam v

lemma continuous_collapseStep {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) : Continuous (collapseStep F hF a) := by
  have hm : Continuous (fun lam : V → ℝ => F.inf' hF lam) := by
    induction F using Finset.induction_on with
    | empty => exact absurd hF Finset.not_nonempty_empty
    | @insert x t hxt ih =>
      by_cases ht : t.Nonempty
      · have heq : (fun lam : V → ℝ => (insert x t).inf' hF lam) =
            fun lam => min (lam x) (t.inf' ht lam) := by
          funext lam; exact Finset.inf'_insert ht lam
        rw [heq]
        exact (continuous_apply x).min (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        simpa using continuous_apply x
  rw [continuous_pi_iff]
  intro v
  unfold collapseStep
  split_ifs
  · exact (continuous_apply v).sub hm
  · exact (continuous_apply a).add (continuous_const.mul hm)
  · exact continuous_apply v

lemma collapseStep_mem_Delta {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) (ha : a ∉ F) {lam : V → ℝ} (hlam : lam ∈ Delta V) :
    collapseStep F hF a lam ∈ Delta V := by
  let m := F.inf' hF lam
  have hm_nonneg : 0 ≤ m := (Finset.le_inf'_iff hF lam).mpr (fun v _ => hlam.1 v)
  refine ⟨fun v => ?_, ?_⟩
  · unfold collapseStep
    split_ifs with hv hva
    · have := Finset.inf'_le lam hv; linarith
    · have := hlam.1 a; positivity
    · exact hlam.1 v
  · have hsum_F : ∑ v ∈ F, collapseStep F hF a lam v = (∑ v ∈ F, lam v) - (F.card : ℝ) * m := by
      have h1 : ∑ v ∈ F, collapseStep F hF a lam v = ∑ v ∈ F, (lam v - m) :=
        Finset.sum_congr rfl fun v hv => by simp [collapseStep, hv, m]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_compl : ∑ v ∈ Finset.univ \ F, collapseStep F hF a lam v =
        (∑ v ∈ Finset.univ \ F, lam v) + (F.card : ℝ) * m := by
      have ha_mem : a ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
      rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ lam ha_mem]
      have ha_val : collapseStep F hF a lam a = lam a + (F.card : ℝ) * m := by
        simp [collapseStep, ha, m]
      have hrest : ∑ v ∈ (Finset.univ \ F).erase a, collapseStep F hF a lam v =
          ∑ v ∈ (Finset.univ \ F).erase a, lam v :=
        Finset.sum_congr rfl fun v hv => by
          have h1 := Finset.mem_erase.mp hv
          have h2 := (Finset.mem_sdiff.mp h1.2).2
          simp [collapseStep, h2, h1.1]
      rw [ha_val, hrest]; ring
    have hpart : ∑ v : V, collapseStep F hF a lam v =
        (∑ v ∈ F, collapseStep F hF a lam v) + ∑ v ∈ Finset.univ \ F, collapseStep F hF a lam v := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ F)]
    have hpart0 : ∑ v : V, lam v = (∑ v ∈ F, lam v) + ∑ v ∈ Finset.univ \ F, lam v := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ F)]
    rw [hpart, hsum_F, hsum_compl]
    linarith [hlam.2]

lemma collapseStep_eq_self_of_not_subset {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) {lam : V → ℝ} (hlam : lam ∈ Delta V)
    (hnot : ¬ F ⊆ bSupp lam) :
    collapseStep F hF a lam = lam := by
  have hm0 : F.inf' hF lam = 0 := by
    rw [Finset.not_subset] at hnot
    obtain ⟨v, hvF, hv0⟩ := hnot
    simp only [bSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv0
    have hle : F.inf' hF lam ≤ 0 := (Finset.inf'_le lam hvF).trans hv0
    have hge : 0 ≤ F.inf' hF lam := (Finset.le_inf'_iff hF lam).mpr (fun w _ => hlam.1 w)
    linarith
  funext v; unfold collapseStep
  split_ifs with h1 h2
  · simp [hm0]
  · subst h2; simp [hm0]
  · rfl

lemma collapseStep_supp_horn {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) {lam : V → ℝ}
    (hsub : bSupp lam ⊆ insert a F) :
    bSupp (collapseStep F hF a lam) ⊆ insert a F ∧ ¬ F ⊆ bSupp (collapseStep F hF a lam) := by
  let m := F.inf' hF lam
  constructor
  · intro v hv
    simp only [bSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hnot
    have hvF : v ∉ F := fun h => hnot (Finset.mem_insert_of_mem h)
    have hva : v ≠ a := fun h => hnot (h ▸ Finset.mem_insert_self a F)
    have hval : collapseStep F hF a lam v = lam v := by simp [collapseStep, hvF, hva]
    rw [hval] at hv
    exact hnot (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  · intro hFsub
    obtain ⟨v, hvF, hvm⟩ := Finset.exists_mem_eq_inf' hF lam
    have hvpos := (Finset.mem_filter.mp (hFsub hvF)).2
    have hval : collapseStep F hF a lam v = 0 := by simp [collapseStep, hvF, ← hvm]
    linarith


/-! ### Single-simplex cone extension -/

/-- Indicator vector `δ_p : W → ℝ`. -/
def deltaPt {W : Type*} [DecidableEq W] (p : W) : W → ℝ :=
  fun w => if w = p then 1 else 0

lemma deltaPt_mem_Delta {W : Type*} [Fintype W] [DecidableEq W] (p : W) :
    deltaPt p ∈ Delta W := by
  refine ⟨fun w => by unfold deltaPt; split_ifs <;> norm_num, ?_⟩
  simp [deltaPt]

/-- Extending a continuous map `g : A → Cone(Base, P)` across one simplex `|τ|` whose boundary
`∂|τ|` lies in `A` and maps into `C ⊆ Delta W` (where `C` is closed under convex combinations
with `δ_P`). -/
noncomputable def oneSimpExt {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (A : Set (V → ℝ)) (τ : Finset V) (hτ : τ.Nonempty) (P : W)
    (g : (V → ℝ) → (W → ℝ)) (lam : V → ℝ) : W → ℝ :=
  letI := Classical.decPred (· ∈ A)
  if lam ∈ A then g lam
  else
    let μ := τ.inf' hτ lam
    let m := (τ.card : ℝ) * μ
    if m = 1 then deltaPt P
    else
      let lam' : V → ℝ := fun v => if v ∈ τ then (lam v - μ) / (1 - m) else 0
      fun w => m * deltaPt P w + (1 - m) * g lam' w

lemma oneSimpExt_eq_on_A {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {A : Set (V → ℝ)} {τ : Finset V} {hτ : τ.Nonempty} {P : W}
    {g : (V → ℝ) → (W → ℝ)} {lam : V → ℝ} (hlam : lam ∈ A) :
    oneSimpExt A τ hτ P g lam = g lam := by
  classical
  unfold oneSimpExt
  rw [if_pos hlam]

lemma projBdry_mem {V : Type*} [Fintype V] [DecidableEq V]
    {τ : Finset V} (hτ : τ.Nonempty) {lam : V → ℝ} (hlam : lam ∈ geomSimp τ)
    (hm : (τ.card : ℝ) * τ.inf' hτ lam < 1) :
    (fun v => if v ∈ τ then (lam v - τ.inf' hτ lam) / (1 - (τ.card : ℝ) * τ.inf' hτ lam) else 0) ∈
      geomBdry τ := by
  let μ := τ.inf' hτ lam
  let m := (τ.card : ℝ) * μ
  have h1m : 0 < 1 - m := by linarith
  have hDelta : (fun v => if v ∈ τ then (lam v - μ) / (1 - m) else 0) ∈ Delta V := by
    refine ⟨fun v => ?_, ?_⟩
    · dsimp only
      split_ifs with hv
      · exact div_nonneg (sub_nonneg.mpr (Finset.inf'_le lam hv)) h1m.le
      · exact le_rfl
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : Finset.univ.filter (· ∈ τ) = τ := by ext v; simp
      rw [hfilt, ← Finset.sum_div, Finset.sum_sub_distrib, sum_over_geomSimp hlam,
        Finset.sum_const, nsmul_eq_mul]
      exact div_self h1m.ne'
  refine ⟨⟨hDelta, fun v hv => by simp [hv]⟩, ?_⟩
  obtain ⟨v₀, hv₀, hv₀eq⟩ := Finset.exists_mem_eq_inf' hτ lam
  exact ⟨v₀, hv₀, by simp [hv₀, ← hv₀eq]⟩

lemma inf'_mul_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {τ : Finset V} (hτ : τ.Nonempty) {lam : V → ℝ} (hlam : lam ∈ geomSimp τ) :
    0 ≤ (τ.card : ℝ) * τ.inf' hτ lam ∧ (τ.card : ℝ) * τ.inf' hτ lam ≤ 1 := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) ((Finset.le_inf'_iff hτ lam).mpr fun v _ => hlam.1.1 v)
  · calc (τ.card : ℝ) * τ.inf' hτ lam
        = ∑ _v ∈ τ, τ.inf' hτ lam := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ τ, lam v := Finset.sum_le_sum fun v hv => Finset.inf'_le lam hv
      _ = 1 := sum_over_geomSimp hlam

lemma oneSimpExt_maps_into {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Set (V → ℝ)} {τ : Finset V} (hτ : τ.Nonempty) {P : W}
    {C : Set (W → ℝ)} (hP : deltaPt P ∈ C)
    (hcone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun w => t * deltaPt P w + (1 - t) * y w) ∈ C)
    {g : (V → ℝ) → (W → ℝ)} (hg : ∀ x ∈ geomBdry τ, g x ∈ C)
    {lam : V → ℝ} (hlam : lam ∈ geomSimp τ) (hA : lam ∈ A → g lam ∈ C) :
    oneSimpExt A τ hτ P g lam ∈ C := by
  classical
  unfold oneSimpExt
  by_cases h1 : lam ∈ A
  · rw [if_pos h1]; exact hA h1
  · rw [if_neg h1]
    dsimp only
    by_cases h2 : (τ.card : ℝ) * τ.inf' hτ lam = 1
    · rw [if_pos h2]; exact hP
    · rw [if_neg h2]
      have hm := inf'_mul_card_le_one hτ hlam
      have hmlt : (τ.card : ℝ) * τ.inf' hτ lam < 1 := lt_of_le_of_ne hm.2 h2
      have hproj := projBdry_mem hτ hlam hmlt
      exact hcone _ (hg _ hproj) _ hm.1 hm.2

/-- Continuity of `oneSimpExt` on `A ∪ |τ|` whenever `A` is closed, `A ∩ |τ| ⊆ ∂|τ|`?
Actually we only need `∂|τ| ⊆ A` AND `A ∩ |τ| = ∂|τ|` (which holds when `τ ∉ K_{r-1}`
and all proper faces of `τ` are in `K_{r-1}`!). -/
lemma continuousOn_oneSimpExt {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Set (V → ℝ)} (hAclosed : IsClosed A)
    {τ : Finset V} (hτ : τ.Nonempty) {P : W}
    {g : (V → ℝ) → (W → ℝ)} (hg : ContinuousOn g A)
    (hgDelta : ∀ x ∈ geomBdry τ, g x ∈ Delta W)
    (hbdry : geomBdry τ ⊆ A)
    (hinter : A ∩ geomSimp τ ⊆ geomBdry τ) :
    ContinuousOn (oneSimpExt A τ hτ P g) (A ∪ geomSimp τ) := by
  classical
  -- First show `oneSimpExt` agrees on `geomSimp τ` with the pure cone formula `F`
  let F : (V → ℝ) → (W → ℝ) := fun lam =>
    let μ := τ.inf' hτ lam
    let m := (τ.card : ℝ) * μ
    if m = 1 then deltaPt P
    else
      let lam' : V → ℝ := fun v => if v ∈ τ then (lam v - μ) / (1 - m) else 0
      fun w => m * deltaPt P w + (1 - m) * g lam' w
  have hF_eq : ∀ lam ∈ geomSimp τ, oneSimpExt A τ hτ P g lam = F lam := by
    intro lam hlam
    unfold oneSimpExt
    by_cases hmem : lam ∈ A
    · rw [if_pos hmem]
      have hbd : lam ∈ geomBdry τ := hinter ⟨hmem, hlam⟩
      obtain ⟨_, v₀, hv₀, hv₀eq⟩ := hbd
      have hμ0 : τ.inf' hτ lam = 0 := by
        apply le_antisymm
        · exact (Finset.inf'_le lam hv₀).trans hv₀eq.le
        · exact (Finset.le_inf'_iff hτ lam).mpr fun v _ => hlam.1.1 v
      have hm0 : (τ.card : ℝ) * τ.inf' hτ lam = 0 := by rw [hμ0, mul_zero]
      have hproj_eq : (fun v => if v ∈ τ then (lam v - τ.inf' hτ lam) /
          (1 - (τ.card : ℝ) * τ.inf' hτ lam) else 0) = lam := by
        funext v; rw [hμ0, mul_zero, sub_zero, sub_zero, div_one]
        split_ifs with hv
        · rfl
        · exact (hlam.2 v hv).symm
      dsimp only [F]
      rw [if_neg (by rw [hm0]; norm_num)]
      funext w
      rw [hproj_eq, hm0, zero_mul, zero_add, sub_zero, one_mul]
    · rw [if_neg hmem]
  have hcont_m : Continuous (fun lam : V → ℝ => (τ.card : ℝ) * τ.inf' hτ lam) :=
    continuous_const.mul
      (continuous_finset_inf' τ hτ (fun v (lam : V → ℝ) => lam v) (fun v _ => continuous_apply v))
  -- Prove `ContinuousOn F (geomSimp τ)`
  have hF_cont : ContinuousOn F (geomSimp τ) := by
    intro lam hlam
    have hm_bnds := inf'_mul_card_le_one hτ hlam
    by_cases hm1 : (τ.card : ℝ) * τ.inf' hτ lam = 1
    · -- At the barycenter: F lam = deltaPt P, and for y ∈ geomSimp τ,
      -- ∀ w, |F y w - deltaPt P w| ≤ 2 * (1 - m(y)) → 0 as y → lam!
      rw [ContinuousWithinAt, tendsto_pi_nhds]
      intro w
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hFl : F lam w = deltaPt P w := by dsimp only [F]; rw [if_pos hm1]
      rw [hFl]
      have hm_tend : Tendsto (fun y : V → ℝ => (τ.card : ℝ) * τ.inf' hτ y)
          (𝓝[geomSimp τ] lam) (𝓝 1) :=
        hm1 ▸ hcont_m.continuousWithinAt
      have h1m_tend : Tendsto (fun y : V → ℝ => 1 - (τ.card : ℝ) * τ.inf' hτ y)
          (𝓝[geomSimp τ] lam) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm_tend
      have hev1 : ∀ᶠ y in 𝓝[geomSimp τ] lam, |1 - (τ.card : ℝ) * τ.inf' hτ y| < ε / 2 := by
        have := Metric.tendsto_nhds.mp h1m_tend (ε / 2) (by positivity)
        simpa [Real.dist_eq] using this
      filter_upwards [hev1, self_mem_nhdsWithin] with y hy_small hy_mem
      have hym := inf'_mul_card_le_one hτ hy_mem
      rw [Real.dist_eq]
      dsimp only [F]
      by_cases hmy1 : (τ.card : ℝ) * τ.inf' hτ y = 1
      · rw [if_pos hmy1, sub_self, abs_zero]; exact hε
      · rw [if_neg hmy1]
        let y' : V → ℝ := fun v =>
          if v ∈ τ then (y v - τ.inf' hτ y) / (1 - (τ.card : ℝ) * τ.inf' hτ y) else 0
        have hproj : y' ∈ geomBdry τ := projBdry_mem hτ hy_mem (lt_of_le_of_ne hym.2 hmy1)
        have hgy : g y' ∈ Delta W := hgDelta y' hproj
        have hgy_le1 : g y' w ≤ 1 := by
          calc g y' w ≤ ∑ w' : W, g y' w' :=
                Finset.single_le_sum (fun w' _ => hgy.1 w') (Finset.mem_univ w)
            _ = 1 := hgy.2
        have hgy_nn : 0 ≤ g y' w := hgy.1 w
        have hP_le1 : deltaPt P w ≤ 1 := by unfold deltaPt; split_ifs <;> norm_num
        have hP_nn : 0 ≤ deltaPt P w := by unfold deltaPt; split_ifs <;> norm_num
        have hdiff_le : |g y' w - deltaPt P w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hsub_eq :
            ((τ.card : ℝ) * τ.inf' hτ y * deltaPt P w +
              (1 - (τ.card : ℝ) * τ.inf' hτ y) * g y' w) - deltaPt P w =
            (1 - (τ.card : ℝ) * τ.inf' hτ y) * (g y' w - deltaPt P w) := by ring
        change |((τ.card : ℝ) * τ.inf' hτ y * deltaPt P w +
              (1 - (τ.card : ℝ) * τ.inf' hτ y) * g y' w) - deltaPt P w| < ε
        rw [hsub_eq, abs_mul]
        have h1m_nn : 0 ≤ 1 - (τ.card : ℝ) * τ.inf' hτ y := by linarith
        have h1m_lt : 1 - (τ.card : ℝ) * τ.inf' hτ y < ε / 2 := by
          rwa [abs_of_nonneg h1m_nn] at hy_small
        calc |1 - (τ.card : ℝ) * τ.inf' hτ y| * |g y' w - deltaPt P w|
            ≤ |1 - (τ.card : ℝ) * τ.inf' hτ y| * 1 :=
              mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
          _ = 1 - (τ.card : ℝ) * τ.inf' hτ y := by rw [mul_one, abs_of_nonneg h1m_nn]
          _ < ε / 2 := h1m_lt
          _ < ε := by linarith
    · -- Away from the barycenter: m(lam) < 1, so m(y) < 1 on a neighborhood, and lam' is continuous!
      have hmlt : (τ.card : ℝ) * τ.inf' hτ lam < 1 := lt_of_le_of_ne hm_bnds.2 hm1
      let proj : (V → ℝ) → (V → ℝ) := fun y v =>
        if v ∈ τ then (y v - τ.inf' hτ y) / (1 - (τ.card : ℝ) * τ.inf' hτ y) else 0
      let F₀ : (V → ℝ) → (W → ℝ) := fun y w =>
        (τ.card : ℝ) * τ.inf' hτ y * deltaPt P w +
        (1 - (τ.card : ℝ) * τ.inf' hτ y) * g (proj y) w
      have hopen : IsOpen {y : V → ℝ | (τ.card : ℝ) * τ.inf' hτ y < 1} :=
        isOpen_lt hcont_m continuous_const
      have hev_lt : ∀ᶠ y in 𝓝[geomSimp τ] lam, (τ.card : ℝ) * τ.inf' hτ y < 1 :=
        nhdsWithin_le_nhds (hopen.mem_nhds hmlt)
      have hev_eq : F =ᶠ[𝓝[geomSimp τ] lam] F₀ := by
        filter_upwards [hev_lt] with y hy
        dsimp only [F, F₀, proj]
        rw [if_neg hy.ne]
      have hF_lam : F lam = F₀ lam := by dsimp only [F, F₀, proj]; rw [if_neg hmlt.ne]
      rw [ContinuousWithinAt, hF_lam]
      refine Tendsto.congr' (hev_eq.symm) ?_
      -- Show F₀ is continuous within geomSimp τ at lam
      have hproj_cont : ContinuousAt proj lam := by
        rw [continuousAt_pi]
        intro v
        dsimp only [proj]
        split_ifs
        · refine ContinuousAt.div ?_ ?_ (by linarith)
          · exact (continuous_apply v).continuousAt.sub
              (continuous_finset_inf' τ hτ (fun u (y : V → ℝ) => y u)
                (fun u _ => continuous_apply u)).continuousAt
          · exact continuousAt_const.sub hcont_m.continuousAt
        · exact continuousAt_const
      have hproj_maps : ∀ᶠ y in 𝓝[geomSimp τ] lam, proj y ∈ A := by
        filter_upwards [hev_lt, self_mem_nhdsWithin] with y hylt hy_mem
        exact hbdry (projBdry_mem hτ hy_mem hylt)
      have hproj_lam_A : proj lam ∈ A := hbdry (projBdry_mem hτ hlam hmlt)
      have hg_comp : Tendsto (fun y => g (proj y)) (𝓝[geomSimp τ] lam) (𝓝 (g (proj lam))) := by
        have h1 : Tendsto proj (𝓝[geomSimp τ] lam) (𝓝[A] (proj lam)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within proj
            (hproj_cont.tendsto.mono_left nhdsWithin_le_nhds) hproj_maps
        exact (hg (proj lam) hproj_lam_A).tendsto.comp h1
      rw [tendsto_pi_nhds]
      intro w
      have hm_t : Tendsto (fun y => (τ.card : ℝ) * τ.inf' hτ y) (𝓝[geomSimp τ] lam)
          (𝓝 ((τ.card : ℝ) * τ.inf' hτ lam)) := hcont_m.continuousWithinAt
      have hg_w : Tendsto (fun y => g (proj y) w) (𝓝[geomSimp τ] lam) (𝓝 (g (proj lam) w)) :=
        (continuous_apply w).continuousAt.tendsto.comp hg_comp
      exact (hm_t.mul tendsto_const_nhds).add ((tendsto_const_nhds.sub hm_t).mul hg_w)
  -- Paste ContinuousOn on A (where oneSimpExt = g) and ContinuousOn on geomSimp τ (where oneSimpExt = F)
  have hOnA : ContinuousOn (oneSimpExt A τ hτ P g) A :=
    hg.congr (fun x hx => oneSimpExt_eq_on_A hx)
  have hOnT : ContinuousOn (oneSimpExt A τ hτ P g) (geomSimp τ) :=
    hF_cont.congr hF_eq
  exact hOnA.union_of_isClosed hOnT hAclosed (isClosed_geomSimp τ)

/-! ### Iterative extension over a list of simplices sorted by cardinality -/

/-- Geometric realization of a finite family of simplices `K : Finset (Finset V)`. -/
def geomReal {V : Type*} [Fintype V] (K : Finset (Finset V)) : Set (V → ℝ) :=
  ⋃ τ ∈ K, geomSimp τ

lemma isClosed_geomReal {V : Type*} [Fintype V] (K : Finset (Finset V)) :
    IsClosed (geomReal K) :=
  K.finite_toSet.isClosed_biUnion fun τ _ => isClosed_geomSimp τ

lemma mem_geomReal_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : Finset (Finset V)} {lam : V → ℝ} (hlam : lam ∈ Delta V) :
    lam ∈ geomReal K ↔ ∃ τ ∈ K, bSupp lam ⊆ τ := by
  simp only [geomReal, mem_iUnion, exists_prop]
  exact exists_congr fun τ => and_congr_right fun _ => mem_geomSimp_iff_bSupp hlam

/-- Extend a continuous map `g₀ : |K₀| → |Y|` (whose restriction to `|K₀ ∩ L|` lands in the
cone `C` of apex `P`) across a list `L` of simplices (all proper faces of `L[j]` already in
`K₀ ∪ L[0..j-1]`, and `L` disjoint from `K₀` and `Nodup`) into `|Y|` while fixing `g₀` on `|K₀|`. -/
theorem extend_list_into_cone {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (K₀ : Finset (Finset V)) (hK₀down : ∀ s ∈ K₀, ∀ η, η.Nonempty → η ⊆ s → η ∈ K₀) (P : W)
    (C : Set (W → ℝ)) (hCDelta : C ⊆ Delta W) (hP : deltaPt P ∈ C)
    (hcone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun w => t * deltaPt P w + (1 - t) * y w) ∈ C)
    (g₀ : (V → ℝ) → (W → ℝ)) (hg₀ : ContinuousOn g₀ (geomReal K₀)) :
    ∀ L : List (Finset V),
      (∀ τ ∈ L, τ.Nonempty) →
      (∀ τ ∈ L, τ ∉ K₀) →
      L.Nodup →
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → (L[i]'hi).card ≤ (L[j]'hj).card) →
      (∀ (j : ℕ) (hj : j < L.length), ∀ η : Finset V, η.Nonempty → η ⊂ L[j]'hj →
        η ∈ K₀ ∨ ∃ (i : ℕ) (hi : i < j), L[i]'(hi.trans hj) = η) →
      (∀ τ ∈ L, ∀ lam ∈ geomBdry τ, lam ∈ geomReal K₀ → g₀ lam ∈ C) →
      ∃ g : (V → ℝ) → (W → ℝ),
        ContinuousOn g (geomReal (K₀ ∪ L.toFinset)) ∧
        (∀ lam ∈ geomReal K₀, g lam = g₀ lam) ∧
        (∀ τ ∈ L, ∀ lam ∈ geomSimp τ, g lam ∈ C) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _ _ _ _ _
    refine ⟨g₀, by simpa using hg₀, fun _ _ => rfl, fun _ h => by simp at h⟩
  | append_singleton L τ ih =>
    intro hne hnotK hnd hsorted hfaces hbdryC
    have hnd_split := List.nodup_append.mp hnd
    have hLnd : L.Nodup := hnd_split.1
    have hτnotL : τ ∉ L := fun h => hnd_split.2.2 τ h τ (List.mem_singleton_self τ) rfl
    have hLne : ∀ s ∈ L, s.Nonempty := fun s hs => hne s (List.mem_append_left _ hs)
    have hLnotK : ∀ s ∈ L, s ∉ K₀ := fun s hs => hnotK s (List.mem_append_left _ hs)
    have hLsorted : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → (L[i]'hi).card ≤ (L[j]'hj).card := by
      intro i j hi hj hij
      have hi' : i < (L ++ [τ]).length := by simp; omega
      have hj' : j < (L ++ [τ]).length := by simp; omega
      have h := hsorted i j hi' hj' hij
      rwa [List.getElem_append_left hi, List.getElem_append_left hj] at h
    have hLfaces : ∀ (j : ℕ) (hj : j < L.length), ∀ η : Finset V, η.Nonempty → η ⊂ L[j]'hj →
        η ∈ K₀ ∨ ∃ (i : ℕ) (hi : i < j), L[i]'(hi.trans hj) = η := by
      intro j hj η hηne hη
      have hj' : j < (L ++ [τ]).length := by simp; omega
      have hget : (L ++ [τ])[j]'hj' = L[j]'hj := List.getElem_append_left hj
      rcases hfaces j hj' η hηne (hget.symm ▸ hη) with hK | ⟨i, hi, heq⟩
      · exact Or.inl hK
      · right; refine ⟨i, hi, ?_⟩
        rwa [List.getElem_append_left (hi.trans hj)] at heq
    have hLbdryC : ∀ s ∈ L, ∀ lam ∈ geomBdry s, lam ∈ geomReal K₀ → g₀ lam ∈ C :=
      fun s hs => hbdryC s (List.mem_append_left _ hs)
    obtain ⟨g₁, hg₁_cont, hg₁_eq, hg₁_C⟩ := ih hLne hLnotK hLnd hLsorted hLfaces hLbdryC
    let K₁ : Finset (Finset V) := K₀ ∪ L.toFinset
    have hτne : τ.Nonempty := hne τ (by simp)
    have hτnotK₁ : τ ∉ K₁ := by
      simp only [K₁, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hnotK τ (by simp), hτnotL⟩
    have hτfaces : ∀ η : Finset V, η.Nonempty → η ⊂ τ → η ∈ K₁ := by
      intro η hηne hη
      have hlen : L.length < (L ++ [τ]).length := by simp
      have hget : (L ++ [τ])[L.length]'hlen = τ := by simp
      rcases hfaces L.length hlen η hηne (hget.symm ▸ hη) with hK | ⟨i, hi, heq⟩
      · exact Finset.mem_union_left _ hK
      · apply Finset.mem_union_right
        rw [List.mem_toFinset]
        rw [List.getElem_append_left hi] at heq
        exact heq ▸ List.getElem_mem hi
    have hbdry_sub : geomBdry τ ⊆ geomReal K₁ := by
      intro lam ⟨hlam, v₀, hv₀, hv₀eq⟩
      have hsub_erase : bSupp lam ⊆ τ.erase v₀ := by
        intro v hv
        rw [Finset.mem_erase]
        refine ⟨fun he => ?_, (mem_geomSimp_iff_bSupp hlam.1).mp hlam hv⟩
        have hpos := (Finset.mem_filter.mp hv).2
        rw [he, hv₀eq] at hpos; linarith
      have hsupp_ne : (bSupp lam).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∀ v : V, lam v = 0 := fun v => by
          have hle : lam v ≤ 0 := by
            by_contra hgt
            have : v ∈ bSupp lam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          exact le_antisymm hle (hlam.1.1 v)
        have hsum0 : ∑ v : V, lam v = 0 := Finset.sum_eq_zero fun v _ => h0 v
        linarith [hlam.1.2]
      have herase_ne : (τ.erase v₀).Nonempty := hsupp_ne.mono hsub_erase
      have hmemK₁ : τ.erase v₀ ∈ K₁ := hτfaces (τ.erase v₀) herase_ne (Finset.erase_ssubset hv₀)
      exact (mem_geomReal_iff hlam.1).mpr ⟨τ.erase v₀, hmemK₁, hsub_erase⟩
    have hinter_sub : geomReal K₁ ∩ geomSimp τ ⊆ geomBdry τ := by
      intro lam ⟨hK₁, hτmem⟩
      obtain ⟨s, hsK₁, hsub_s⟩ := (mem_geomReal_iff hτmem.1).mp hK₁
      refine ⟨hτmem, ?_⟩
      by_contra hall
      push Not at hall
      have hτsub : τ ⊆ bSupp lam := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hτmem.1.1 v) (Ne.symm (hall v hv))⟩
      have hτs : τ ⊆ s := hτsub.trans hsub_s
      rcases Finset.mem_union.mp hsK₁ with hsK₀ | hsL
      · exact hnotK τ (by simp) (hK₀down s hsK₀ τ hτne hτs)
      · rw [List.mem_toFinset] at hsL
        obtain ⟨i, hi, his⟩ := List.getElem_of_mem hsL
        have hi' : i < (L ++ [τ]).length := by simp; omega
        have hlen : L.length < (L ++ [τ]).length := by simp
        have hcard_le := hsorted i L.length hi' hlen hi
        rw [List.getElem_append_left hi, his] at hcard_le
        have hget : (L ++ [τ])[L.length]'hlen = τ := by simp
        rw [hget] at hcard_le
        have heq : τ = s := Finset.eq_of_subset_of_card_le hτs hcard_le
        exact hτnotL (heq ▸ hsL)
    -- Every point on `geomBdry τ` maps into `C` under `g₁`!
    have hg₁_bdry : ∀ lam ∈ geomBdry τ, g₁ lam ∈ C := by
      intro lam hlam
      have hmemK₁ := hbdry_sub hlam
      obtain ⟨s, hsK₁, hsub_s⟩ := (mem_geomReal_iff hlam.1.1).mp hmemK₁
      rcases Finset.mem_union.mp hsK₁ with hsK₀ | hsL
      · have hK₀ : lam ∈ geomReal K₀ := (mem_geomReal_iff hlam.1.1).mpr ⟨s, hsK₀, hsub_s⟩
        rw [hg₁_eq lam hK₀]
        exact hbdryC τ (by simp) lam hlam hK₀
      · exact hg₁_C s (List.mem_toFinset.mp hsL) lam ((mem_geomSimp_iff_bSupp hlam.1.1).mpr hsub_s)
    -- Now apply `oneSimpExt`!
    let g₂ := oneSimpExt (geomReal K₁) τ hτne P g₁
    have hK₂eq : geomReal (K₀ ∪ (L ++ [τ]).toFinset) = geomReal K₁ ∪ geomSimp τ := by
      ext lam
      simp only [geomReal, K₁, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        mem_union, mem_iUnion, exists_prop, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨s, (hs | hs | rfl), hmem⟩
        · exact Or.inl ⟨s, Or.inl hs, hmem⟩
        · exact Or.inl ⟨s, Or.inr hs, hmem⟩
        · exact Or.inr hmem
      · rintro (⟨s, (hs | hs), hmem⟩ | hmem)
        · exact ⟨s, Or.inl hs, hmem⟩
        · exact ⟨s, Or.inr (Or.inl hs), hmem⟩
        · exact ⟨τ, Or.inr (Or.inr rfl), hmem⟩
    refine ⟨g₂, ?_, ?_, ?_⟩
    · rw [hK₂eq]
      exact continuousOn_oneSimpExt (isClosed_geomReal K₁) hτne hg₁_cont
        (fun x hx => hCDelta (hg₁_bdry x hx)) hbdry_sub hinter_sub
    · intro lam hlam
      have hK₁ : lam ∈ geomReal K₁ := by
        obtain ⟨s, hs, hmem⟩ := mem_iUnion₂.mp hlam
        exact mem_iUnion₂.mpr ⟨s, Finset.mem_union_left _ hs, hmem⟩
      dsimp only [g₂]
      rw [oneSimpExt_eq_on_A hK₁, hg₁_eq lam hlam]
    · intro s hs lam hlam
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hsL | rfl
      · have hK₁ : lam ∈ geomReal K₁ :=
          mem_iUnion₂.mpr ⟨s, Finset.mem_union_right _ (List.mem_toFinset.mpr hsL), hlam⟩
        dsimp only [g₂]
        rw [oneSimpExt_eq_on_A hK₁]
        exact hg₁_C s hsL lam hlam
      · exact oneSimpExt_maps_into hτne hP hcone hg₁_bdry hlam fun hK₁ =>
          hg₁_bdry lam (hinter_sub ⟨hK₁, hlam⟩)

/-! ### Part 2: Radial contraction on `Q_N \ int(σ₀)` to `∂Q_N * {∞}` -/


/-- Open interior of a Kuhn simplex `(c, π)`: all defining inequalities strict. -/
def intKuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Set (Space n) :=
  {x | (∀ i : Fin n, (c i : ℝ) < x i ∧ x i < (c i : ℝ) + 1) ∧
       (∀ a b : Fin n, a < b → x (π b) - (c (π b) : ℝ) < x (π a) - (c (π a) : ℝ))}

lemma convex_intKuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    Convex ℝ (intKuhnSimp c π) := by
  intro x hx y hy a b ha hb hab
  have hpos : 0 < a ∨ 0 < b := by
    by_contra h; push Not at h; linarith
  refine ⟨fun i => ?_, fun j₁ j₂ hlt => ?_⟩
  · obtain ⟨hx1, hx2⟩ := hx.1 i
    obtain ⟨hy1, hy2⟩ := hy.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hc1 : a * (c i : ℝ) + b * (c i : ℝ) = (c i : ℝ) := by rw [← add_mul, hab, one_mul]
    have hc2 : a * ((c i : ℝ) + 1) + b * ((c i : ℝ) + 1) = (c i : ℝ) + 1 := by
      rw [← add_mul, hab, one_mul]
    constructor
    · rcases hpos with ha' | hb'
      · linarith [mul_lt_mul_of_pos_left hx1 ha', mul_le_mul_of_nonneg_left hy1.le hb]
      · linarith [mul_le_mul_of_nonneg_left hx1.le ha, mul_lt_mul_of_pos_left hy1 hb']
    · rcases hpos with ha' | hb'
      · linarith [mul_lt_mul_of_pos_left hx2 ha', mul_le_mul_of_nonneg_left hy2.le hb]
      · linarith [mul_le_mul_of_nonneg_left hx2.le ha, mul_lt_mul_of_pos_left hy2 hb']
  · have hxj := hx.2 j₁ j₂ hlt; have hyj := hy.2 j₁ j₂ hlt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * (c (π j₁) : ℝ) + b * (c (π j₁) : ℝ) = (c (π j₁) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    have h2 : a * (c (π j₂) : ℝ) + b * (c (π j₂) : ℝ) = (c (π j₂) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    rcases hpos with ha' | hb'
    · linarith [mul_lt_mul_of_pos_left hxj ha', mul_le_mul_of_nonneg_left hyj.le hb]
    · linarith [mul_le_mul_of_nonneg_left hxj.le ha, mul_lt_mul_of_pos_left hyj hb']

/-- Barycenter of the Kuhn simplex `(c, π)`. -/
noncomputable def barycenter {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Space n :=
  WithLp.toLp 2 (fun i : Fin n =>
    (c i : ℝ) + ((n - (π.symm i).val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))

lemma barycenter_mem_intKuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    barycenter c π ∈ intKuhnSimp c π := by
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun i => ?_, fun a b hlt => ?_⟩
  · simp only [barycenter, WithLp.ofLp_toLp]
    have hi : (π.symm i).val < n := (π.symm i).isLt
    have h1 : (0 : ℝ) < ((n - (π.symm i).val : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - (π.symm i).val by omega)
    have h2 : ((n - (π.symm i).val : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show n - (π.symm i).val < n + 1 by omega)
    constructor
    · linarith [div_pos h1 hden]
    · linarith [(div_lt_one hden).mpr h2]
  · simp only [barycenter, WithLp.ofLp_toLp, Equiv.symm_apply_apply, add_sub_cancel_left]
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    have hab : a.val < b.val := hlt
    have hnum : ((n - b.val : ℕ) : ℝ) < ((n - a.val : ℕ) : ℝ) := by
      exact_mod_cast (show n - b.val < n - a.val by omega)
    exact div_lt_div_of_pos_right hnum hden

/-- Moving radially outward (`s ≥ 1`) from `barycenter c π` preserves `∉ intKuhnSimp c π`. -/
lemma ray_out_notMem_intKuhnSimp {n : ℕ} {c : Lat n} {π : Equiv.Perm (Fin n)}
    {x : Space n} (hx : x ∉ intKuhnSimp c π) {s : ℝ} (hs : 1 ≤ s) :
    barycenter c π + s • (x - barycenter c π) ∉ intKuhnSimp c π := by
  intro hy
  have hspos : 0 < s := by linarith
  have hinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hx_eq : x = (1 - s⁻¹) • barycenter c π + s⁻¹ • (barycenter c π + s • (x - barycenter c π)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul, sub_smul, one_smul]
    abel
  apply hx
  rw [hx_eq]
  exact convex_intKuhnSimp c π (barycenter_mem_intKuhnSimp c π) hy (by linarith) (by positivity) (by ring)

/-- Cube gauge relative to an interior point `b₀ ∈ (-N, N)^n`. -/
noncomputable def cubeGauge {n : ℕ} [NeZero n] (N : ℕ) (b₀ : Space n) (x : Space n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n =>
    max ((x i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - x i) / ((N : ℝ) + b₀ i)))

lemma continuous_cubeGauge {n : ℕ} [NeZero n] (N : ℕ) (b₀ : Space n) :
    Continuous (cubeGauge N b₀) := by
  unfold cubeGauge
  have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → Space n → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => s.sup' hs (fun i => f i x)) := by
    intro s hs f hf
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a t _ ih =>
      by_cases ht : t.Nonempty
      · have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
            fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
          funext x; exact Finset.sup'_insert ht (fun i => f i x)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a t)).max
          (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        simpa using hf a (Finset.mem_singleton_self a)
  exact hsup Finset.univ Finset.univ_nonempty _ fun i _ =>
    (((EuclideanSpace.proj i).continuous.sub continuous_const).div_const _).max
      ((continuous_const.sub (EuclideanSpace.proj i).continuous).div_const _)

lemma cubeGauge_pos_of_ne {n : ℕ} [NeZero n] {N : ℕ} {b₀ x : Space n}
    (hb : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ)) (hne : x ≠ b₀) :
    0 < cubeGauge N b₀ x := by
  have hex : ∃ i : Fin n, x i ≠ b₀ i := by
    by_contra hall; push Not at hall
    apply hne; ext i; exact hall i
  obtain ⟨i, hi⟩ := hex
  have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
  have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
  have hlt : 0 < max ((x i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - x i) / ((N : ℝ) + b₀ i)) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact lt_of_lt_of_le (div_pos (by linarith) hpos2) (le_max_right _ _)
    · exact lt_of_lt_of_le (div_pos (by linarith) hpos1) (le_max_left _ _)
  exact lt_of_lt_of_le hlt (Finset.le_sup' (f := fun j : Fin n =>
    max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j))) (Finset.mem_univ i))

lemma cubeGauge_le_one_iff {n : ℕ} [NeZero n] {N : ℕ} {b₀ x : Space n}
    (hb : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ)) :
    cubeGauge N b₀ x ≤ 1 ↔ ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := by
  unfold cubeGauge
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
    have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
    have h1 := (div_le_one hpos1).mp ((le_max_left _ _).trans hi)
    have h2 := (div_le_one hpos2).mp ((le_max_right _ _).trans hi)
    constructor <;> linarith
  · intro h i _
    have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
    have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
    exact max_le ((div_le_one hpos1).mpr (by linarith [(h i).2]))
      ((div_le_one hpos2).mpr (by linarith [(h i).1]))

lemma cubeGauge_scale_eq_one {n : ℕ} [NeZero n] {N : ℕ} {b₀ x : Space n}
    (hb : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ)) (hne : x ≠ b₀) :
    let y := b₀ + (cubeGauge N b₀ x)⁻¹ • (x - b₀)
    (∀ i : Fin n, -(N : ℝ) ≤ y i ∧ y i ≤ (N : ℝ)) ∧
    ∃ i : Fin n, y i = (N : ℝ) ∨ y i = -(N : ℝ) := by
  have hgpos : 0 < cubeGauge N b₀ x := cubeGauge_pos_of_ne hb hne
  have hg_scale : ∀ s : ℝ, 0 < s → cubeGauge N b₀ (b₀ + s • (x - b₀)) = s * cubeGauge N b₀ x := by
    intro s hs
    unfold cubeGauge
    have hterm : ∀ i : Fin n,
        max (((b₀ + s • (x - b₀)) i - b₀ i) / ((N : ℝ) - b₀ i))
            ((b₀ i - (b₀ + s • (x - b₀)) i) / ((N : ℝ) + b₀ i)) =
        s * max ((x i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - x i) / ((N : ℝ) + b₀ i)) := by
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [mul_max_of_nonneg _ _ hs.le]
      congr 1 <;> ring
    simp_rw [hterm]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i hi
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j : Fin n =>
        max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j))) hi) hs.le
    · obtain ⟨i₀, hi₀, hi₀eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin n => max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j)))
      rw [hi₀eq]
      exact Finset.le_sup' (f := fun j : Fin n =>
        s * max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j))) hi₀
  intro y
  have hy1 : cubeGauge N b₀ y = 1 := by
    dsimp only [y]
    rw [hg_scale _ (inv_pos.mpr hgpos), inv_mul_cancel₀ hgpos.ne']
  refine ⟨(cubeGauge_le_one_iff hb).mp hy1.le, ?_⟩
  obtain ⟨i, _, hieq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n => max ((y j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - y j) / ((N : ℝ) + b₀ j)))
  have hi1 : max ((y i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - y i) / ((N : ℝ) + b₀ i)) = 1 :=
    hieq.symm.trans hy1
  have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
  have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
  rcases max_choice ((y i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - y i) / ((N : ℝ) + b₀ i)) with hm | hm
  · rw [hm] at hi1
    have := (div_eq_one_iff_eq hpos1.ne').mp hi1
    exact ⟨i, Or.inl (by linarith)⟩
  · rw [hm] at hi1
    have := (div_eq_one_iff_eq hpos2.ne').mp hi1
    exact ⟨i, Or.inr (by linarith)⟩


-- GLUE_START
section Assembly

open Set Filter Metric Topology
open OMA.S_mo_115427

/-! ### Helper lemmas for assembly -/

private lemma exists_pos_ball_subset_of_isCompact {n : ℕ} {C O : Set (Space n)}
    (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ball x δ ⊆ O := by
  classical
  by_cases hne : C.Nonempty
  · have hrad : ∀ x : C, ∃ r : ℝ, 0 < r ∧ ball x.1 r ⊆ O := fun x =>
      Metric.isOpen_iff.mp hO x.1 (hCO x.2)
    choose r hr_pos hr_sub using hrad
    have hcov : C ⊆ ⋃ x : C, ball x.1 (r x / 2) := fun y hy =>
      mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by have := hr_pos ⟨y, hy⟩; positivity)⟩
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => ball x.1 (r x / 2))
      (fun _ => isOpen_ball) hcov
    obtain ⟨y₀, hy₀⟩ := hne
    have hsne : s.Nonempty := by
      obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hs hy₀); exact ⟨x, hx⟩
    let δ := s.inf' hsne (fun x => r x / 2)
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hsne).mpr fun x _ => by
      have := hr_pos x; positivity
    refine ⟨δ, hδpos, fun y hy z hz => ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hs hy)
    have hδle : δ ≤ r x / 2 := Finset.inf'_le (fun x => r x / 2) hx
    have hzy : dist z y < δ := Metric.mem_ball.mp hz
    have hyx' : dist y x.1 < r x / 2 := Metric.mem_ball.mp hyx
    have hzx : dist z x.1 < r x := by
      calc dist z x.1 ≤ dist z y + dist y x.1 := dist_triangle z y x.1
        _ < δ + r x / 2 := add_lt_add hzy hyx'
        _ ≤ r x / 2 + r x / 2 := by linarith
        _ = r x := by ring
    exact hr_sub x (Metric.mem_ball.mpr hzx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩

private lemma exists_sorted_list_of_finset {α : Type*} [DecidableEq α]
    (f : α → ℕ) (S : Finset α) :
    ∃ L : List α, L.Nodup ∧ L.toFinset = S ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        f (L[i]'hi) ≤ f (L[j]'hj) := by
  classical
  have haux : ∀ k : ℕ, ∀ S : Finset α, S.card = k →
      ∃ L : List α, L.Nodup ∧ L.toFinset = S ∧
        ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
          f (L[i]'hi) ≤ f (L[j]'hj) := by
    intro k
    induction k with
    | zero =>
      intro S hS
      rw [Finset.card_eq_zero.mp hS]
      exact ⟨[], List.nodup_nil, rfl, fun _ _ hi => by simp at hi⟩
    | succ k ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S f hSne
      have hcard' : (S.erase a).card = k := by rw [Finset.card_erase_of_mem haS, hS]; omega
      obtain ⟨L, hnd, hto, hsort⟩ := ih (S.erase a) hcard'
      have haL : a ∉ L := fun h => by
        have := List.mem_toFinset.mpr h; rw [hto] at this
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨a :: L, List.nodup_cons.mpr ⟨haL, hnd⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, hto, Finset.insert_erase haS]
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hmem : L[j]'(by simp at hj; omega) ∈ S.erase a := by
              rw [← hto]; exact List.mem_toFinset.mpr (List.getElem_mem _)
            exact hamin _ (Finset.mem_of_mem_erase hmem)
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact hsort i j (by simp at hi; omega) (by simp at hj; omega) (by omega)
  exact haux S.card S rfl

private lemma dist_le_sqrt_of_coord_le_one {n : ℕ} {x y : Space n}
    (h : ∀ i : Fin n, |x i - y i| ≤ 1) : dist x y ≤ Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, dist (x i) (y i) ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [Real.dist_eq]
        have hi := h i
        nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
    _ = (n : ℝ) := by simp

private lemma kuhnSimp_diam_le {n : ℕ} {c : Lat n} {π : Equiv.Perm (Fin n)} {x y : Space n}
    (hx : x ∈ kuhnSimp c π) (hy : y ∈ kuhnSimp c π) : dist x y ≤ Real.sqrt (n : ℝ) := by
  apply dist_le_sqrt_of_coord_le_one
  intro i
  have h1 := hx.1 i; have h2 := hy.1 i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Cube lattice vertices and simplicial complex types -/

/-- Lattice box `[-N, N]^n ∩ ℤⁿ`. -/
noncomputable def boxLat (n N : ℕ) : Finset (Lat n) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)

lemma mem_boxLat {n N : ℕ} {v : Lat n} :
    v ∈ boxLat n N ↔ ∀ i : Fin n, -(N : ℤ) ≤ v i ∧ v i ≤ (N : ℤ) := by
  simp [boxLat]

/-- Top Kuhn simplices inside `[-N, N]^n`. -/
noncomputable def topQ (n N : ℕ) : Finset (KuhnIdx n) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Ico (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ

lemma mem_topQ {n N : ℕ} {σ : KuhnIdx n} :
    σ ∈ topQ n N ↔ ∀ i : Fin n, -(N : ℤ) ≤ σ.1 i ∧ σ.1 i < (N : ℤ) := by
  simp [topQ]

lemma kuhnSet_subset_boxLat {n N : ℕ} {σ : KuhnIdx n} (hσ : σ ∈ topQ n N) :
    kuhnSet σ.1 σ.2 ⊆ boxLat n N := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  rw [mem_boxLat]
  intro i
  have hci := (mem_topQ.mp hσ) i
  simp only [kuhnVert]
  split_ifs <;> omega

abbrev BoxVert (n N : ℕ) := {v : Lat n // v ∈ boxLat n N}
abbrev VertS (n N : ℕ) := Option (BoxVert n N)
abbrev VertY (n N : ℕ) := Option (Option (BoxVert n N))

/-- Canonical embedding `Δ(VertS) → Δ(VertY)`: `none ↦ 0`, `some u ↦ lam u`. -/
def liftΔ {n N : ℕ} (lam : VertS n N → ℝ) : VertY n N → ℝ :=
  fun w => match w with
    | none => 0
    | some u => lam u

lemma continuous_liftΔ {n N : ℕ} : Continuous (liftΔ (n := n) (N := N)) := by
  rw [continuous_pi_iff]
  rintro (_ | u)
  · exact continuous_const
  · exact continuous_apply u

lemma liftΔ_mem_Delta {n N : ℕ} {lam : VertS n N → ℝ} (hlam : lam ∈ Delta (VertS n N)) :
    liftΔ lam ∈ Delta (VertY n N) := by
  refine ⟨fun w => by cases w with | none => exact le_rfl | some u => exact hlam.1 u, ?_⟩
  rw [Fintype.sum_option]
  simp [liftΔ, hlam.2]

/-- Lift a lattice finset inside `boxLat n N` to a finset of `VertS n N`. -/
def liftLat {n N : ℕ} (S : Finset (Lat n)) (hS : S ⊆ boxLat n N) : Finset (VertS n N) :=
  S.attach.image fun v => some ⟨v.1, hS v.2⟩

lemma mem_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} {u : VertS n N} :
    u ∈ liftLat S hS ↔ ∃ (v : BoxVert n N), u = some v ∧ v.1 ∈ S := by
  unfold liftLat
  simp only [Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨⟨v, hS hv⟩, rfl, hv⟩
  · rintro ⟨⟨v, hvB⟩, rfl, hvS⟩; exact ⟨⟨v, hvS⟩, rfl⟩

lemma card_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} :
    (liftLat S hS).card = S.card := by
  unfold liftLat
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  have h1 : (⟨a.1, hS a.2⟩ : BoxVert n N) = ⟨b.1, hS b.2⟩ := Option.some.inj h
  exact Subtype.ext (congrArg (Subtype.val : BoxVert n N → Lat n) h1)

lemma none_notMem_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} :
    (none : VertS n N) ∉ liftLat S hS := by
  rw [mem_liftLat]; rintro ⟨_, h, _⟩; exact Option.some_ne_none _ h.symm

/-- Lift a `VertS` finset containing no `none` down to `Finset (Lat n)`. -/
def unliftLat {n N : ℕ} (τ : Finset (VertS n N)) : Finset (Lat n) :=
  τ.biUnion fun u => match u with | none => ∅ | some v => {v.1}

lemma mem_unliftLat {n N : ℕ} {τ : Finset (VertS n N)} {v : Lat n} :
    v ∈ unliftLat τ ↔ ∃ hv : v ∈ boxLat n N, (some ⟨v, hv⟩ : VertS n N) ∈ τ := by
  simp only [unliftLat, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, hv⟩
    cases u with
    | none => simp at hv
    | some w =>
      simp only [Finset.mem_singleton] at hv
      subst hv; exact ⟨w.2, hu⟩
  · rintro ⟨hv, hmem⟩
    exact ⟨some ⟨v, hv⟩, hmem, Finset.mem_singleton_self _⟩

lemma unliftLat_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} :
    unliftLat (liftLat S hS) = S := by
  ext v; rw [mem_unliftLat]
  constructor
  · rintro ⟨hv, hmem⟩; obtain ⟨w, hw, hwS⟩ := mem_liftLat.mp hmem
    have : w.1 = v := congrArg Subtype.val (Option.some.inj hw).symm
    exact this ▸ hwS
  · intro hv; exact ⟨hS hv, mem_liftLat.mpr ⟨⟨v, hS hv⟩, rfl, hv⟩⟩

lemma card_unliftLat_eq {n N : ℕ} {τ : Finset (VertS n N)} (hnone : none ∉ τ) :
    (unliftLat τ).card = τ.card := by
  have heq : τ = liftLat (unliftLat τ) (fun v hv => (mem_unliftLat.mp hv).1) := by
    ext u
    rw [mem_liftLat]
    cases u with
    | none => simp [hnone]
    | some v =>
      constructor
      · intro h; exact ⟨v, rfl, mem_unliftLat.mpr ⟨v.2, h⟩⟩
      · rintro ⟨w, hw, hw'⟩
        have : w = v := (Option.some.inj hw).symm
        subst this
        exact (mem_unliftLat.mp hw').2
  conv_rhs => rw [heq]
  exact card_liftLat.symm

lemma subset_liftLat_iff {n N : ℕ} {τ : Finset (VertS n N)} {S : Finset (Lat n)}
    {hS : S ⊆ boxLat n N} :
    τ ⊆ liftLat S hS ↔ none ∉ τ ∧ unliftLat τ ⊆ S := by
  constructor
  · intro h
    refine ⟨fun h0 => none_notMem_liftLat (h h0), fun v hv => ?_⟩
    obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
    obtain ⟨w, hw, hwS⟩ := mem_liftLat.mp (h hmem)
    have : w.1 = v := congrArg Subtype.val (Option.some.inj hw).symm
    exact this ▸ hwS
  · rintro ⟨hnone, hsub⟩ u hu
    cases u with
    | none => exact absurd hu hnone
    | some v =>
      rw [mem_liftLat]
      exact ⟨v, rfl, hsub (mem_unliftLat.mpr ⟨v.2, hu⟩)⟩

/-- `S` lies on a single boundary face of `[-N, N]^n`. -/
def OnOneBdryFace {n : ℕ} (N : ℕ) (S : Finset (Lat n)) : Prop :=
  ∃ i : Fin n, (∀ v ∈ S, v i = (N : ℤ)) ∨ (∀ v ∈ S, v i = -(N : ℤ))


/-! ### Top-level simplicial complexes and modular lemmas for unit-grid proof -/

/-- Lifted vertex set of a top Kuhn simplex in `topQ n N`. -/
abbrev liftKuhn {n N : ℕ} (σ : KuhnIdx n) (hσ : σ ∈ topQ n N) : Finset (VertS n N) :=
  liftLat (kuhnSet σ.1 σ.2) (kuhnSet_subset_boxLat hσ)

open scoped Classical

/-- Subcomplex `K₀` of faces of `White` and boundary-cone faces. -/
noncomputable abbrev K0Cplx (n N : ℕ) (White : Finset (KuhnIdx n)) : Finset (Finset (VertS n N)) :=
  Finset.univ.filter fun τ : Finset (VertS n N) =>
    τ.Nonempty ∧
    ((none ∉ τ ∧ ∃ σ ∈ White, unliftLat τ ⊆ kuhnSet σ.1 σ.2) ∨
     (none ∈ τ ∧ OnOneBdryFace N (unliftLat τ) ∧
       (τ.erase none = ∅ ∨ ∃ σ ∈ White, unliftLat τ ⊆ kuhnSet σ.1 σ.2)))

/-- Full complex `S_all` = `K₀` plus all faces of `Black`. -/
noncomputable abbrev SAllCplx (n N : ℕ) (Black : Finset (KuhnIdx n)) : Finset (Finset (VertS n N)) :=
  K0Cplx n N (topQ n N \ Black) ∪
    Finset.univ.filter fun τ : Finset (VertS n N) =>
      τ.Nonempty ∧ none ∉ τ ∧ ∃ σ ∈ Black, unliftLat τ ⊆ kuhnSet σ.1 σ.2

/-- Target complex `Z` = `K₀` plus all non-infinite faces of `S_all` of cardinality ≤ `n`. -/
noncomputable abbrev ZCplx (n N : ℕ) (Black : Finset (KuhnIdx n)) : Finset (Finset (VertS n N)) :=
  K0Cplx n N (topQ n N \ Black) ∪
    (SAllCplx n N Black).filter fun τ : Finset (VertS n N) => τ.Nonempty ∧ none ∉ τ ∧ τ.card ≤ n

/-- Cone target set in `Δ(VertY n N)`. -/
def ConeCSet (n N : ℕ) (White : Finset (KuhnIdx n)) : Set (VertY n N → ℝ) :=
  {μ ∈ Delta (VertY n N) |
    μ (some none) = 0 ∧
    ∃ S : Finset (Lat n), S.card ≤ n - 1 ∧
      (∃ σ ∈ White, S ⊆ kuhnSet σ.1 σ.2) ∧
      ∀ v : BoxVert n N, 0 < μ (some (some v)) → v.1 ∈ S}

/-- Canonical barycentric embedding `embedPhi : Space n → (VertS n N → ℝ)`. -/
noncomputable abbrev embedPhi (n N : ℕ) [NeZero n] (y : Space n) : VertS n N → ℝ :=
  fun u => match u with | none => 0 | some v => phi v.1 y

private lemma continuous_embedPhi (n N : ℕ) [NeZero n] : Continuous (embedPhi n N) := by
  rw [continuous_pi_iff]
  rintro (_ | v)
  · exact continuous_const
  · exact continuous_phi v.1

private lemma K0Cplx_down {n N : ℕ} {White : Finset (KuhnIdx n)} :
    ∀ s ∈ K0Cplx n N White, ∀ η : Finset (VertS n N), η.Nonempty → η ⊆ s → η ∈ K0Cplx n N White := by
  classical
  intro s hs η hηne hηs
  simp only [K0Cplx, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  refine ⟨hηne, ?_⟩
  have hunlift : unliftLat η ⊆ unliftLat s := fun v hv => by
    obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
    exact mem_unliftLat.mpr ⟨hvB, hηs hmem⟩
  rcases hs.2 with ⟨hnone, σ, hσ, hsub⟩ | ⟨_, hface, hrest⟩
  · exact Or.inl ⟨fun h => hnone (hηs h), σ, hσ, hunlift.trans hsub⟩
  · by_cases h0 : none ∈ η
    · right
      refine ⟨h0, ?_, ?_⟩
      · obtain ⟨i, hi | hi⟩ := hface
        · exact ⟨i, Or.inl fun v hv => hi v (hunlift hv)⟩
        · exact ⟨i, Or.inr fun v hv => hi v (hunlift hv)⟩
      · rcases hrest with hemp | ⟨σ, hσ, hsub⟩
        · left
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro u hu
          have : u ∈ s.erase none := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hηs (Finset.mem_of_mem_erase hu)⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        · exact Or.inr ⟨σ, hσ, hunlift.trans hsub⟩
    · left
      refine ⟨h0, ?_⟩
      rcases hrest with hemp | ⟨σ, hσ, hsub⟩
      · exfalso
        obtain ⟨u, hu⟩ := hηne
        have hne : u ≠ none := fun h => h0 (h ▸ hu)
        have : u ∈ s.erase none := Finset.mem_erase.mpr ⟨hne, hηs hu⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · exact ⟨σ, hσ, hunlift.trans hsub⟩

/-- Lemma 1: Spanning-tree collapse retraction `r : |S_all \ {σ₀}| → |Z|` fixing `|K₀|`. -/
private lemma exists_collapse_retraction {n N : ℕ} (hn : 2 ≤ n)
    (Black : Finset (KuhnIdx n)) (hBlack_sub : Black ⊆ topQ n N)
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ))
    (L_B : List (KuhnIdx n)) (hLB_nd : L_B.Nodup) (hLB_to : L_B.toFinset = Black)
    (hLB_len_pos : 0 < L_B.length)
    (hLB_tree : ∀ (j : ℕ) (hj : j < L_B.length), 0 < j →
      ∃ p, ∃ hp : p < j, FacetAdj (L_B[p]'(hp.trans hj)) (L_B[j]'hj)) :
    let σ₀ := L_B[0]'hLB_len_pos
    have hσ₀_Black : σ₀ ∈ Black := by
      rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
    ∃ r : (VertS n N → ℝ) → (VertS n N → ℝ),
      Continuous r ∧
      (∀ lam ∈ Delta (VertS n N), r lam ∈ Delta (VertS n N)) ∧
      (∀ lam ∈ geomReal (K0Cplx n N (topQ n N \ Black)), r lam = lam) ∧
      (∀ lam ∈ geomReal ((SAllCplx n N Black).erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black))),
        r lam ∈ geomReal (ZCplx n N Black)) := by
  classical
  have hn_pos : 0 < n := by omega
  let White : Finset (KuhnIdx n) := topQ n N \ Black
  let K₀ := K0Cplx n N White
  let S_all := SAllCplx n N Black
  let σ₀ := L_B[0]'hLB_len_pos
  have hσ₀_Black : σ₀ ∈ Black := by
    rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
  have hcollapse : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ L_B.length,
      ∃ (r : (VertS n N → ℝ) → (VertS n N → ℝ)) (Bad : Finset (Finset (VertS n N))),
        Continuous r ∧
        (∀ lam ∈ Delta (VertS n N), r lam ∈ Delta (VertS n N)) ∧
        (∀ lam ∈ geomReal K₀, r lam = lam) ∧
        (∀ (j : ℕ) (hj : j < k),
          liftKuhn (L_B[j]'(hj.trans_le hk))
            (hBlack_sub (by rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem _))) ∈ Bad) ∧
        (∀ τ ∈ Bad, ∀ σ ∈ Black, unliftLat τ ⊆ kuhnSet σ.1 σ.2 →
          ∃ (j : ℕ) (hj : j < k), L_B[j]'(hj.trans_le hk) = σ) ∧
        (∀ lam ∈ geomReal (S_all.erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black))),
          r lam ∈ geomReal (S_all \ Bad)) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkle
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨id, {liftKuhn σ₀ (hBlack_sub hσ₀_Black)}, continuous_id,
          fun _ h => h, fun _ _ => rfl, ?_, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0; exact Finset.mem_singleton_self _
        · intro τ hτ σ _ hsub
          rw [Finset.mem_singleton] at hτ; subst hτ
          rw [unliftLat_liftLat] at hsub
          have heq : kuhnSet σ₀.1 σ₀.2 = kuhnSet σ.1 σ.2 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_kuhnSet, card_kuhnSet])
          exact ⟨0, Nat.zero_lt_one, Prod.ext (kuhnSet_injective heq).1 (kuhnSet_injective heq).2⟩
        · intro lam hlam
          have heq : S_all \ {liftKuhn σ₀ (hBlack_sub hσ₀_Black)} =
              S_all.erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black)) := by
            ext s; rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase, and_comm]
          rw [heq]; exact hlam
      · obtain ⟨r₁, Bad₁, hr₁_cont, hr₁_Delta, hr₁_fix, hr₁_in, hr₁_cof, hr₁_maps⟩ :=
          ih (by omega) (by omega)
        have hkj : k < L_B.length := by omega
        let σ_k := L_B[k]'hkj
        have hσk_Black : σ_k ∈ Black := by
          rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hkj)
        have hσk_top : σ_k ∈ topQ n N := hBlack_sub hσk_Black
        obtain ⟨p, hp, hpadj⟩ := hLB_tree k hkj (by omega)
        let σ_p := L_B[p]'(hp.trans hkj)
        have hσp_Black : σ_p ∈ Black := by
          rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem (hp.trans hkj))
        have hσp_top : σ_p ∈ topQ n N := hBlack_sub hσp_Black
        have hF_sub_box : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ boxLat n N :=
          Finset.inter_subset_right.trans (kuhnSet_subset_boxLat hσk_top)
        let F_k : Finset (VertS n N) := liftLat (kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2) hF_sub_box
        have hFk_card : F_k.card = n := by rw [card_liftLat]; exact hpadj
        have hFk_ne : F_k.Nonempty := Finset.card_pos.mp (by omega)
        have hFk_sub_k : F_k ⊆ liftKuhn σ_k hσk_top := by
          rw [subset_liftLat_iff]
          exact ⟨none_notMem_liftLat, by rw [unliftLat_liftLat]; exact Finset.inter_subset_right⟩
        have hdiff_card : (liftKuhn σ_k hσk_top \ F_k).card = 1 := by
          rw [Finset.card_sdiff_of_subset hFk_sub_k, card_liftLat, card_kuhnSet, hFk_card]
          omega
        obtain ⟨a_k, ha_k_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have ha_k_mem : a_k ∈ liftKuhn σ_k hσk_top :=
          (Finset.mem_sdiff.mp (ha_k_eq ▸ Finset.mem_singleton_self a_k)).1
        have ha_k_not : a_k ∉ F_k :=
          (Finset.mem_sdiff.mp (ha_k_eq ▸ Finset.mem_singleton_self a_k)).2
        have hinsert_eq : insert a_k F_k = liftKuhn σ_k hσk_top := by
          ext u
          rw [Finset.mem_insert]
          constructor
          · rintro (rfl | hu)
            · exact ha_k_mem
            · exact hFk_sub_k hu
          · intro hu
            by_cases hF : u ∈ F_k
            · exact Or.inr hF
            · left
              have : u ∈ liftKuhn σ_k hσk_top \ F_k := Finset.mem_sdiff.mpr ⟨hu, hF⟩
              rw [ha_k_eq, Finset.mem_singleton] at this; exact this
        -- Exact characterization of the two Kuhn cofaces of F_k!
        have hFk_cofaces : ∀ σ : KuhnIdx n,
            kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ kuhnSet σ.1 σ.2 →
            σ = σ_k ∨ σ = σ_p := by
          intro σ hsub
          obtain ⟨v_k, hv_k_eq, hv_k_mem⟩ := mem_liftLat.mp ha_k_mem
          obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hv_k_mem
          have hFeq_lat : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 =
              (kuhnSet σ_k.1 σ_k.2).erase (kuhnVert σ_k.1 σ_k.2 k₁) := by
            apply Finset.eq_of_subset_of_card_le
            · intro v hv
              rw [Finset.mem_erase]
              refine ⟨fun he => ?_, (Finset.mem_inter.mp hv).2⟩
              have hv_in_F : (some v_k : VertS n N) ∈ F_k := by
                rw [mem_liftLat]; exact ⟨v_k, rfl, by rw [← hk₁, ← he]; exact hv⟩
              exact ha_k_not (hv_k_eq ▸ hv_in_F)
            · have hmem : kuhnVert σ_k.1 σ_k.2 k₁ ∈ kuhnSet σ_k.1 σ_k.2 :=
                Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩
              rw [Finset.card_erase_of_mem hmem, card_kuhnSet, hpadj]; omega
          have hσp_ne_k : σ_p ≠ σ_k := fun he => by
            have := (List.Nodup.getElem_inj_iff hLB_nd).mp he; omega
          have hσp_eq : σ_p = adjMove hn_pos σ_k k₁ :=
            (kuhn_facet_unique_neighbor hn_pos σ_k σ_p k₁ (hFeq_lat ▸ Finset.inter_subset_left)).resolve_left hσp_ne_k
          rcases kuhn_facet_unique_neighbor hn_pos σ_k σ k₁ (hFeq_lat ▸ hsub) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hσp_eq.symm
        have hFk_not_K₀ : ∀ s ∈ K₀, ¬ F_k ⊆ s := by
          intro s hs hsub
          simp only [K₀, K0Cplx, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hunlift : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ unliftLat s := by
            rw [← unliftLat_liftLat (hS := hF_sub_box)]
            intro v hv
            obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
            exact mem_unliftLat.mpr ⟨hvB, hsub hmem⟩
          rcases hs.2 with ⟨_, σ, hσW, hsubW⟩ | ⟨_, hface, _⟩
          · rcases hFk_cofaces σ (hunlift.trans hsubW) with rfl | rfl
            · exact (Finset.mem_sdiff.mp hσW).2 hσk_Black
            · exact (Finset.mem_sdiff.mp hσW).2 hσp_Black
          · obtain ⟨u, hu⟩ := hFk_ne
            obtain ⟨v, _, hvF⟩ := mem_liftLat.mp hu
            have hvk : v.1 ∈ kuhnSet σ_k.1 σ_k.2 := (Finset.mem_inter.mp hvF).2
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hvk
            obtain ⟨i, hi | hi⟩ := hface
            · have heq := hi v.1 (hunlift hvF)
              have hint := hBlack_int σ_k hσk_Black i
              have := congrFun hr i
              simp only [kuhnVert] at this; split_ifs at this <;> omega
            · have heq := hi v.1 (hunlift hvF)
              have hint := hBlack_int σ_k hσk_Black i
              have := congrFun hr i
              simp only [kuhnVert] at this; split_ifs at this <;> omega
        have hFk_unique_coface : ∀ s ∈ S_all \ Bad₁, F_k ⊆ s → s ⊆ insert a_k F_k := by
          intro s hs hFsub
          have hs_all := (Finset.mem_sdiff.mp hs).1
          have hs_notBad := (Finset.mem_sdiff.mp hs).2
          rcases Finset.mem_union.mp hs_all with hsK₀ | hsB
          · exact absurd hFsub (hFk_not_K₀ s hsK₀)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsB
            obtain ⟨_, hnone, σ, _, hsubσ⟩ := hsB
            have hunlift : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ kuhnSet σ.1 σ.2 := by
              intro v hv
              have hvF : (some ⟨v, hF_sub_box hv⟩ : VertS n N) ∈ F_k :=
                mem_liftLat.mpr ⟨⟨v, hF_sub_box hv⟩, rfl, hv⟩
              exact hsubσ (mem_unliftLat.mpr ⟨hF_sub_box hv, hFsub hvF⟩)
            rcases hFk_cofaces σ hunlift with rfl | rfl
            · rw [hinsert_eq, subset_liftLat_iff]; exact ⟨hnone, hsubσ⟩
            · have hs_sub_p : s ⊆ liftKuhn σ_p hσp_top := subset_liftLat_iff.mpr ⟨hnone, hsubσ⟩
              have hcard_le : s.card ≤ n + 1 :=
                (Finset.card_le_card hs_sub_p).trans (by rw [card_liftLat, card_kuhnSet])
              have hcard_ge : n ≤ s.card := by have := Finset.card_le_card hFsub; omega
              by_cases hsn : s.card = n
              · have heq : s = F_k := (Finset.eq_of_subset_of_card_le hFsub (by omega)).symm
                rw [heq]; exact Finset.subset_insert _ _
              · exfalso
                have heq : s = liftKuhn σ_p hσp_top :=
                  Finset.eq_of_subset_of_card_le hs_sub_p (by rw [card_liftLat, card_kuhnSet]; omega)
                exact hs_notBad (heq ▸ hr₁_in p hp)
        let Bad₂ := insert (liftKuhn σ_k hσk_top) (insert F_k Bad₁)
        let r₂ := collapseStep F_k hFk_ne a_k ∘ r₁
        have hnot_Bad₂_of_horn : ∀ η : Finset (VertS n N),
            η ⊆ liftKuhn σ_k hσk_top → ¬ F_k ⊆ η → η ∉ Bad₂ := by
          intro η hηsub hηnotF hbad
          rcases Finset.mem_insert.mp hbad with heq | hbad
          · exact hηnotF (heq ▸ hFk_sub_k)
          · rcases Finset.mem_insert.mp hbad with heq | hbad
            · exact hηnotF (heq ▸ le_rfl)
            · obtain ⟨j, hj, hjeq⟩ := hr₁_cof η hbad σ_k hσk_Black (subset_liftLat_iff.mp hηsub).2
              have := (List.Nodup.getElem_inj_iff hLB_nd).mp hjeq; omega
        refine ⟨r₂, Bad₂, (continuous_collapseStep F_k hFk_ne a_k).comp hr₁_cont,
          fun lam hlam => collapseStep_mem_Delta F_k hFk_ne a_k ha_k_not (hr₁_Delta lam hlam),
          ?_, ?_, ?_, ?_⟩
        · intro lam hlam
          dsimp only [r₂, Function.comp_apply]
          rw [hr₁_fix lam hlam]
          obtain ⟨s, hsK₀, hlam_s⟩ := mem_iUnion₂.mp hlam
          have hnot : ¬ F_k ⊆ bSupp lam := fun hsub =>
            hFk_not_K₀ s hsK₀ (hsub.trans ((mem_geomSimp_iff_bSupp hlam_s.1).mp hlam_s))
          exact collapseStep_eq_self_of_not_subset F_k hFk_ne a_k hlam_s.1 hnot
        · intro j hj
          by_cases hjk : j < k
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hr₁_in j hjk))
          · have hjeq : j = k := by omega
            subst hjeq; exact Finset.mem_insert_self _ _
        · intro τ hτ σ hσB hsub
          rcases Finset.mem_insert.mp hτ with rfl | hτ
          · rw [unliftLat_liftLat] at hsub
            have heq : kuhnSet σ_k.1 σ_k.2 = kuhnSet σ.1 σ.2 :=
              Finset.eq_of_subset_of_card_le hsub (by rw [card_kuhnSet, card_kuhnSet])
            exact ⟨k, Nat.lt_succ_self k, Prod.ext (kuhnSet_injective heq).1 (kuhnSet_injective heq).2⟩
          · rcases Finset.mem_insert.mp hτ with rfl | hτ
            · rw [unliftLat_liftLat] at hsub
              rcases hFk_cofaces σ hsub with rfl | rfl
              · exact ⟨k, Nat.lt_succ_self k, rfl⟩
              · exact ⟨p, hp.trans (Nat.lt_succ_self k), rfl⟩
            · obtain ⟨j, hj, hjeq⟩ := hr₁_cof τ hτ σ hσB hsub
              exact ⟨j, hj.trans (Nat.lt_succ_self k), hjeq⟩
        · intro lam hlam
          have hr1_mem := hr₁_maps lam hlam
          obtain ⟨s, hs, hr1_s⟩ := mem_iUnion₂.mp hr1_mem
          have hr1_Delta := hr1_s.1
          have hr2_Delta := collapseStep_mem_Delta F_k hFk_ne a_k ha_k_not hr1_Delta
          dsimp only [r₂, Function.comp_apply]
          have hsupp_ne : ∀ μ : VertS n N → ℝ, μ ∈ Delta (VertS n N) → (bSupp μ).Nonempty := by
            intro μ hμ; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have h0 : ∀ v, μ v = 0 := fun v => le_antisymm (by
              by_contra hpos
              have : v ∈ bSupp μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hpos⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this) (hμ.1 v)
            linarith [hμ.2, Finset.sum_eq_zero (s := Finset.univ) fun v _ => h0 v]
          by_cases hFsub : F_k ⊆ bSupp (r₁ lam)
          · have hs_sub : s ⊆ insert a_k F_k :=
              hFk_unique_coface s hs (hFsub.trans ((mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s))
            have hsupp_sub : bSupp (r₁ lam) ⊆ insert a_k F_k :=
              ((mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s).trans hs_sub
            obtain ⟨hhorn_sub, hhorn_notF⟩ := collapseStep_supp_horn F_k hFk_ne a_k hsupp_sub
            let η := bSupp (collapseStep F_k hFk_ne a_k (r₁ lam))
            have hη_sub_k : η ⊆ liftKuhn σ_k hσk_top := hinsert_eq ▸ hhorn_sub
            have hη_in_all : η ∈ S_all := Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hsupp_ne _ hr2_Delta, (subset_liftLat_iff.mp hη_sub_k).1,
                σ_k, hσk_Black, (subset_liftLat_iff.mp hη_sub_k).2⟩)
            exact (mem_geomReal_iff hr2_Delta).mpr
              ⟨η, Finset.mem_sdiff.mpr ⟨hη_in_all, hnot_Bad₂_of_horn η hη_sub_k hhorn_notF⟩, le_rfl⟩
          · rw [collapseStep_eq_self_of_not_subset F_k hFk_ne a_k hr1_Delta hFsub]
            by_cases hsB2 : s ∈ Bad₂
            · have hs_sub_k : s ⊆ liftKuhn σ_k hσk_top := by
                rcases Finset.mem_insert.mp hsB2 with rfl | hrest
                · exact le_rfl
                · rcases Finset.mem_insert.mp hrest with rfl | hbad1
                  · exact hFk_sub_k
                  · exact absurd hbad1 (Finset.mem_sdiff.mp hs).2
              let η := bSupp (r₁ lam)
              have hη_sub_k : η ⊆ liftKuhn σ_k hσk_top :=
                ((mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s).trans hs_sub_k
              have hη_in_all : η ∈ S_all := Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hsupp_ne _ hr1_Delta, (subset_liftLat_iff.mp hη_sub_k).1,
                  σ_k, hσk_Black, (subset_liftLat_iff.mp hη_sub_k).2⟩)
              exact (mem_geomReal_iff hr1_Delta).mpr
                ⟨η, Finset.mem_sdiff.mpr ⟨hη_in_all, hnot_Bad₂_of_horn η hη_sub_k hFsub⟩, le_rfl⟩
            · exact (mem_geomReal_iff hr1_Delta).mpr
                ⟨s, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hsB2⟩,
                  (mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s⟩
  obtain ⟨r, Bad, hr_cont, hr_Delta, hr_fix, hr_allB, hr_cof, hr_maps⟩ :=
    hcollapse L_B.length hLB_len_pos le_rfl
  -- Z := S_all \ Bad has NO (n+1)-vertex black simplex; every face in Z \ K₀ has card ≤ n!
  let Z_raw : Finset (Finset (VertS n N)) := S_all \ Bad
  -- Close Z_raw downward under nonempty subsets (only adds smaller faces of card ≤ n)
  let Z : Finset (Finset (VertS n N)) := ZCplx n N Black
  have hZ_sup : Z_raw ⊆ Z := by
    intro τ hτ
    have hτ_all := (Finset.mem_sdiff.mp hτ).1
    have hτ_notBad := (Finset.mem_sdiff.mp hτ).2
    rcases Finset.mem_union.mp hτ_all with hK₀ | hB
    · exact Finset.mem_union_left _ hK₀
    · apply Finset.mem_union_right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      obtain ⟨hτne, hnone, σ, hσB, hsub⟩ := hB
      refine ⟨hτ_all, hτne, hnone, ?_⟩
      have hsub_lift : τ ⊆ liftKuhn σ (hBlack_sub hσB) := subset_liftLat_iff.mpr ⟨hnone, hsub⟩
      have hcard_le : τ.card ≤ n + 1 :=
        (Finset.card_le_card hsub_lift).trans (by rw [card_liftLat, card_kuhnSet])
      by_contra hgt
      have hcard_eq : τ.card = n + 1 := by omega
      have hτeq : τ = liftKuhn σ (hBlack_sub hσB) :=
        Finset.eq_of_subset_of_card_le hsub_lift (by rw [card_liftLat, card_kuhnSet, hcard_eq])
      have hσL : σ ∈ L_B := List.mem_toFinset.mp (hLB_to.symm ▸ hσB)
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hσL
      have hbad : liftKuhn σ (hBlack_sub hσB) ∈ Bad := by
        have := hr_allB j hj; convert this using 1; congr 1; exact hjeq.symm
      exact hτ_notBad (hτeq ▸ hbad)
  -- 5. Cone extension ψ : |Z| → |Y| fixing liftΔ on |K₀|
  refine ⟨r, hr_cont, hr_Delta, hr_fix, fun lam hlam => ?_⟩
  obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp (hr_maps lam hlam)
  exact mem_iUnion₂.mpr ⟨s, hZ_sup hs, hms⟩

/-- Lemma 2: Cone extension `ψ : |Z| → |Y|` extending `liftΔ` on `|K₀|` into `ConeCSet`. -/
private lemma exists_cone_extension {n N : ℕ} (hn : 2 ≤ n) (hN4 : 4 ≤ N)
    (Black : Finset (KuhnIdx n))
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ)) :
    ∃ ψ : (VertS n N → ℝ) → (VertY n N → ℝ),
      ContinuousOn ψ (geomReal (ZCplx n N Black)) ∧
      (∀ lam ∈ geomReal (K0Cplx n N (topQ n N \ Black)), ψ lam = liftΔ lam) ∧
      (∀ τ ∈ ZCplx n N Black \ K0Cplx n N (topQ n N \ Black),
        ∀ lam ∈ geomSimp τ, ψ lam ∈ ConeCSet n N (topQ n N \ Black)) := by
  classical
  have hn_pos : 0 < n := by omega
  let White := topQ n N \ Black
  let K₀ := K0Cplx n N White
  let S_all := SAllCplx n N Black
  let Z := ZCplx n N Black
  have hK₀_down := K0Cplx_down (n := n) (N := N) (White := White)
  let ConeC : Set (VertY n N → ℝ) := ConeCSet n N White
  have hConeC_Delta : ConeC ⊆ Delta (VertY n N) := fun _ h => h.1
  have hWhite_ne : White.Nonempty := by
    -- Boundary cube vertex c_bdry = (N - 1, ..., N - 1) is NOT in Black since hBlack_int says c i + 2 ≤ N!
    let c_bdry : Lat n := fun _ => (N : ℤ) - 1
    have htop : (c_bdry, 1) ∈ topQ n N := mem_topQ.mpr fun _ => by dsimp [c_bdry]; omega
    have hnotB : (c_bdry, 1) ∉ Black := fun hB => by
      have := hBlack_int (c_bdry, 1) hB ⟨0, hn_pos⟩; dsimp [c_bdry] at this; omega
    exact ⟨(c_bdry, 1), Finset.mem_sdiff.mpr ⟨htop, hnotB⟩⟩
  have hP_in_ConeC : deltaPt (none : VertY n N) ∈ ConeC := by
    obtain ⟨σw, hσw⟩ := hWhite_ne
    refine ⟨deltaPt_mem_Delta none, by simp [deltaPt], ∅, by simp, ⟨σw, hσw, Finset.empty_subset _⟩,
      fun v hv => by simp [deltaPt] at hv⟩
  have hConeC_cone : ∀ y ∈ ConeC, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun w => t * deltaPt (none : VertY n N) w + (1 - t) * y w) ∈ ConeC := by
    rintro y ⟨hyD, hyinf, S, hScard, hSW, hyS⟩ t ht0 ht1
    refine ⟨⟨fun w => ?_, ?_⟩, ?_, S, hScard, hSW, fun v hv => ?_⟩
    · have h1 := (deltaPt_mem_Delta (none : VertY n N)).1 w
      have h2 := hyD.1 w
      nlinarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (deltaPt_mem_Delta (none : VertY n N)).2, hyD.2]
      ring
    · simp [deltaPt, hyinf]
    · simp only [deltaPt, reduceCtorEq, ↓reduceIte, mul_zero, zero_add] at hv
      have hypos : 0 < y (some (some v)) := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - t by linarith) hle
        linarith
      exact hyS v hypos
  obtain ⟨L_E, hLE_nd, hLE_to, hLE_sort⟩ := exists_sorted_list_of_finset Finset.card (Z \ K₀)
  have hLE_ne : ∀ τ ∈ L_E, τ.Nonempty := by
    intro τ hτ
    have hZ := (Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)).1
    rcases Finset.mem_union.mp hZ with hK₀ | hF
    · exact absurd hK₀ (Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)).2
    · exact (Finset.mem_filter.mp hF).2.1
  have hLE_notK₀ : ∀ τ ∈ L_E, τ ∉ K₀ := fun τ hτ =>
    (Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)).2
  have hLE_faces : ∀ (j : ℕ) (hj : j < L_E.length), ∀ η : Finset (VertS n N),
      η.Nonempty → η ⊂ L_E[j]'hj →
      η ∈ K₀ ∨ ∃ (i : ℕ) (hi : i < j), L_E[i]'(hi.trans hj) = η := by
    intro j hj η hηne hηsub
    by_cases hK : η ∈ K₀
    · exact Or.inl hK
    · right
      have hZ_j : L_E[j]'hj ∈ Z \ K₀ := hLE_to ▸ List.mem_toFinset.mpr (List.getElem_mem hj)
      have hF_j := Finset.mem_filter.mp ((Finset.mem_union.mp (Finset.mem_sdiff.mp hZ_j).1).resolve_left
        (Finset.mem_sdiff.mp hZ_j).2)
      have hη_in_Z : η ∈ Z := by
        apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨?_, hηne, fun h0 => hF_j.2.2.1 (hηsub.subset h0),
          (Finset.card_lt_card hηsub).le.trans hF_j.2.2.2⟩
        rcases Finset.mem_union.mp hF_j.1 with hK' | hB'
        · exact Finset.mem_union_left _ (hK₀_down _ hK' η hηne hηsub.subset)
        · apply Finset.mem_union_right
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB' ⊢
          obtain ⟨_, hnone, σ, hσB, hsubσ⟩ := hB'
          refine ⟨hηne, fun h0 => hnone (hηsub.subset h0), σ, hσB, ?_⟩
          intro v hv; obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
          exact hsubσ (mem_unliftLat.mpr ⟨hvB, hηsub.subset hmem⟩)
      have hηL : η ∈ L_E := List.mem_toFinset.mp (hLE_to.symm ▸ Finset.mem_sdiff.mpr ⟨hη_in_Z, hK⟩)
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hηL
      have hij : i < j := by
        by_contra hge
        have hlt_card : η.card < (L_E[j]'hj).card := Finset.card_lt_card hηsub
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
        · rw [hieq] at hlt_card; exact lt_irrefl _ hlt_card
        · have := hLE_sort j i hj hi hji; rw [hieq] at this; omega
      exact ⟨i, hij, hieq⟩
  have hLE_bdry : ∀ τ ∈ L_E, ∀ lam ∈ geomBdry τ, lam ∈ geomReal K₀ → liftΔ lam ∈ ConeC := by
    intro τ hτ lam hbdry hK₀mem
    have hZ_τ := Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)
    have hF_τ := Finset.mem_filter.mp ((Finset.mem_union.mp hZ_τ.1).resolve_left hZ_τ.2)
    have hτnone : none ∉ τ := hF_τ.2.2.1
    have hτcard : τ.card ≤ n := hF_τ.2.2.2
    obtain ⟨hlam_τ, v₀, hv₀, hv₀eq⟩ := hbdry
    have hsupp_sub : bSupp lam ⊆ τ.erase v₀ := by
      intro u hu
      rw [Finset.mem_erase]
      refine ⟨fun he => by have := (Finset.mem_filter.mp hu).2; rw [he, hv₀eq] at this; linarith,
        (mem_geomSimp_iff_bSupp hlam_τ.1).mp hlam_τ hu⟩
    have hsupp_card : (bSupp lam).card ≤ n - 1 := by
      have h1 := Finset.card_le_card hsupp_sub
      rw [Finset.card_erase_of_mem hv₀] at h1; omega
    have hnone_supp : none ∉ bSupp lam := fun h => hτnone (Finset.erase_subset _ _ (hsupp_sub h))
    have hlam_inf0 : lam none = 0 := hlam_τ.2 none hτnone
    obtain ⟨s, hsK₀, hs_sub⟩ := (mem_geomReal_iff hlam_τ.1).mp hK₀mem
    have hK₀s := (Finset.mem_filter.mp hsK₀).2
    have hSW : ∃ σ ∈ White, unliftLat (bSupp lam) ⊆ kuhnSet σ.1 σ.2 := by
      have hunlift : unliftLat (bSupp lam) ⊆ unliftLat s := fun v hv => by
        obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv; exact mem_unliftLat.mpr ⟨hvB, hs_sub hmem⟩
      rcases hK₀s.2 with ⟨_, σ, hσW, hsubW⟩ | ⟨_, _, hemp | ⟨σ, hσW, hsubW⟩⟩
      · exact ⟨σ, hσW, hunlift.trans hsubW⟩
      · obtain ⟨σw, hσw⟩ := hWhite_ne
        refine ⟨σw, hσw, fun v hv => ?_⟩
        obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
        have : (some ⟨v, hvB⟩ : VertS n N) ∈ s.erase none :=
          Finset.mem_erase.mpr ⟨Option.some_ne_none _, hs_sub hmem⟩
        rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
      · exact ⟨σ, hσW, hunlift.trans hsubW⟩
    refine ⟨liftΔ_mem_Delta hlam_τ.1, hlam_inf0, unliftLat (bSupp lam),
      by rw [card_unliftLat_eq hnone_supp]; exact hsupp_card, hSW, fun v hv => ?_⟩
    exact mem_unliftLat.mpr ⟨v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨ψ, hψ_cont, hψ_eq_K₀, hψ_C⟩ := extend_list_into_cone K₀ hK₀_down (none : VertY n N)
    ConeC hConeC_Delta hP_in_ConeC hConeC_cone liftΔ continuous_liftΔ.continuousOn
    L_E hLE_ne hLE_notK₀ hLE_nd hLE_sort hLE_faces hLE_bdry
  have hZ_eq : K₀ ∪ L_E.toFinset = Z := by
    rw [hLE_to]; exact Finset.union_sdiff_of_subset Finset.subset_union_left
  rw [hZ_eq] at hψ_cont
  -- 6. Radial contraction radContr : W × [0, 1] → |S_all \ {σ₀}|
  refine ⟨ψ, hψ_cont, hψ_eq_K₀, fun τ hτ lam hlam => ?_⟩
  exact hψ_C τ (List.mem_toFinset.mp (hLE_to.symm ▸ hτ)) lam hlam

/-- Lemma 3: Radial contraction `radContr : W × [0, 1] → |S_all \ {σ₀}|` pushing radially from `b₀` to `∂Q_N` and to `∞`. -/
private lemma exists_radContr_map {n N : ℕ} [NeZero n] (hn : 2 ≤ n) (hN4 : 4 ≤ N)
    (Black : Finset (KuhnIdx n)) (hBlack_sub : Black ⊆ topQ n N)
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ))
    (σ₀ : KuhnIdx n) (hσ₀_Black : σ₀ ∈ Black) :
    let White := topQ n N \ Black
    let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
    ∃ radContr : Space n × ℝ → (VertS n N → ℝ),
      ContinuousOn radContr (W ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
        radContr (x, t) ∈ geomReal ((SAllCplx n N Black).erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black)))) ∧
      (∀ x ∈ W, radContr (x, 0) = embedPhi n N x) ∧
      (∀ x ∈ W, radContr (x, 1) = deltaPt (none : VertS n N)) ∧
      (∀ y : Space n, (∀ i : Fin n, -(N : ℝ) ≤ y i ∧ y i ≤ (N : ℝ)) → embedPhi n N y ∈ Delta (VertS n N)) := by
  classical
  have hn_pos : 0 < n := by omega
  let White := topQ n N \ Black
  let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
  let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
  let K₀ := K0Cplx n N White
  let S_all := SAllCplx n N Black
  have hWhite_sub : White ⊆ topQ n N := Finset.sdiff_subset
  have hQ_eq : {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} = B ∪ W := by
    ext x; constructor
    · intro hx
      obtain ⟨c, π, hc, hxσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hx
      by_cases hb : (c, π) ∈ Black
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hb, hxσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨mem_topQ.mpr hc, hb⟩, hxσ⟩)
    · rintro (hx | hx)
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hBlack_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hWhite_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
  let b₀ : Space n := barycenter σ₀.1 σ₀.2
  have hb₀_int : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ) := by
    intro i
    have hint := hBlack_int σ₀ hσ₀_Black i
    have hmem := (barycenter_mem_intKuhnSimp σ₀.1 σ₀.2).1 i
    have h1 : -(N : ℝ) ≤ (σ₀.1 i : ℝ) := by exact_mod_cast (show -(N : ℤ) ≤ σ₀.1 i by omega)
    have h2 : (σ₀.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ₀.1 i + 1 ≤ (N : ℤ) by omega)
    constructor <;> linarith
  -- No point of W lies in intKuhnSimp σ₀!
  have hW_not_int0 : ∀ x ∈ W, x ∉ intKuhnSimp σ₀.1 σ₀.2 := by
    intro x hxW hxint
    obtain ⟨σ, hσW, hxσ⟩ := mem_iUnion₂.mp hxW
    -- Since x ∈ intKuhnSimp σ₀, its floor is σ₀.1 and sorting permutation is σ₀.2, so σ = σ₀!
    have hc_eq : σ.1 = σ₀.1 := by
      funext i
      have h1 := hxσ.1 i; have h2 := hxint.1 i
      have hlt1 : (σ₀.1 i : ℝ) < (σ.1 i : ℝ) + 1 := by linarith
      have hlt2 : (σ.1 i : ℝ) < (σ₀.1 i : ℝ) + 1 := by linarith
      have hi1 : σ₀.1 i < σ.1 i + 1 := by exact_mod_cast hlt1
      have hi2 : σ.1 i < σ₀.1 i + 1 := by exact_mod_cast hlt2
      omega
    have hπ_eq : σ.2 = σ₀.2 := by
      ext j
      -- Show σ₀.2.symm (σ.2 j) = j by strict monotonicity of x - σ₀.1 along σ₀.2
      have hmono : ∀ a b : Fin n, a < b → σ₀.2.symm (σ.2 a) < σ₀.2.symm (σ.2 b) := by
        intro a b hab
        by_contra hge
        have hlt : σ₀.2.symm (σ.2 b) < σ₀.2.symm (σ.2 a) :=
          lt_of_le_of_ne (not_lt.mp hge) fun he => hab.ne (σ.2.injective (σ₀.2.symm.injective he.symm))
        have hstrict := hxint.2 _ _ hlt
        simp only [Equiv.apply_symm_apply] at hstrict
        have hweak := hxσ.2 a b hab.le
        rw [hc_eq] at hweak
        linarith
      have hge_id : ∀ a : Fin n, a.val ≤ (σ₀.2.symm (σ.2 a)).val := by
        have haux : ∀ m : ℕ, ∀ hm : m < n, m ≤ (σ₀.2.symm (σ.2 ⟨m, hm⟩)).val := by
          intro m; induction m with
          | zero => intro _; exact Nat.zero_le _
          | succ m ihm =>
            intro hm
            have h1 := ihm (by omega)
            have h2 := hmono ⟨m, by omega⟩ ⟨m + 1, hm⟩ (by change m < m + 1; omega)
            change (σ₀.2.symm (σ.2 ⟨m, by omega⟩)).val < (σ₀.2.symm (σ.2 ⟨m + 1, hm⟩)).val at h2
            omega
        intro a; exact haux a.val a.isLt
      have hle_id : ∀ a : Fin n, (σ₀.2.symm (σ.2 a)).val ≤ a.val := by
        intro a; by_contra hgt
        have hsum : ∑ i : Fin n, (σ₀.2.symm (σ.2 i)).val = ∑ i : Fin n, i.val :=
          Equiv.sum_comp (σ.2.trans σ₀.2.symm) Fin.val
        have hlt := Finset.sum_lt_sum (fun i _ => hge_id i) ⟨a, Finset.mem_univ _, not_le.mp hgt⟩
        omega
      have heq : σ₀.2.symm (σ.2 j) = j := Fin.ext (le_antisymm (hle_id j) (hge_id j))
      exact congrArg Fin.val (by simpa using congrArg σ₀.2 heq)
    have hσeq : σ = σ₀ := Prod.ext hc_eq hπ_eq
    exact (Finset.mem_sdiff.mp hσW).2 (hσeq ▸ hσ₀_Black)
  -- Helper: any point y ∈ Q_N \ intKuhnSimp σ₀ embeds via phi into |S_all \ {σ₀}|!
  have hcont_embedPhi : Continuous (embedPhi n N) := continuous_embedPhi n N
  have hembedPhi_mem : ∀ y : Space n, (∀ i : Fin n, -(N : ℝ) ≤ y i ∧ y i ≤ (N : ℝ)) →
      embedPhi n N y ∈ Delta (VertS n N) ∧
      ∃ σ, ∃ hσ : σ ∈ topQ n N, bSupp (embedPhi n N y) ⊆ liftKuhn σ hσ ∧ y ∈ kuhnSimp σ.1 σ.2 := by
    intro y hy
    obtain ⟨c, π, hc, hyσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hy
    have htop : (c, π) ∈ topQ n N := mem_topQ.mpr hc
    have hsupp : bSupp (embedPhi n N y) ⊆ liftKuhn (c, π) htop := by
      intro u hu
      have hpos := (Finset.mem_filter.mp hu).2
      cases u with
      | none => simp [embedPhi] at hpos
      | some v =>
        rw [mem_liftLat]
        refine ⟨v, rfl, ?_⟩
        by_contra hnot
        linarith [phi_eq_zero_of_notMem_kuhnSet hyσ hnot]
    have hsum1 : ∑ u : VertS n N, embedPhi n N y u = 1 := by
      rw [Fintype.sum_option]
      simp only [embedPhi, zero_add]
      have hsub := kuhnSet_subset_boxLat htop
      have hsum_box : ∑ v : BoxVert n N, phi v.1 y = ∑ v ∈ kuhnSet c π, phi v y := by
        rw [Finset.sum_coe_sort (boxLat n N) (fun v => phi v y)]
        symm
        exact Finset.sum_subset hsub fun v _ hnv => phi_eq_zero_of_notMem_kuhnSet hyσ hnv
      rw [hsum_box, sum_phi_kuhnSet hyσ]
    exact ⟨⟨fun u => by cases u with | none => exact le_rfl | some v => exact phi_nonneg v.1 y, hsum1⟩,
      (c, π), htop, hsupp, hyσ⟩
  -- Moreover if y ∉ intKuhnSimp σ₀, then bSupp (embedPhi n N y) ≠ liftKuhn σ₀!
  have hsupp_ne_σ₀ : ∀ y : Space n, y ∉ intKuhnSimp σ₀.1 σ₀.2 →
      bSupp (embedPhi n N y) ≠ liftKuhn σ₀ (hBlack_sub hσ₀_Black) := by
    intro y hynot heq
    apply hynot
    -- If every vertex of σ₀ has phi v y > 0, then y ∈ kuhnSimp σ₀ and all inequalities are strict!
    have hpos_all : ∀ k : Fin (n + 1), 0 < phi (kuhnVert σ₀.1 σ₀.2 k) y := fun k => by
      have hvB : kuhnVert σ₀.1 σ₀.2 k ∈ boxLat n N :=
        kuhnSet_subset_boxLat (hBlack_sub hσ₀_Black) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hu : (some ⟨kuhnVert σ₀.1 σ₀.2 k, hvB⟩ : VertS n N) ∈ liftKuhn σ₀ (hBlack_sub hσ₀_Black) :=
        mem_liftLat.mpr ⟨⟨_, hvB⟩, rfl, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      rw [← heq] at hu
      exact (Finset.mem_filter.mp hu).2
    -- First show y ∈ kuhnSimp σ₀ (from phi > 0 at 0 and n and all intermediate k)
    have hbounds : ∀ i : Fin n, (σ₀.1 i : ℝ) < y i ∧ y i < (σ₀.1 i : ℝ) + 1 := by
      have h0 := hpos_all 0
      have hn' := hpos_all ⟨n, Nat.lt_succ_self n⟩
      unfold phi at h0 hn'
      rw [lt_max_iff] at h0 hn'
      have h0' := h0.resolve_left (lt_irrefl 0)
      have hn'' := hn'.resolve_left (lt_irrefl 0)
      intro i
      have hsup0 := Finset.le_sup' (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ)) (Finset.mem_univ i)
      have hinfn := Finset.inf'_le (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ)) (Finset.mem_univ i)
      have hk0_i : (kuhnVert σ₀.1 σ₀.2 0 i : ℝ) = (σ₀.1 i : ℝ) := by simp [kuhnVert]
      have hkn_i : (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ i : ℝ) = (σ₀.1 i : ℝ) + 1 := by
        simp [kuhnVert, (σ₀.2.symm i).isLt]
      rw [hk0_i] at hsup0
      rw [hkn_i] at hinfn
      have hlow : 0 < y i - (σ₀.1 i : ℝ) := by
        have h1 : 0 < 1 + Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ)) := by
          linarith [min_le_right 1 (1 + Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ))),
            le_max_left 0 (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ)))]
        linarith
      have hhigh : y i - (σ₀.1 i : ℝ) < 1 := by
        have h1 : Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ)) < 1 := by
          linarith [min_le_left 1 (1 + Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ))),
            le_max_right 0 (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ)))]
        linarith
      exact ⟨by linarith, by linarith⟩
    refine ⟨hbounds, fun a b hab => ?_⟩
    -- For every k with a < k ≤ b, phi (kuhnVert σ₀ k) y > 0 gives f(b) < f(a)!
    have hk := hpos_all ⟨b.val, by omega⟩
    unfold phi at hk
    rw [lt_max_iff] at hk
    have hk' := hk.resolve_left (lt_irrefl 0)
    have hinfk := Finset.inf'_le (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ))
      (Finset.mem_univ (σ₀.2 a))
    have hsupk := Finset.le_sup' (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ))
      (Finset.mem_univ (σ₀.2 b))
    have ha_lt : a.val < b.val := hab
    have hka_i : (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ (σ₀.2 a) : ℝ) = (σ₀.1 (σ₀.2 a) : ℝ) + 1 := by
      simp [kuhnVert, ha_lt]
    have hkb_i : (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ (σ₀.2 b) : ℝ) = (σ₀.1 (σ₀.2 b) : ℝ) := by
      simp [kuhnVert]
    rw [hka_i] at hinfk
    rw [hkb_i] at hsupk
    have hlt_is : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ)) <
        1 + Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ)) := by
      linarith [min_le_right 1 (1 + Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ))),
        le_max_right 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ)))]
    linarith
  -- Define radContr : Space n × ℝ → (VertS n N → ℝ)
  let pushPt (x : Space n) (t : ℝ) : Space n :=
    b₀ + (1 + min 1 (2 * t) * ((cubeGauge N b₀ x)⁻¹ - 1)) • (x - b₀)
  let radContr (p : Space n × ℝ) : VertS n N → ℝ :=
    let w := max 0 (2 * p.2 - 1)
    fun u => (1 - w) * embedPhi n N (pushPt p.1 p.2) u + w * deltaPt (none : VertS n N) u
  have hrad_cont : ContinuousOn radContr (W ×ˢ Icc (0 : ℝ) 1) := by
    have hpush_cont : ContinuousOn (fun p : Space n × ℝ => pushPt p.1 p.2) (W ×ˢ Icc (0 : ℝ) 1) := by
      intro ⟨x, t⟩ ⟨hxW, _⟩
      have hne : x ≠ b₀ := fun h => hW_not_int0 x hxW (h ▸ barycenter_mem_intKuhnSimp σ₀.1 σ₀.2)
      have hgne : cubeGauge N b₀ x ≠ 0 := (cubeGauge_pos_of_ne hb₀_int hne).ne'
      have hg_at : ContinuousAt (fun p : Space n × ℝ => cubeGauge N b₀ p.1) (x, t) :=
        (continuous_cubeGauge N b₀).comp continuous_fst |>.continuousAt
      have hsc : ContinuousAt (fun p : Space n × ℝ =>
          1 + min 1 (2 * p.2) * ((cubeGauge N b₀ p.1)⁻¹ - 1)) (x, t) :=
        continuousAt_const.add
          ((continuousAt_const.min (continuousAt_const.mul continuous_snd.continuousAt)).mul
            ((hg_at.inv₀ hgne).sub continuousAt_const))
      exact (continuousAt_const.add (hsc.smul (continuous_fst.continuousAt.sub continuousAt_const))).continuousWithinAt
    rw [continuousOn_pi]
    intro u
    have hw : Continuous (fun p : Space n × ℝ => max (0 : ℝ) (2 * p.2 - 1)) :=
      continuous_const.max ((continuous_const.mul continuous_snd).sub continuous_const)
    have h1 : ContinuousOn (fun p : Space n × ℝ => embedPhi n N (pushPt p.1 p.2) u) (W ×ˢ Icc 0 1) :=
      ((continuous_apply u).comp hcont_embedPhi).comp_continuousOn hpush_cont
    exact ((continuous_const.sub hw).continuousOn.mul h1).add
      ((hw.mul continuous_const).continuousOn)
  have hrad_maps : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
      radContr (x, t) ∈ geomReal (S_all.erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black))) := by
    intro x hxW t ⟨ht0, ht1⟩
    have hxQ : ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := by
      have : x ∈ B ∪ W := Or.inr hxW; rwa [← hQ_eq] at this
    have hgx_le : cubeGauge N b₀ x ≤ 1 := (cubeGauge_le_one_iff hb₀_int).mpr hxQ
    have hne : x ≠ b₀ := fun h => hW_not_int0 x hxW (h ▸ barycenter_mem_intKuhnSimp σ₀.1 σ₀.2)
    have hgx_pos : 0 < cubeGauge N b₀ x := cubeGauge_pos_of_ne hb₀_int hne
    have hinv_ge : 1 ≤ (cubeGauge N b₀ x)⁻¹ := one_le_inv₀ hgx_pos |>.mpr hgx_le
    let s := 1 + min 1 (2 * t) * ((cubeGauge N b₀ x)⁻¹ - 1)
    have hs_ge1 : 1 ≤ s := by
      have : 0 ≤ min 1 (2 * t) := le_min zero_le_one (by linarith)
      nlinarith
    have hs_le : s ≤ (cubeGauge N b₀ x)⁻¹ := by
      have : min 1 (2 * t) ≤ 1 := min_le_left _ _
      nlinarith
    have hpush_Q : ∀ i : Fin n, -(N : ℝ) ≤ pushPt x t i ∧ pushPt x t i ≤ (N : ℝ) := by
      have hscale := (cubeGauge_scale_eq_one hb₀_int hne).1
      -- pushPt x t is a convex combination of x and b₀ + g⁻¹ (x - b₀)!
      have hconv : pushPt x t =
          (1 - min 1 (2 * t)) • x + min 1 (2 * t) • (b₀ + (cubeGauge N b₀ x)⁻¹ • (x - b₀)) := by
        dsimp only [pushPt]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      intro i
      rw [hconv]
      have hm0 : 0 ≤ min 1 (2 * t) := le_min zero_le_one (by linarith)
      have hm1 : min 1 (2 * t) ≤ 1 := min_le_left _ _
      have h1 := hxQ i; have h2 := hscale i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2 ⊢
      constructor <;> nlinarith
    obtain ⟨hembD, σ, hσtop, hσsupp, hpush_mem⟩ := hembedPhi_mem (pushPt x t) hpush_Q
    by_cases ht_half : t ≤ 1 / 2
    · have hw0 : max (0 : ℝ) (2 * t - 1) = 0 := max_eq_left (by linarith)
      have hrad_eq : radContr (x, t) = embedPhi n N (pushPt x t) := by
        funext u; simp [radContr, hw0]
      rw [hrad_eq]
      have hnot_int : pushPt x t ∉ intKuhnSimp σ₀.1 σ₀.2 :=
        ray_out_notMem_intKuhnSimp (hW_not_int0 x hxW) hs_ge1
      have hne_σ₀ : bSupp (embedPhi n N (pushPt x t)) ≠ liftKuhn σ₀ (hBlack_sub hσ₀_Black) :=
        hsupp_ne_σ₀ _ hnot_int
      have hsupp_ne : (bSupp (embedPhi n N (pushPt x t))).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∀ u, embedPhi n N (pushPt x t) u = 0 := fun u => le_antisymm (by
          by_contra hpos
          have : u ∈ bSupp (embedPhi n N (pushPt x t)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hpos⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this) (hembD.1 u)
        linarith [hembD.2, Finset.sum_eq_zero (s := Finset.univ) fun u _ => h0 u]
      have hsupp_in_all : bSupp (embedPhi n N (pushPt x t)) ∈ S_all := by
        by_cases hB : σ ∈ Black
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hsupp_ne, (subset_liftLat_iff.mp hσsupp).1, σ, hB,
              (subset_liftLat_iff.mp hσsupp).2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hsupp_ne, Or.inl ⟨(subset_liftLat_iff.mp hσsupp).1, σ,
              Finset.mem_sdiff.mpr ⟨hσtop, hB⟩, (subset_liftLat_iff.mp hσsupp).2⟩⟩)
      exact (mem_geomReal_iff hembD).mpr
        ⟨bSupp (embedPhi n N (pushPt x t)), Finset.mem_erase.mpr ⟨hne_σ₀, hsupp_in_all⟩, le_rfl⟩
    · -- t > 1/2: min 1 (2*t) = 1, so pushPt x t ∈ ∂Q_N, and radContr (x, t) ∈ |K₀|!
      have hmin1 : min 1 (2 * t) = 1 := min_eq_left (by linarith)
      have hpush_bdry : pushPt x t = b₀ + (cubeGauge N b₀ x)⁻¹ • (x - b₀) := by
        dsimp only [pushPt]; rw [hmin1]; congr 1; ring_nf
      obtain ⟨_, i_b, hi_b⟩ := cubeGauge_scale_eq_one hb₀_int hne
      rw [← hpush_bdry] at hi_b
      -- Every vertex v with phi v (pushPt x t) > 0 has v i_b = ± N!
      have hbdry_face : OnOneBdryFace N (unliftLat (bSupp (embedPhi n N (pushPt x t)))) := by
        rcases hi_b with hhi | hlo
        · refine ⟨i_b, Or.inl fun v hv => ?_⟩
          obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
          have hvpos : 0 < phi v (pushPt x t) := (Finset.mem_filter.mp hmem).2
          have hvle : v i_b ≤ (N : ℤ) := (mem_boxLat.mp hvB i_b).2
          by_contra hne'
          have hlt : v i_b + 1 ≤ (N : ℤ) := by omega
          have hltR : (v i_b : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
          have hsup := Finset.le_sup' (fun j : Fin n => pushPt x t j - (v j : ℝ)) (Finset.mem_univ i_b)
          have h1 : (1 : ℝ) ≤ pushPt x t i_b - (v i_b : ℝ) := by linarith
          unfold phi at hvpos
          have : min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) -
              max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) ≤ 0 := by
            linarith [min_le_left 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))),
              le_max_right 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ)))]
          linarith [max_eq_left this]
        · refine ⟨i_b, Or.inr fun v hv => ?_⟩
          obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
          have hvpos : 0 < phi v (pushPt x t) := (Finset.mem_filter.mp hmem).2
          have hvge : -(N : ℤ) ≤ v i_b := (mem_boxLat.mp hvB i_b).1
          by_contra hne'
          have hgt : -(N : ℤ) + 1 ≤ v i_b := by omega
          have hgtR : -(N : ℝ) + 1 ≤ (v i_b : ℝ) := by exact_mod_cast hgt
          have hinf := Finset.inf'_le (fun j : Fin n => pushPt x t j - (v j : ℝ)) (Finset.mem_univ i_b)
          have h1 : 1 + (pushPt x t i_b - (v i_b : ℝ)) ≤ 0 := by linarith
          unfold phi at hvpos
          have : min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) -
              max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) ≤ 0 := by
            linarith [min_le_right 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))),
              le_max_left 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ)))]
          linarith [max_eq_left this]
      -- Also σ ∈ White (since σ contains pushPt x t ∈ ∂Q_N, while Black is strictly interior!)
      have hσW : σ ∈ White := by
        refine Finset.mem_sdiff.mpr ⟨hσtop, fun hB => ?_⟩
        have hint := hBlack_int σ hB i_b
        have hmem := hpush_mem.1 i_b
        have h1 : -(N : ℝ) + 2 ≤ (σ.1 i_b : ℝ) := by exact_mod_cast hint.1
        have h2 : (σ.1 i_b : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hint.2
        rcases hi_b with hhi | hlo <;> linarith
      let w := max (0 : ℝ) (2 * t - 1)
      have hw0 : 0 < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hw1 : w ≤ 1 := max_le zero_le_one (by linarith)
      have hradD : radContr (x, t) ∈ Delta (VertS n N) := by
        refine ⟨fun u => ?_, ?_⟩
        · dsimp only [radContr]
          have h1 := hembD.1 u; have h2 := (deltaPt_mem_Delta (none : VertS n N)).1 u
          nlinarith
        · dsimp only [radContr]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hembD.2,
            (deltaPt_mem_Delta (none : VertS n N)).2]
          ring
      let τ := insert (none : VertS n N) (bSupp (embedPhi n N (pushPt x t)))
      have hunlift_τ : unliftLat τ = unliftLat (bSupp (embedPhi n N (pushPt x t))) := by
        ext v; simp [τ, unliftLat]
      have hτK₀ : τ ∈ K₀ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨Finset.mem_insert_self _ _,
          hunlift_τ ▸ hbdry_face, Or.inr ⟨σ, hσW, hunlift_τ ▸ (subset_liftLat_iff.mp hσsupp).2⟩⟩⟩
      have hτ_ne_σ₀ : τ ≠ liftKuhn σ₀ (hBlack_sub hσ₀_Black) := fun he => by
        have h0 : (none : VertS n N) ∈ liftKuhn σ₀ (hBlack_sub hσ₀_Black) := by
          rw [← he]; exact Finset.mem_insert_self none _
        exact none_notMem_liftLat h0
      have hrad_sub : bSupp (radContr (x, t)) ⊆ τ := by
        intro u hu
        have hpos := (Finset.mem_filter.mp hu).2
        cases u with
        | none => exact Finset.mem_insert_self _ _
        | some v =>
          apply Finset.mem_insert_of_mem
          dsimp only [bSupp]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [radContr, deltaPt, Option.some_ne_none, ↓reduceIte, mul_zero, add_zero] at hpos
          by_contra hle; push Not at hle
          have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - w by linarith) hle
          linarith
      exact (mem_geomReal_iff hradD).mpr
        ⟨τ, Finset.mem_erase.mpr ⟨hτ_ne_σ₀, Finset.mem_union_left _ hτK₀⟩, hrad_sub⟩
  -- 7. Compose Φ(x) := ψ (r (radContr (x, τ x))) on W!
  refine ⟨radContr, hrad_cont, hrad_maps, ?_, ?_, fun y hy => (hembedPhi_mem y hy).1⟩
  · intro x _; funext u; simp [radContr, pushPt]
  · intro x _; funext u; dsimp only [radContr]; norm_num

/-- Lemma 4: Master continuous map `Φ : W → Δ(VertY n N)` combining radial push, tree collapse, and cone extension. -/
private lemma exists_phi_map {n N : ℕ} [NeZero n] (hn : 2 ≤ n) (hN4 : 4 ≤ N)
    (Black : Finset (KuhnIdx n)) (hBlack_sub : Black ⊆ topQ n N)
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ))
    (L_B : List (KuhnIdx n)) (hLB_nd : L_B.Nodup) (hLB_to : L_B.toFinset = Black)
    (hLB_len_pos : 0 < L_B.length)
    (hLB_tree : ∀ (j : ℕ) (hj : j < L_B.length), 0 < j →
      ∃ p, ∃ hp : p < j, FacetAdj (L_B[p]'(hp.trans hj)) (L_B[j]'hj)) :
    let White := topQ n N \ Black
    let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
    let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
    ∃ Φ : Space n → (VertY n N → ℝ),
      ContinuousOn Φ W ∧
      (∀ x ∈ W,
        Φ x ∈ Delta (VertY n N) ∧
        (∃ σ ∈ White, ∀ v : BoxVert n N, 0 < Φ x (some (some v)) → v.1 ∈ kuhnSet σ.1 σ.2) ∧
        (0 < Φ x none → (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card ≤ n - 1) ∧
        (0 < Φ x (some none) →
          OnOneBdryFace N ((Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).image Subtype.val))) ∧
      (∀ x ∈ W, x ∈ B → Φ x = liftΔ (embedPhi n N x)) ∧
      (∀ x ∈ W, Real.sqrt (n : ℝ) ≤ Metric.infDist x B → Φ x = deltaPt (some none : VertY n N)) := by
  classical
  have hn_pos : 0 < n := by omega
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let White := topQ n N \ Black
  let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
  let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
  let K₀ := K0Cplx n N White
  let Z := ZCplx n N Black
  have hWhite_sub : White ⊆ topQ n N := Finset.sdiff_subset
  have hWhite_ne : White.Nonempty := by
    let c_bdry : Lat n := fun _ => (N : ℤ) - 1
    have htop : (c_bdry, 1) ∈ topQ n N := mem_topQ.mpr fun _ => by dsimp [c_bdry]; omega
    have hnotB : (c_bdry, 1) ∉ Black := fun hB => by
      have := hBlack_int (c_bdry, 1) hB ⟨0, hn_pos⟩; dsimp [c_bdry] at this; omega
    exact ⟨(c_bdry, 1), Finset.mem_sdiff.mpr ⟨htop, hnotB⟩⟩
  have hQ_eq : {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} = B ∪ W := by
    ext x; constructor
    · intro hx
      obtain ⟨c, π, hc, hxσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hx
      by_cases hb : (c, π) ∈ Black
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hb, hxσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨mem_topQ.mpr hc, hb⟩, hxσ⟩)
    · rintro (hx | hx)
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hBlack_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hWhite_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
  let σ₀ := L_B[0]'hLB_len_pos
  have hσ₀_Black : σ₀ ∈ Black := by
    rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
  obtain ⟨r, hr_cont, _, hr_fix, hr_maps⟩ :=
    exists_collapse_retraction hn Black hBlack_sub hBlack_int L_B hLB_nd hLB_to hLB_len_pos hLB_tree
  obtain ⟨ψ, hψ_cont, hψ_eq_K₀, hψ_C⟩ :=
    exists_cone_extension hn hN4 Black hBlack_int
  obtain ⟨radContr, hrad_cont, hrad_maps, hrad_0, hrad_1, hembedD⟩ :=
    exists_radContr_map hn hN4 Black hBlack_sub hBlack_int σ₀ hσ₀_Black
  let timeFn (x : Space n) : ℝ := min 1 (Metric.infDist x B / Real.sqrt (n : ℝ))
  have htime_cont : Continuous timeFn :=
    continuous_const.min ((Metric.continuous_infDist_pt B).div_const _)
  have htime_mem : ∀ x : Space n, timeFn x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_min zero_le_one (div_nonneg Metric.infDist_nonneg hsqn_pos.le), min_le_left _ _⟩
  let Φ (x : Space n) : VertY n N → ℝ := ψ (r (radContr (x, timeFn x)))
  have hΦ_cont : ContinuousOn Φ W := by
    have h1 : ContinuousOn (fun x : Space n => radContr (x, timeFn x)) W :=
      hrad_cont.comp (continuous_id.prodMk htime_cont).continuousOn fun x hx => ⟨hx, htime_mem x⟩
    have h2 : ContinuousOn (fun x : Space n => r (radContr (x, timeFn x))) W :=
      hr_cont.comp_continuousOn h1
    refine hψ_cont.comp h2 fun x hx => ?_
    exact hr_maps _ (hrad_maps x hx (timeFn x) (htime_mem x))
  -- Properties of Φ on W!
  have hΦ_props : ∀ x ∈ W,
      Φ x ∈ Delta (VertY n N) ∧
      (∃ σ ∈ White, ∀ v : BoxVert n N, 0 < Φ x (some (some v)) → v.1 ∈ kuhnSet σ.1 σ.2) ∧
      (0 < Φ x none → (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card ≤ n - 1) ∧
      (0 < Φ x (some none) →
        OnOneBdryFace N ((Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).image Subtype.val)) := by
    intro x hxW
    let lam := r (radContr (x, timeFn x))
    have hlam_Z : lam ∈ geomReal Z := hr_maps _ (hrad_maps x hxW (timeFn x) (htime_mem x))
    by_cases hK₀ : lam ∈ geomReal K₀
    · have hΦeq : Φ x = liftΔ lam := hψ_eq_K₀ lam hK₀
      rw [hΦeq]
      obtain ⟨s, hsK₀, hlams⟩ := mem_iUnion₂.mp hK₀
      have hs_spec := (Finset.mem_filter.mp hsK₀).2
      have hlamD := hlams.1
      have hP0 : liftΔ lam none = 0 := rfl
      refine ⟨liftΔ_mem_Delta hlamD, ?_, fun h => by linarith, fun hinf => ?_⟩
      · rcases hs_spec.2 with ⟨_, σ, hσW, hsub⟩ | ⟨_, _, hemp | ⟨σ, hσW, hsub⟩⟩
        · refine ⟨σ, hσW, fun v hv => hsub (mem_unliftLat.mpr ⟨v.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩)⟩
        · obtain ⟨σw, hσw⟩ := hWhite_ne
          refine ⟨σw, hσw, fun v hv => ?_⟩
          have hmem_s : (some v : VertS n N) ∈ s :=
            (mem_geomSimp_iff_bSupp hlamD).mp hlams (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          have : (some v : VertS n N) ∈ s.erase none := Finset.mem_erase.mpr ⟨Option.some_ne_none _, hmem_s⟩
          rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
        · refine ⟨σ, hσW, fun v hv => hsub (mem_unliftLat.mpr ⟨v.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩)⟩
      · rcases hs_spec.2 with ⟨hnone, _, _, _⟩ | ⟨_, hface, _⟩
        · exfalso; have := hlams.2 none hnone; change lam none = 0 at this; change 0 < lam none at hinf; linarith
        · obtain ⟨i, hi | hi⟩ := hface
          · refine ⟨i, Or.inl fun v hv => ?_⟩
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            have hwpos : 0 < lam (some w) := (Finset.mem_filter.mp hw).2
            exact hi w.1 (mem_unliftLat.mpr ⟨w.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos⟩)⟩)
          · refine ⟨i, Or.inr fun v hv => ?_⟩
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            have hwpos : 0 < lam (some w) := (Finset.mem_filter.mp hw).2
            exact hi w.1 (mem_unliftLat.mpr ⟨w.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos⟩)⟩)
    · -- lam ∈ geomReal (Z \ K₀) → Φ x ∈ ConeC!
      obtain ⟨s, hsZ, hlams⟩ := mem_iUnion₂.mp hlam_Z
      have hsNotK₀ : s ∉ K₀ := fun h => hK₀ (mem_iUnion₂.mpr ⟨s, h, hlams⟩)
      obtain ⟨hD, hinf0, S, hScard, ⟨σw, hσw, hSW⟩, hΦS⟩ := hψ_C s (Finset.mem_sdiff.mpr ⟨hsZ, hsNotK₀⟩) lam hlams
      refine ⟨hD, ⟨σw, hσw, fun v hv => hSW (hΦS v hv)⟩, fun _ => ?_, fun hinf => by linarith⟩
      have hinj : Function.Injective (Subtype.val : BoxVert n N → Lat n) := Subtype.val_injective
      calc (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card
          = ((Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).image Subtype.val).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ S.card := Finset.card_le_card fun y hy => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
            exact hΦS v (Finset.mem_filter.mp hv).2
        _ ≤ n - 1 := hScard
  -- Φ on W ∩ B equals liftΔ (embedPhi n N x)!
  have hΦ_on_B : ∀ x ∈ W, x ∈ B → Φ x = liftΔ (embedPhi n N x) := by
    intro x hxW hxB
    have htime0 : timeFn x = 0 := by
      simp only [timeFn, Metric.infDist_zero_of_mem hxB, zero_div]
      exact min_eq_right zero_le_one
    have hrad0 : radContr (x, timeFn x) = embedPhi n N x := by
      rw [htime0]; exact hrad_0 x hxW
    have hxQ : ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := by
      have : x ∈ B ∪ W := Or.inr hxW; rwa [← hQ_eq] at this
    have hembD := hembedD x hxQ
    obtain ⟨σw, hσw, hxσw⟩ := mem_iUnion₂.mp hxW
    have hsupp_w : bSupp (embedPhi n N x) ⊆ liftKuhn σw (hWhite_sub hσw) := by
      intro u hu
      have hpos := (Finset.mem_filter.mp hu).2
      cases u with
      | none => simp [embedPhi] at hpos
      | some v =>
        rw [mem_liftLat]; refine ⟨v, rfl, ?_⟩
        by_contra hnot; linarith [phi_eq_zero_of_notMem_kuhnSet hxσw hnot]
    have hK₀_mem : embedPhi n N x ∈ geomReal K₀ := by
      have hsupp_ne : (bSupp (embedPhi n N x)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∀ u, embedPhi n N x u = 0 := fun u => le_antisymm (by
          by_contra hpos
          have : u ∈ bSupp (embedPhi n N x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hpos⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this) (hembD.1 u)
        linarith [hembD.2, Finset.sum_eq_zero (s := Finset.univ) fun u _ => h0 u]
      have hinK₀ : bSupp (embedPhi n N x) ∈ K₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hsupp_ne, Or.inl ⟨(subset_liftLat_iff.mp hsupp_w).1, σw, hσw,
          (subset_liftLat_iff.mp hsupp_w).2⟩⟩
      exact (mem_geomReal_iff hembD).mpr ⟨bSupp (embedPhi n N x), hinK₀, le_rfl⟩
    dsimp only [Φ]
    rw [hrad0, hr_fix _ hK₀_mem, hψ_eq_K₀ _ hK₀_mem]
  -- Φ when infDist x B ≥ √n equals deltaPt (some none)!
  have hΦ_far : ∀ x ∈ W, Real.sqrt (n : ℝ) ≤ Metric.infDist x B →
      Φ x = deltaPt (some none : VertY n N) := by
    intro x hxW hfar
    have htime1 : timeFn x = 1 := min_eq_left ((one_le_div hsqn_pos).mpr hfar)
    have hrad1 : radContr (x, timeFn x) = deltaPt (none : VertS n N) := by
      rw [htime1]; exact hrad_1 x hxW
    have hinf_K₀ : deltaPt (none : VertS n N) ∈ geomReal K₀ := by
      have h0inK₀ : ({none} : Finset (VertS n N)) ∈ K₀ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.singleton_nonempty none,
          Or.inr ⟨Finset.mem_singleton_self none, ⟨⟨0, hn_pos⟩, Or.inl fun v hv => by
            simp [unliftLat] at hv⟩, Or.inl (by simp)⟩⟩
      refine mem_iUnion₂.mpr ⟨{none}, h0inK₀, deltaPt_mem_Delta none, fun u hu => ?_⟩
      simp [deltaPt, show u ≠ none from fun h => hu (Finset.mem_singleton.mpr h)]
    dsimp only [Φ]
    rw [hrad1, hr_fix _ hinf_K₀, hψ_eq_K₀ _ hinf_K₀]
    funext w; cases w with
    | none => rfl
    | some u => cases u <;> rfl
  -- 8. Choose ε = 1 / (n + 4) and δ₁ > 0 by compactness of W!
  exact ⟨Φ, hΦ_cont, hΦ_props, hΦ_on_B, hΦ_far⟩

/-- Core unit-grid theorem: produces `(m, I, D, V, q)` satisfying all conditions of `H2`
given a well-margined compact connected carrier `C₀` on the unit grid. -/
private theorem h2_unit_grid (n : ℕ) (hn : 2 ≤ n)
    (U K C₀ : Set (Space n)) (_hU : IsOpen U) (_hK : IsCompact K) (hKne : K.Nonempty)
    (hC₀ : IsCompact C₀) (hC₀conn : IsConnected C₀) (hKC₀ : K ⊆ C₀)
    (hC₀U : ∀ y ∈ C₀, ball y (4 * Real.sqrt (n : ℝ)) ⊆ U)
    (_hKball : ∀ y ∈ K, ball y (2 * Real.sqrt (n : ℝ)) ⊆ C₀)
    (R : ℝ) (_hR : 0 < R) :
    ∃ (m : ℕ) (I D : Set (Space n)) (V : Fin m → Set (Space n)) (q : Fin m → Space n),
      IsOpen I ∧ K ⊆ I ∧ closure I ⊆ D ∧ IsCompact D ∧ D ⊆ U ∧
      (∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ closure (V i) ⊆ U \ K) ∧
      (∀ x ∈ D, x ∈ I ∨ ∃ i, x ∈ V i) ∧
      ∀ (x : Space n) (a : ℝ) (w : Fin m → ℝ),
        0 ≤ a → (x ∉ I → a = 0) → (∀ i, 0 ≤ w i) → (∀ i, x ∉ V i → w i = 0) →
        let s := a + ∑ i, w i
        let z := s⁻¹ • (a • x + ∑ i, w i • q i)
        0 < s →
        (x ∈ D → x ∉ K → z ∉ K) ∧
        (x ∉ D → ‖z‖ ≤ R → ∃ A : Finset (Fin m), A.card < n ∧ ∀ i ∉ A, x ∉ closure (V i)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn_pos : 0 < n := by omega
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  -- 1. Choose integer cube half-side N large enough for both R and C₀ with wide margins
  obtain ⟨M, hM⟩ := hC₀.isBounded.subset_closedBall (0 : Space n)
  let N : ℕ := max 4 (Nat.ceil (max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)))
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN_R : R + 1 < (N : ℝ) := by
    have h1 : max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4) ≤ (N : ℝ) := by
      have hle : Nat.ceil (max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)) ≤ N := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    linarith [le_max_left (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)]
  have hN_C₀ : ∀ y ∈ C₀, ∀ i : Fin n,
      -(N : ℝ) + 4 * Real.sqrt (n : ℝ) + 3 ≤ y i ∧ y i ≤ (N : ℝ) - 4 * Real.sqrt (n : ℝ) - 3 := by
    intro y hy i
    have hnorm : ‖y‖ ≤ M := by
      have := Metric.mem_closedBall.mp (hM hy); rwa [dist_zero_right] at this
    have hcoord : |y i| ≤ max M 0 :=
      (PiLp.norm_apply_le y i).trans (hnorm.trans (le_max_left M 0))
    have hle : max M 0 + 4 * Real.sqrt (n : ℝ) + 4 ≤ (N : ℝ) := by
      have h1 : Nat.ceil (max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)) ≤ N := le_max_right _ _
      exact (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
    obtain ⟨h1, h2⟩ := abs_le.mp hcoord
    constructor <;> linarith
  -- 2. Partition topQ n N into Black (meeting C₀) and White
  let Black : Finset (KuhnIdx n) :=
    (topQ n N).filter (fun σ => (kuhnSimp σ.1 σ.2 ∩ C₀).Nonempty)
  let White : Finset (KuhnIdx n) := topQ n N \ Black
  let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
  let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
  have hBlack_sub : Black ⊆ topQ n N := Finset.filter_subset _ _
  have hWhite_sub : White ⊆ topQ n N := Finset.sdiff_subset
  -- Black is strictly interior to [-N, N]^n
  have hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ) := by
    intro σ hσ i
    obtain ⟨y, hyσ, hyC₀⟩ := (Finset.mem_filter.mp hσ).2
    have hyi := hN_C₀ y hyC₀ i
    have hσi := hyσ.1 i
    have h1 : -(N : ℝ) + 2 ≤ (σ.1 i : ℝ) := by linarith
    have h2 : (σ.1 i : ℝ) + 2 ≤ (N : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hBlack_ne : Black.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hKne
    have hyC : y₀ ∈ C₀ := hKC₀ hy₀
    have hcube : ∀ i : Fin n, -(N : ℝ) ≤ y₀ i ∧ y₀ i ≤ (N : ℝ) := fun i => by
      have := hN_C₀ y₀ hyC i; constructor <;> linarith
    obtain ⟨c, π, hc, hy⟩ := exists_kuhnSimp_mem_cube N (by omega) hcube
    exact ⟨(c, π), Finset.mem_filter.mpr ⟨mem_topQ.mpr hc, ⟨y₀, hy, hyC⟩⟩⟩
  have hB_closed : IsClosed B :=
    Black.finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
  have hW_closed : IsClosed W :=
    White.finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
  have hQ_eq : {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} = B ∪ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, π, hc, hxσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hx
      have htop : (c, π) ∈ topQ n N := mem_topQ.mpr hc
      by_cases hb : (c, π) ∈ Black
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hb, hxσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨htop, hb⟩, hxσ⟩)
    · rintro (hx | hx)
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hBlack_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hWhite_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
  have hQ_compact : IsCompact {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
        (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall (0 : Space n)]
      refine ⟨(N : ℝ) * Real.sqrt (n : ℝ), fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, (N : ℝ) ^ 2) := by
            apply Real.sqrt_le_sqrt; apply Finset.sum_le_sum; intro i _
            rw [Real.norm_eq_abs]
            have hi := hx i
            have habs : |x i| ≤ (N : ℝ) := abs_le.mpr ⟨hi.1, hi.2⟩
            nlinarith [abs_nonneg (x i), sq_abs (x i)]
        _ = Real.sqrt ((n : ℝ) * (N : ℝ) ^ 2) := by simp
        _ = (N : ℝ) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Nat.cast_nonneg N), mul_comm]
  have hB_compact : IsCompact B :=
    hQ_compact.of_isClosed_subset hB_closed (hQ_eq ▸ subset_union_left)
  have hW_compact : IsCompact W :=
    hQ_compact.of_isClosed_subset hW_closed (hQ_eq ▸ subset_union_right)
  have hB_ne : B.Nonempty := by
    obtain ⟨σ, hσ⟩ := hBlack_ne
    obtain ⟨y, hy, _⟩ := (Finset.mem_filter.mp hσ).2
    exact ⟨y, mem_iUnion₂.mpr ⟨σ, hσ, hy⟩⟩
  -- K ⊆ B and W ∩ K = ∅
  have hKB : K ⊆ B := by
    intro y hy
    have hyC := hKC₀ hy
    obtain ⟨c, π, hc, hyσ⟩ := exists_kuhnSimp_mem_cube N (by omega)
      (fun i => by have := hN_C₀ y hyC i; constructor <;> linarith)
    exact mem_iUnion₂.mpr ⟨(c, π), Finset.mem_filter.mpr ⟨mem_topQ.mpr hc, ⟨y, hyσ, hyC⟩⟩, hyσ⟩
  have hW_disj_K : ∀ x ∈ W, x ∉ K := by
    intro x hx hxK
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
    have hσB : σ ∈ Black := Finset.mem_filter.mpr ⟨hWhite_sub hσ, ⟨x, hxσ, hKC₀ hxK⟩⟩
    exact (Finset.mem_sdiff.mp hσ).2 hσB
  -- Margin around B: every point with infDist x B < 2 * √n lies in U and strictly inside (-N, N)^n
  have hB_margin : ∀ x : Space n, Metric.infDist x B < 2 * Real.sqrt (n : ℝ) →
      x ∈ U ∧ ∀ i : Fin n, -(N : ℝ) < x i ∧ x i < (N : ℝ) := by
    intro x hx
    obtain ⟨b, hbB, hxb⟩ := (Metric.infDist_lt_iff hB_ne).mp hx
    obtain ⟨σ, hσ, hbσ⟩ := mem_iUnion₂.mp hbB
    obtain ⟨y, hyσ, hyC⟩ := (Finset.mem_filter.mp hσ).2
    have hby : dist b y ≤ Real.sqrt (n : ℝ) := kuhnSimp_diam_le hbσ hyσ
    have hxy : dist x y < 3 * Real.sqrt (n : ℝ) := by
      calc dist x y ≤ dist x b + dist b y := dist_triangle x b y
        _ < 2 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by linarith
        _ = 3 * Real.sqrt (n : ℝ) := by ring
    refine ⟨hC₀U y hyC (Metric.mem_ball.mpr (by linarith)), fun i => ?_⟩
    have hcoord : |x i - y i| ≤ dist x y := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (x - y) i
    have hyi := hN_C₀ y hyC i
    obtain ⟨h1, h2⟩ := abs_le.mp hcoord
    constructor <;> linarith
  -- 3. Facet-connectivity of Black
  have hBlack_conn : ∀ σ₁ ∈ Black, ∀ σ₂ ∈ Black,
      Relation.ReflTransGen (fun a b => a ∈ Black ∧ b ∈ Black ∧ FacetAdj a b) σ₁ σ₂ := by
    intro σ₁ hσ₁ σ₂ hσ₂
    let Comp : Finset (KuhnIdx n) :=
      Black.filter (fun σ => Relation.ReflTransGen (fun a b => a ∈ Black ∧ b ∈ Black ∧ FacetAdj a b) σ₁ σ)
    by_contra hnot
    have hσ₂_not : σ₂ ∈ Black \ Comp :=
      Finset.mem_sdiff.mpr ⟨hσ₂, fun h => hnot (Finset.mem_filter.mp h).2⟩
    have hσ₁_in : σ₁ ∈ Comp :=
      Finset.mem_filter.mpr ⟨hσ₁, Relation.ReflTransGen.refl⟩
    let S₁ : Set (Space n) := ⋃ σ ∈ Comp, kuhnSimp σ.1 σ.2
    let S₂ : Set (Space n) := ⋃ σ ∈ Black \ Comp, kuhnSimp σ.1 σ.2
    have hS₁c : IsClosed S₁ := Comp.finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
    have hS₂c : IsClosed S₂ := (Black \ Comp).finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
    have hC₀cov : C₀ ⊆ S₁ ∪ S₂ := by
      intro y hy
      obtain ⟨c, π, hc, hyσ⟩ := exists_kuhnSimp_mem_cube N (by omega)
        (fun i => by have := hN_C₀ y hy i; constructor <;> linarith)
      have hb : (c, π) ∈ Black := Finset.mem_filter.mpr ⟨mem_topQ.mpr hc, ⟨y, hyσ, hy⟩⟩
      by_cases hcomp : (c, π) ∈ Comp
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hcomp, hyσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨hb, hcomp⟩, hyσ⟩)
    have hne1 : (C₀ ∩ S₁).Nonempty := by
      obtain ⟨y, hyσ, hyC⟩ := (Finset.mem_filter.mp hσ₁).2
      exact ⟨y, hyC, mem_iUnion₂.mpr ⟨σ₁, hσ₁_in, hyσ⟩⟩
    have hne2 : (C₀ ∩ S₂).Nonempty := by
      obtain ⟨y, hyσ, hyC⟩ := (Finset.mem_filter.mp hσ₂).2
      exact ⟨y, hyC, mem_iUnion₂.mpr ⟨σ₂, hσ₂_not, hyσ⟩⟩
    -- By connectedness of C₀, S₁ and S₂ must meet inside C₀!
    have hmeet : (C₀ ∩ (S₁ ∩ S₂)).Nonempty := by
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have h1 := hC₀conn.isPreconnected S₁ᶜ S₂ᶜ hS₁c.isOpen_compl hS₂c.isOpen_compl
      -- Use isPreconnected_iff_subset_of_disjoint_closed directly!
      have hdisj' : Disjoint (C₀ ∩ S₁) (C₀ ∩ S₂) := by
        rw [Set.disjoint_iff]; intro y ⟨⟨hyC, hy1⟩, ⟨_, hy2⟩⟩
        have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hyC, hy1, hy2⟩
        rw [hdisj] at this; exact this
      -- Wait: if C₀ ⊆ S₁ ∪ S₂ and C₀ ∩ S₁ ∩ S₂ = ∅, then U₁ = S₂ᶜ, U₂ = S₁ᶜ are open and separate C₀!
      have hcov_open : C₀ ⊆ S₂ᶜ ∪ S₁ᶜ := fun y hy => by
        by_cases h2 : y ∈ S₂
        · right; intro h1; have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hy, h1, h2⟩; rw [hdisj] at this; exact this
        · exact Or.inl h2
      have hne1' : (C₀ ∩ S₂ᶜ).Nonempty := by
        obtain ⟨y, hyC, hy1⟩ := hne1
        refine ⟨y, hyC, fun hy2 => ?_⟩
        have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hyC, hy1, hy2⟩; rw [hdisj] at this; exact this
      have hne2' : (C₀ ∩ S₁ᶜ).Nonempty := by
        obtain ⟨y, hyC, hy2⟩ := hne2
        refine ⟨y, hyC, fun hy1 => ?_⟩
        have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hyC, hy1, hy2⟩; rw [hdisj] at this; exact this
      obtain ⟨y, hyC, hy2c, hy1c⟩ :=
        hC₀conn.isPreconnected S₂ᶜ S₁ᶜ hS₂c.isOpen_compl hS₁c.isOpen_compl hcov_open hne1' hne2'
      rcases hC₀cov hyC with h1 | h2
      · exact hy1c h1
      · exact hy2c h2
    obtain ⟨p, hpC, hp1, hp2⟩ := hmeet
    obtain ⟨σ_a, hσ_a, hp_a⟩ := mem_iUnion₂.mp hp1
    obtain ⟨σ_b, hσ_b, hp_b⟩ := mem_iUnion₂.mp hp2
    -- Support face τ = {v ∈ kuhnSet σ_a | 0 < phi v p}
    let τ : Finset (Lat n) := (kuhnSet σ_a.1 σ_a.2).filter (fun v => 0 < phi v p)
    have hτne : τ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∀ v ∈ kuhnSet σ_a.1 σ_a.2, phi v p = 0 := fun v hv => by
        apply le_antisymm _ (phi_nonneg v p)
        by_contra hpos
        have : v ∈ τ := Finset.mem_filter.mpr ⟨hv, not_le.mp hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hsum0 : ∑ v ∈ kuhnSet σ_a.1 σ_a.2, phi v p = 0 := Finset.sum_eq_zero h0
      linarith [sum_phi_kuhnSet hp_a]
    have hτ_a : τ ⊆ kuhnSet σ_a.1 σ_a.2 := Finset.filter_subset _ _
    have hτ_b : τ ⊆ kuhnSet σ_b.1 σ_b.2 := by
      intro v hv
      have hvpos := (Finset.mem_filter.mp hv).2
      by_contra hnotb
      linarith [phi_eq_zero_of_notMem_kuhnSet hp_b hnotb]
    -- Every Kuhn simplex containing τ contains p (by convexity) and therefore lies in Black!
    have hstar_Black : ∀ σ : KuhnIdx n, τ ⊆ kuhnSet σ.1 σ.2 → σ ∈ Black := by
      intro σ hτσ
      have hsum_τ : ∑ v ∈ τ, phi v p = 1 := by
        rw [← sum_phi_kuhnSet hp_a]
        exact Finset.sum_subset hτ_a fun v hv hnv => by
          apply le_antisymm _ (phi_nonneg v p)
          by_contra hpos; exact hnv (Finset.mem_filter.mpr ⟨hv, not_le.mp hpos⟩)
      have hp_eq : ∑ v ∈ τ, phi v p • latToSpace v = p := by
        calc ∑ v ∈ τ, phi v p • latToSpace v
            = ∑ v ∈ kuhnSet σ_a.1 σ_a.2, phi v p • latToSpace v :=
              Finset.sum_subset hτ_a fun v hv hnv => by
                have h0 : phi v p = 0 := by
                  apply le_antisymm _ (phi_nonneg v p)
                  by_contra hpos; exact hnv (Finset.mem_filter.mpr ⟨hv, not_le.mp hpos⟩)
                rw [h0, zero_smul]
          _ = p := sum_phi_smul_kuhnSet hp_a
      have hp_mem : p ∈ kuhnSimp σ.1 σ.2 := by
        rw [← hp_eq]
        exact (convex_kuhnSimp σ.1 σ.2).sum_mem (fun v _ => phi_nonneg v p) hsum_τ
          (fun v hv => latToSpace_mem_kuhnSimp_of_mem (hτσ hv))
      have htop : σ ∈ topQ n N := by
        rw [mem_topQ]
        intro i
        have hpi := hN_C₀ p hpC i
        have hσi := hp_mem.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by linarith
        have h2 : (σ.1 i : ℝ) < (N : ℝ) := by linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact Finset.mem_filter.mpr ⟨htop, ⟨p, hp_mem, hpC⟩⟩
    have hchain := star_facet_connected hn_pos τ hτne σ_a σ_b hτ_a hτ_b
    have hlift_B : ∀ a b : KuhnIdx n,
        Relation.ReflTransGen (fun x y => τ ⊆ kuhnSet x.1 x.2 ∧ τ ⊆ kuhnSet y.1 y.2 ∧ FacetAdj x y) a b →
        Relation.ReflTransGen (fun x y => x ∈ Black ∧ y ∈ Black ∧ FacetAdj x y) a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ⟨hstar_Black _ hstep.1, hstar_Black _ hstep.2.1, hstep.2.2⟩
    have hchain_B : Relation.ReflTransGen (fun a b => a ∈ Black ∧ b ∈ Black ∧ FacetAdj a b) σ_a σ_b :=
      hlift_B σ_a σ_b hchain
    have hσ_b_in : σ_b ∈ Comp :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hσ_b).1,
        (Finset.mem_filter.mp hσ_a).2.trans hchain_B⟩
    exact (Finset.mem_sdiff.mp hσ_b).2 hσ_b_in
  -- 4. Spanning-tree order on Black and collapse retraction r : |Σ \ {σ₀}| → |Z|
  obtain ⟨L_B, hLB_nd, hLB_to, hLB_ne, hLB_tree⟩ :=
    exists_spanning_order FacetAdj Black hBlack_ne hBlack_conn
  have hLB_len_pos : 0 < L_B.length := List.length_pos_of_ne_nil hLB_ne
  let σ₀ : KuhnIdx n := L_B[0]'hLB_len_pos
  have hσ₀_Black : σ₀ ∈ Black := by
    rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
  -- Helper: lifted vertex set of any σ ∈ topQ n N
  obtain ⟨Φ, hΦ_cont, hΦ_props, hΦ_on_B, hΦ_far⟩ :=
    exists_phi_map hn hN4 Black hBlack_sub hBlack_int L_B hLB_nd hLB_to hLB_len_pos hLB_tree
  let ε : ℝ := 1 / ((n : ℝ) + 4)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have hε_pig : ε < (1 - 2 * ε) / ((n : ℝ) + 1) := by
    dsimp [ε]
    have hd1 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have h1 : 1 - 2 * (1 / ((n : ℝ) + 4)) = ((n : ℝ) + 2) / ((n : ℝ) + 4) := by field_simp; ring
    rw [h1]
    have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 4) * ((n : ℝ) + 4) = (n : ℝ) + 2 := div_mul_cancel₀ _ hd1.ne'
    linarith
  -- Compactness gives δ₁ ∈ (0, √n / 2) where Φ is ε-close to liftΔ ∘ embedPhi n N on W
  have hδ₁_ex : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < Real.sqrt (n : ℝ) / 2 ∧
      ∀ x ∈ W, Metric.infDist x B ≤ δ₁ →
        (∀ v : BoxVert n N, |Φ x (some (some v)) - phi v.1 x| < ε) ∧
        Φ x none ≤ ε ∧ Φ x (some none) ≤ ε := by
    let BadSet : Set (Space n) :=
      {x ∈ W | (∃ v : BoxVert n N, ε ≤ |Φ x (some (some v)) - phi v.1 x|) ∨
               ε < Φ x none ∨ ε < Φ x (some none)}
    -- Actually take the closed superset with ≤ and ≥ on all three!
    let BadClosed : Set (Space n) :=
      {x ∈ W | (∃ v : BoxVert n N, ε ≤ |Φ x (some (some v)) - phi v.1 x|) ∨
               ε / 2 ≤ Φ x none ∨ ε / 2 ≤ Φ x (some none)}
    have hBC_closed : IsClosed BadClosed := by
      have h1 : IsClosed (⋃ v : BoxVert n N,
          {x ∈ W | ε ≤ |Φ x (some (some v)) - phi v.1 x|}) :=
        isClosed_iUnion_of_finite fun v => by
          have hc : ContinuousOn (fun x => |Φ x (some (some v)) - phi v.1 x|) W :=
            (((continuous_apply (some (some v))).comp_continuousOn hΦ_cont).sub
              (continuous_phi v.1).continuousOn).abs
          exact hc.preimage_isClosed_of_isClosed hW_closed isClosed_Ici
      have h2 : IsClosed {x ∈ W | ε / 2 ≤ Φ x none} :=
        ((continuous_apply none).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Ici
      have h3 : IsClosed {x ∈ W | ε / 2 ≤ Φ x (some none)} :=
        ((continuous_apply (some none)).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Ici
      have heq : BadClosed = (⋃ v : BoxVert n N, {x ∈ W | ε ≤ |Φ x (some (some v)) - phi v.1 x|}) ∪
          {x ∈ W | ε / 2 ≤ Φ x none} ∪ {x ∈ W | ε / 2 ≤ Φ x (some none)} := by
        ext x; simp only [BadClosed, mem_union, mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨hxW, ⟨v, hv⟩ | hP | hinf⟩
          · exact Or.inl (Or.inl ⟨v, hxW, hv⟩)
          · exact Or.inl (Or.inr ⟨hxW, hP⟩)
          · exact Or.inr ⟨hxW, hinf⟩
        · rintro ((⟨v, hxW, hv⟩ | ⟨hxW, hP⟩) | ⟨hxW, hinf⟩)
          · exact ⟨hxW, Or.inl ⟨v, hv⟩⟩
          · exact ⟨hxW, Or.inr (Or.inl hP)⟩
          · exact ⟨hxW, Or.inr (Or.inr hinf)⟩
      rw [heq]; exact (h1.union h2).union h3
    have hBC_compact : IsCompact BadClosed :=
      hW_compact.of_isClosed_subset hBC_closed fun _ h => h.1
    have hBC_disj : ∀ x ∈ BadClosed, 0 < Metric.infDist x B := by
      intro x ⟨hxW, hbad⟩
      by_contra hle
      have h0 : Metric.infDist x B = 0 := le_antisymm (not_lt.mp hle) Metric.infDist_nonneg
      have hxB : x ∈ B := by
        rw [← hB_closed.closure_eq]; exact (Metric.mem_closure_iff_infDist_zero hB_ne).mpr h0
      have hΦx := hΦ_on_B x hxW hxB
      rcases hbad with ⟨v, hv⟩ | hP | hinf
      · rw [hΦx] at hv; simp [liftΔ, embedPhi] at hv; linarith
      · rw [hΦx] at hP; simp [liftΔ] at hP; linarith
      · rw [hΦx] at hinf; simp [liftΔ, embedPhi] at hinf; linarith
    by_cases hBC_ne : BadClosed.Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := hBC_compact.exists_isMinOn hBC_ne
        (Metric.continuous_infDist_pt B).continuousOn
      have hmin_pos : 0 < Metric.infDist x₀ B := hBC_disj x₀ hx₀
      refine ⟨min (Real.sqrt (n : ℝ) / 4) (Metric.infDist x₀ B / 2), by positivity,
        lt_of_le_of_lt (min_le_left _ _) (by linarith), fun x hxW hle => ?_⟩
      have hx_not_BC : x ∉ BadClosed := fun hxBC => by
        have h1 : Metric.infDist x₀ B ≤ Metric.infDist x B := hx₀_min hxBC
        have h2 : Metric.infDist x B ≤ Metric.infDist x₀ B / 2 := hle.trans (min_le_right _ _)
        linarith
      simp only [BadClosed, mem_ofPred_eq, hxW, true_and, not_or, not_exists, not_le] at hx_not_BC
      exact ⟨hx_not_BC.1, by linarith [hx_not_BC.2.1], by linarith [hx_not_BC.2.2]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBC_ne
      refine ⟨Real.sqrt (n : ℝ) / 4, by positivity, by linarith, fun x hxW _ => ?_⟩
      have hx_not_BC : x ∉ BadClosed := by rw [hBC_ne]; exact Set.notMem_empty x
      simp only [BadClosed, mem_ofPred_eq, hxW, true_and, not_or, not_exists, not_le] at hx_not_BC
      exact ⟨hx_not_BC.1, by linarith [hx_not_BC.2.1], by linarith [hx_not_BC.2.2]⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_close⟩ := hδ₁_ex
  -- 9. Define m, I, V, q, D and verify EVERY conjunct of H2!
  let m := Fintype.card (BoxVert n N)
  let e : Fin m ≃ BoxVert n N := (Fintype.equivFin (BoxVert n N)).symm
  let I : Set (Space n) := {x : Space n | Metric.infDist x B < δ₁}
  let O_open : Set (Space n) :=
    {x : Space n | (∀ j : Fin n, -(N : ℝ) < x j ∧ x j < (N : ℝ)) ∧
      x ∉ B ∧ δ₁ / 2 < Metric.infDist x B}
  let V : Fin m → Set (Space n) := fun i =>
    {x ∈ O_open | ε < Φ x (some (some (e i)))}
  let q : Fin m → Space n := fun i => latToSpace (e i).1
  let D : Set (Space n) :=
    closure I ∪ {x ∈ W | Φ x none ≤ ε ∧ Φ x (some none) ≤ ε}
  have hI_open : IsOpen I := isOpen_lt (Metric.continuous_infDist_pt B) continuous_const
  have hI_cl_sub : closure I ⊆ {x : Space n | Metric.infDist x B ≤ δ₁} :=
    closure_minimal (fun x (hx : Metric.infDist x B < δ₁) => (le_of_lt hx : Metric.infDist x B ≤ δ₁)) (isClosed_le (Metric.continuous_infDist_pt B) continuous_const)
  have hO_open : IsOpen O_open := by
    have h1 : IsOpen {x : Space n | ∀ j : Fin n, -(N : ℝ) < x j ∧ x j < (N : ℝ)} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).inter
        (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const)
    exact h1.inter (hB_closed.isOpen_compl.inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt B)))
  have hO_sub_W : O_open ⊆ W := by
    intro x ⟨hcube, hxnotB, _⟩
    have hxQ : x ∈ B ∪ W := hQ_eq ▸ fun j => ⟨(hcube j).1.le, (hcube j).2.le⟩
    exact hxQ.resolve_left hxnotB
  have hV_open : ∀ i : Fin m, IsOpen (V i) := by
    intro i
    have hcont_O : ContinuousOn (fun x => Φ x (some (some (e i)))) O_open :=
      ((continuous_apply (some (some (e i)))).comp_continuousOn hΦ_cont).mono hO_sub_W
    exact hcont_O.isOpen_inter_preimage hO_open isOpen_Ioi
  have hV_sub_closed : ∀ i : Fin m,
      V i ⊆ {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B ∧ Metric.infDist x B ≤ Real.sqrt (n : ℝ) ∧
        ε ≤ Φ x (some (some (e i)))} := by
    intro i x ⟨hxO, hΦgt⟩
    have hxW := hO_sub_W hxO
    refine ⟨hxW, hxO.2.2.le, ?_, hΦgt.le⟩
    by_contra hfar
    have h1 := hΦ_far x hxW (le_of_not_ge hfar)
    rw [h1] at hΦgt; simp [deltaPt] at hΦgt; linarith
  have hV_cl_sub : ∀ i : Fin m,
      closure (V i) ⊆ {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B ∧ Metric.infDist x B ≤ Real.sqrt (n : ℝ) ∧
        ε ≤ Φ x (some (some (e i)))} := by
    intro i
    apply closure_minimal (hV_sub_closed i)
    have h1 : IsClosed {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B} :=
      hW_closed.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt B))
    have h2 : IsClosed {x ∈ W | Metric.infDist x B ≤ Real.sqrt (n : ℝ)} :=
      hW_closed.inter (isClosed_le (Metric.continuous_infDist_pt B) continuous_const)
    have h3 : IsClosed {x ∈ W | ε ≤ Φ x (some (some (e i)))} :=
      ((continuous_apply (some (some (e i)))).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
        hW_closed isClosed_Ici
    have heq : {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B ∧ Metric.infDist x B ≤ Real.sqrt (n : ℝ) ∧
        ε ≤ Φ x (some (some (e i)))} =
        {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B} ∩ {x ∈ W | Metric.infDist x B ≤ Real.sqrt (n : ℝ)} ∩
        {x ∈ W | ε ≤ Φ x (some (some (e i)))} := by ext x; simp; tauto
    rw [heq]; exact (h1.inter h2).inter h3
  have hD_closed : IsClosed D := by
    have h2 : IsClosed {x ∈ W | Φ x none ≤ ε ∧ Φ x (some none) ≤ ε} := by
      have ha : IsClosed {x ∈ W | Φ x none ≤ ε} :=
        ((continuous_apply none).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Iic
      have hb : IsClosed {x ∈ W | Φ x (some none) ≤ ε} :=
        ((continuous_apply (some none)).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Iic
      have heq : {x ∈ W | Φ x none ≤ ε ∧ Φ x (some none) ≤ ε} =
          {x ∈ W | Φ x none ≤ ε} ∩ {x ∈ W | Φ x (some none) ≤ ε} := by ext x; simp
      rw [heq]; exact ha.inter hb
    exact isClosed_closure.union h2
  have hD_sub_Q : D ⊆ {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} := by
    intro x hx
    rcases hx with hxI | ⟨hxW, _⟩
    · have hle : Metric.infDist x B ≤ δ₁ := hI_cl_sub hxI
      have hm := (hB_margin x (by linarith)).2
      exact fun i => ⟨(hm i).1.le, (hm i).2.le⟩
    · have : x ∈ B ∪ W := Or.inr hxW; rwa [← hQ_eq] at this
  refine ⟨m, I, D, V, q, hI_open, fun y hy => by
      change Metric.infDist y B < δ₁
      rw [Metric.infDist_zero_of_mem (hKB hy)]; exact hδ₁_pos,
    subset_union_left, hQ_compact.of_isClosed_subset hD_closed hD_sub_Q, ?_, ?_, ?_, ?_⟩
  · -- D ⊆ U
    intro x hx
    rcases hx with hxI | ⟨hxW, _, hinf_le⟩
    · have hle : Metric.infDist x B ≤ δ₁ := hI_cl_sub hxI
      exact (hB_margin x (by linarith)).1
    · have hlt : Metric.infDist x B < Real.sqrt (n : ℝ) := by
        by_contra hge
        have h1 := hΦ_far x hxW (not_lt.mp hge)
        rw [h1] at hinf_le; simp [deltaPt] at hinf_le; linarith
      exact (hB_margin x (by linarith)).1
  · -- V i open, closure (V i) compact, closure (V i) ⊆ U \ K
    intro i
    refine ⟨hV_open i,
      hW_compact.of_isClosed_subset isClosed_closure ((hV_cl_sub i).trans fun _ h => h.1),
      fun x hx => ?_⟩
    obtain ⟨hxW, _, hle_sq, _⟩ := hV_cl_sub i hx
    exact ⟨(hB_margin x (by linarith)).1, hW_disj_K x hxW⟩
  · -- ∀ x ∈ D, x ∈ I ∨ ∃ i, x ∈ V i
    intro x hxD
    by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · right
      have hge_δ₁ : δ₁ ≤ Metric.infDist x B := not_lt.mp hxI
      have hnotB : x ∉ B := fun hB => by
        rw [Metric.infDist_zero_of_mem hB] at hge_δ₁; linarith
      have hxW_and_bd : x ∈ W ∧ Φ x none ≤ ε ∧ Φ x (some none) ≤ ε ∧
          Metric.infDist x B < Real.sqrt (n : ℝ) := by
        rcases hxD with hxcl | ⟨hxW, hP, hinf⟩
        · have hle : Metric.infDist x B ≤ δ₁ := hI_cl_sub hxcl
          have hm := (hB_margin x (by linarith)).2
          have hxW : x ∈ W := (hQ_eq ▸ fun j => ⟨(hm j).1.le, (hm j).2.le⟩ : x ∈ B ∪ W).resolve_left hnotB
          have hcl := hδ₁_close x hxW hle
          exact ⟨hxW, hcl.2.1, hcl.2.2, by linarith⟩
        · have hlt : Metric.infDist x B < Real.sqrt (n : ℝ) := by
            by_contra hge
            have h1 := hΦ_far x hxW (not_lt.mp hge)
            rw [h1] at hinf; simp [deltaPt] at hinf; linarith
          exact ⟨hxW, hP, hinf, hlt⟩
      obtain ⟨hxW, hP_le, hinf_le, hlt_sq⟩ := hxW_and_bd
      obtain ⟨hΦD, ⟨σw, hσw, hΦσw⟩, _, _⟩ := hΦ_props x hxW
      -- Sum over v ∈ BoxVert with v.1 ∈ kuhnSet σw equals 1 - Φ x none - Φ x (some none) ≥ 1 - 2 ε
      let S_reg : Finset (BoxVert n N) := Finset.univ.filter fun v => v.1 ∈ kuhnSet σw.1 σw.2
      have hS_card : S_reg.card ≤ n + 1 := by
        calc S_reg.card = (S_reg.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (kuhnSet σw.1 σw.2).card := Finset.card_le_card fun y hy => by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
              exact (Finset.mem_filter.mp hv).2
          _ = n + 1 := card_kuhnSet σw.1 σw.2
      have hsum_reg : ∑ v ∈ S_reg, Φ x (some (some v)) = 1 - Φ x none - Φ x (some none) := by
        have htot := hΦD.2
        rw [Fintype.sum_option, Fintype.sum_option] at htot
        have hsub_sum : ∑ v : BoxVert n N, Φ x (some (some v)) = ∑ v ∈ S_reg, Φ x (some (some v)) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S_reg)
          intro v _ hnv
          apply le_antisymm _ (hΦD.1 (some (some v)))
          by_contra hpos
          exact hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦσw v (not_le.mp hpos)⟩)
        linarith
      have hex_v : ∃ v ∈ S_reg, ε < Φ x (some (some v)) := by
        by_contra hall; push Not at hall
        have hle1 : ∑ v ∈ S_reg, Φ x (some (some v)) ≤ (S_reg.card : ℝ) * ε := by
          calc ∑ v ∈ S_reg, Φ x (some (some v))
              ≤ ∑ _v ∈ S_reg, ε := Finset.sum_le_sum hall
            _ = (S_reg.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
        have hle2 : (S_reg.card : ℝ) * ε ≤ ((n : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) hε_pos.le
        have hgt : ((n : ℝ) + 1) * ε < 1 - 2 * ε := by linarith [(lt_div_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).mp hε_pig]
        linarith
      obtain ⟨v, _, hv_gt⟩ := hex_v
      refine ⟨e.symm v, ⟨(hB_margin x (by linarith)).2, hnotB, by linarith⟩, by simpa using hv_gt⟩
  · -- Convex combination rule!
    intro x a w ha ha0 hw hw0 s z hs
    constructor
    · -- Condition (1): x ∈ D → x ∉ K → z ∉ K
      intro hxD hxnotK
      by_cases hw_all0 : ∀ i : Fin m, w i = 0
      · have hzeq : z = x := by
          have hs_eq : s = a := by dsimp only [s]; rw [Finset.sum_eq_zero fun i _ => hw_all0 i, add_zero]
          have ha_pos : 0 < a := hs_eq ▸ hs
          dsimp only [z]
          simp only [hw_all0, zero_smul, Finset.sum_const_zero, add_zero, hs_eq,
            inv_smul_smul₀ ha_pos.ne']
        rwa [hzeq]
      · push Not at hw_all0
        obtain ⟨i₀, hi₀⟩ := hw_all0
        have hi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw i₀) (Ne.symm hi₀)
        have hxVi₀ : x ∈ V i₀ := by by_contra hnot; exact hi₀ (hw0 i₀ hnot)
        have hxW : x ∈ W := hO_sub_W hxVi₀.1
        by_cases ha_zero : a = 0
        · -- Pure convex combination of {q i : w i > 0} ⊆ kuhnSimp σw ⊆ W (disjoint from K)!
          obtain ⟨_, ⟨σw, hσw, hΦσw⟩, _, _⟩ := hΦ_props x hxW
          let Act : Finset (Fin m) := Finset.univ.filter fun i => 0 < w i
          have hsum_act : ∑ i ∈ Act, w i = ∑ i : Fin m, w i :=
            Finset.sum_subset (Finset.subset_univ Act) fun i _ hni => by
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              exact le_antisymm hni (hw i)
          have hsum_w : ∑ i ∈ Act, s⁻¹ * w i = 1 := by
            have hs_eq : s = ∑ i : Fin m, w i := by dsimp only [s]; rw [ha_zero, zero_add]
            rw [← Finset.mul_sum, hsum_act, ← hs_eq]
            exact inv_mul_cancel₀ hs.ne'
          have hz_eq : z = ∑ i ∈ Act, (s⁻¹ * w i) • q i := by
            dsimp only [z]; rw [ha_zero, zero_smul, zero_add]
            have hsub_v : ∑ i : Fin m, w i • q i = ∑ i ∈ Act, w i • q i := by
              symm; apply Finset.sum_subset (Finset.subset_univ Act); intro i _ hni
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              rw [le_antisymm hni (hw i), zero_smul]
            rw [hsub_v, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
          have hz_mem : z ∈ kuhnSimp σw.1 σw.2 := by
            rw [hz_eq]
            refine (convex_kuhnSimp σw.1 σw.2).sum_mem
              (fun i _ => mul_nonneg (inv_nonneg.mpr hs.le) (hw i)) hsum_w fun i hi => ?_
            have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
            have hxVi : x ∈ V i := by by_contra hnot; linarith [hw0 i hnot]
            exact latToSpace_mem_kuhnSimp_of_mem (hΦσw (e i) (lt_trans hε_pos hxVi.2))
          exact hW_disj_K z (mem_iUnion₂.mpr ⟨σw, hσw, hz_mem⟩)
        · -- a > 0 and some w i₀ > 0: x ∈ I ∩ W, so dist(x, B) < δ₁, so ∀ i with w i > 0, phi (e i) x > 0!
          have hxI : x ∈ I := by by_contra hnot; exact ha_zero (ha0 hnot)
          have hclose := hδ₁_close x hxW (le_of_lt hxI)
          obtain ⟨σw, hσw, hxσw⟩ := mem_iUnion₂.mp hxW
          -- Every i with w i > 0 has x ∈ V i, so Φ x (e i) > ε, so phi (e i) x > 0, so e i ∈ kuhnSet σw!
          have hactive_mem : ∀ i : Fin m, 0 < w i → q i ∈ kuhnSimp σw.1 σw.2 := by
            intro i hwi
            have hxVi : x ∈ V i := by by_contra hnot; linarith [hw0 i hnot]
            have hΦgt : ε < Φ x (some (some (e i))) := hxVi.2
            have hdiff : |Φ x (some (some (e i))) - phi (e i).1 x| < ε := hclose.1 (e i)
            have hphipos : 0 < phi (e i).1 x := by linarith [(abs_lt.mp hdiff).2]
            have hin : (e i).1 ∈ kuhnSet σw.1 σw.2 := by
              by_contra hnot; linarith [phi_eq_zero_of_notMem_kuhnSet hxσw hnot]
            exact latToSpace_mem_kuhnSimp_of_mem hin
          let Act : Finset (Fin m) := Finset.univ.filter fun i => 0 < w i
          have hsum_act : ∑ i ∈ Act, w i = ∑ i : Fin m, w i :=
            Finset.sum_subset (Finset.subset_univ Act) fun i _ hni => by
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              exact le_antisymm hni (hw i)
          have hsum_w_pos : 0 < ∑ i ∈ Act, w i := by
            rw [hsum_act]
            exact lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i₀))
          let wsum := ∑ i ∈ Act, w i
          let z_q : Space n := ∑ i ∈ Act, (wsum⁻¹ * w i) • q i
          have hz_q_mem : z_q ∈ kuhnSimp σw.1 σw.2 := by
            refine (convex_kuhnSimp σw.1 σw.2).sum_mem
              (fun i _ => mul_nonneg (inv_nonneg.mpr hsum_w_pos.le) (hw i))
              (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hsum_w_pos.ne')
              (fun i hi => hactive_mem i (Finset.mem_filter.mp hi).2)
          have hsum_vec : ∑ i : Fin m, w i • q i = wsum • z_q := by
            have hsub_v : ∑ i : Fin m, w i • q i = ∑ i ∈ Act, w i • q i := by
              symm; apply Finset.sum_subset (Finset.subset_univ Act); intro i _ hni
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              rw [le_antisymm hni (hw i), zero_smul]
            rw [hsub_v]; dsimp only [z_q]; rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_inv_cancel_left₀ hsum_w_pos.ne']
          have hz_eq : z = (s⁻¹ * a) • x + (s⁻¹ * wsum) • z_q := by
            dsimp only [z]; rw [hsum_vec, smul_add, smul_smul, smul_smul]
          have hz_mem : z ∈ kuhnSimp σw.1 σw.2 := by
            rw [hz_eq]
            exact convex_kuhnSimp σw.1 σw.2 hxσw hz_q_mem
              (mul_nonneg (inv_nonneg.mpr hs.le) ha)
              (mul_nonneg (inv_nonneg.mpr hs.le) hsum_w_pos.le)
              (by have hs_eq : a + wsum = s := by dsimp only [s, wsum]; rw [hsum_act]
                  rw [← mul_add, hs_eq]; exact inv_mul_cancel₀ hs.ne')
          exact hW_disj_K z (mem_iUnion₂.mpr ⟨σw, hσw, hz_mem⟩)
    · -- Condition (2): x ∉ D → ‖z‖ ≤ R → ∃ A, A.card < n ∧ ∀ i ∉ A, x ∉ closure (V i)
      intro hxnotD hzR
      have hxnotI : x ∉ I := fun h => hxnotD (Or.inl (subset_closure h))
      have ha_zero : a = 0 := ha0 hxnotI
      have hsum_pos : 0 < ∑ i : Fin m, w i := by
        dsimp only [s] at hs; linarith
      have hex_w : ∃ i₀ : Fin m, 0 < w i₀ := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i]
      obtain ⟨i₀, hi₀_pos⟩ := hex_w
      have hxVi₀ : x ∈ V i₀ := by by_contra hnot; linarith [hw0 i₀ hnot]
      have hxW : x ∈ W := hO_sub_W hxVi₀.1
      -- Since x ∈ W \ D, either ε < Φ x none OR ε < Φ x (some none)!
      have hP_or_inf : ε < Φ x none ∨ ε < Φ x (some none) := by
        by_contra hle; push Not at hle
        exact hxnotD (Or.inr ⟨hxW, hle.1, hle.2⟩)
      obtain ⟨_, _, hP_card, hinf_face⟩ := hΦ_props x hxW
      rcases hP_or_inf with hP_gt | hinf_gt
      · -- Apex positive: A := {i | 0 < Φ x (some (some (e i)))} has card ≤ n - 1 < n!
        let A : Finset (Fin m) := Finset.univ.filter fun i => 0 < Φ x (some (some (e i)))
        have hA_card : A.card < n := by
          have hbij : A.card = (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card := by
            have heq : A.image e = Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v)) := by
              ext v
              simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hv => ⟨e.symm v, by simpa using hv, e.apply_symm_apply v⟩⟩
            rw [← heq, Finset.card_image_of_injective _ e.injective]
          have hle := hP_card (lt_trans hε_pos hP_gt)
          omega
        refine ⟨A, hA_card, fun i hi hcl => ?_⟩
        have hge_ε := (hV_cl_sub i hcl).2.2.2
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hε_pos hge_ε⟩)
      · -- Infinity positive: all active q i lie on one boundary face ± N, forcing ‖z‖ ≥ N > R!
        exfalso
        obtain ⟨j_b, hj_hi | hj_lo⟩ := hinf_face (lt_trans hε_pos hinf_gt)
        · have hz_coord : z j_b = (N : ℝ) := by
            dsimp only [z]
            rw [ha_zero, zero_smul, zero_add]
            simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
              WithLp.ofLp_smul, Pi.smul_apply]
            have hterm : ∀ i : Fin m, w i * (q i) j_b = w i * (N : ℝ) := fun i => by
              by_cases hwi : w i = 0
              · simp [hwi]
              · have hxVi : x ∈ V i := by by_contra hnot; exact hwi (hw0 i hnot)
                have hΦpos : 0 < Φ x (some (some (e i))) := lt_trans hε_pos hxVi.2
                have hv_in : (e i).1 ∈ (Finset.univ.filter fun v : BoxVert n N =>
                    0 < Φ x (some (some v))).image Subtype.val :=
                  Finset.mem_image.mpr ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦpos⟩, rfl⟩
                have heqN := hj_hi (e i).1 hv_in
                simp only [q, latToSpace_apply, heqN, Int.cast_natCast]
            simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
            have hs_eq : s = ∑ i : Fin m, w i := by dsimp only [s]; rw [ha_zero, zero_add]
            rw [← hs_eq, inv_mul_cancel₀ hs.ne', one_mul]
          have hnorm : (N : ℝ) ≤ ‖z‖ := by
            have := PiLp.norm_apply_le z j_b
            rw [hz_coord, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at this
            exact this
          linarith
        · have hz_coord : z j_b = -(N : ℝ) := by
            dsimp only [z]
            rw [ha_zero, zero_smul, zero_add]
            simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
              WithLp.ofLp_smul, Pi.smul_apply]
            have hterm : ∀ i : Fin m, w i * (q i) j_b = w i * -(N : ℝ) := fun i => by
              by_cases hwi : w i = 0
              · simp [hwi]
              · have hxVi : x ∈ V i := by by_contra hnot; exact hwi (hw0 i hnot)
                have hΦpos : 0 < Φ x (some (some (e i))) := lt_trans hε_pos hxVi.2
                have hv_in : (e i).1 ∈ (Finset.univ.filter fun v : BoxVert n N =>
                    0 < Φ x (some (some v))).image Subtype.val :=
                  Finset.mem_image.mpr ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦpos⟩, rfl⟩
                have heqN := hj_lo (e i).1 hv_in
                simp only [q, latToSpace_apply, heqN, Int.cast_neg, Int.cast_natCast]
            simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
            have hs_eq : s = ∑ i : Fin m, w i := by dsimp only [s]; rw [ha_zero, zero_add]
            rw [← hs_eq, inv_mul_cancel₀ hs.ne', one_mul]
          have hnorm : (N : ℝ) ≤ ‖z‖ := by
            have := PiLp.norm_apply_le z j_b
            rw [hz_coord, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)] at this
            exact this
          linarith

/-- Full proof of `OMA.R_mo_115427_R2.H2` by scaling down to the unit grid. -/
theorem h2_main : OMA.R_mo_115427_R2.H2 := by
  intro n hn U hU hUconn K hK hKU hnv R hR
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨c, hcU⟩ := hUconn.nonempty
    exact hnv ⟨c, hcU, fun y hy => by rw [hemp] at hy; exact False.elim hy⟩
  obtain ⟨C₀, hC₀comp, hC₀conn, hC₀U, hKint⟩ :=
    exists_compact_connected_carrier hU hUconn hK hKU hKne
  obtain ⟨δU, hδU_pos, hδU_sub⟩ := exists_pos_ball_subset_of_isCompact hC₀comp hU hC₀U
  obtain ⟨δK, hδK_pos, hδK_sub⟩ :=
    exists_pos_ball_subset_of_isCompact hK isOpen_interior hKint
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let h : ℝ := min (δU / (5 * Real.sqrt (n : ℝ))) (δK / (3 * Real.sqrt (n : ℝ)))
  have hh_pos : 0 < h := by positivity
  -- Rescale by h⁻¹ to put the carrier onto the unit grid!
  let sc : Space n ≃ₜ Space n := Homeomorph.smulOfNeZero h⁻¹ (inv_ne_zero hh_pos.ne')
  let sc_back : Space n ≃ₜ Space n := Homeomorph.smulOfNeZero h hh_pos.ne'
  have hsc_inv : ∀ x : Space n, sc_back (sc x) = x := fun x => smul_inv_smul₀ hh_pos.ne' x
  have hsc_inv' : ∀ x : Space n, sc (sc_back x) = x := fun x => inv_smul_smul₀ hh_pos.ne' x
  have hdist_sc : ∀ x y : Space n, dist (sc_back x) (sc_back y) = h * dist x y := fun x y => by
    change dist (h • x) (h • y) = h * dist x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hh_pos]
  let U' := sc '' U
  let K' := sc '' K
  let C₀' := sc '' C₀
  have hU'_open : IsOpen U' := sc.isOpenMap U hU
  have hK'_comp : IsCompact K' := hK.image sc.continuous
  have hK'_ne : K'.Nonempty := hKne.image sc
  have hC₀'_comp : IsCompact C₀' := hC₀comp.image sc.continuous
  have hC₀'_conn : IsConnected C₀' := hC₀conn.image sc sc.continuous.continuousOn
  have hKC₀' : K' ⊆ C₀' := image_mono (hKint.trans interior_subset)
  have hC₀'U' : ∀ y ∈ C₀', ball y (4 * Real.sqrt (n : ℝ)) ⊆ U' := by
    rintro _ ⟨y, hyC₀, rfl⟩ z hz
    have h1 : dist (sc_back z) y < δU := by
      have hz' : dist z (sc y) < 4 * Real.sqrt (n : ℝ) := Metric.mem_ball.mp hz
      rw [← hsc_inv y, hdist_sc]
      have hle : h ≤ δU / (5 * Real.sqrt (n : ℝ)) := min_le_left _ _
      calc h * dist z (sc y) < h * (4 * Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left hz' hh_pos
        _ ≤ (δU / (5 * Real.sqrt (n : ℝ))) * (4 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (4 / 5) * δU := by field_simp
        _ < δU := by linarith
    exact ⟨sc_back z, hδU_sub y hyC₀ (Metric.mem_ball.mpr h1), hsc_inv' z⟩
  have hK'ball : ∀ y ∈ K', ball y (2 * Real.sqrt (n : ℝ)) ⊆ C₀' := by
    rintro _ ⟨y, hyK, rfl⟩ z hz
    have h1 : dist (sc_back z) y < δK := by
      have hz' : dist z (sc y) < 2 * Real.sqrt (n : ℝ) := Metric.mem_ball.mp hz
      rw [← hsc_inv y, hdist_sc]
      have hle : h ≤ δK / (3 * Real.sqrt (n : ℝ)) := min_le_right _ _
      calc h * dist z (sc y) < h * (2 * Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left hz' hh_pos
        _ ≤ (δK / (3 * Real.sqrt (n : ℝ))) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 / 3) * δK := by field_simp
        _ < δK := by linarith
    exact ⟨sc_back z, interior_subset (hδK_sub y hyK (Metric.mem_ball.mpr h1)), hsc_inv' z⟩
  obtain ⟨m, I', D', V', q', hI'_o, hKI', hclI', hD'_c, hD'U', hV', hcov', hrule'⟩ :=
    h2_unit_grid n hn U' K' C₀' hU'_open hK'_comp hK'_ne hC₀'_comp hC₀'_conn hKC₀'
      hC₀'U' hK'ball (h⁻¹ * R) (by positivity)
  refine ⟨m, sc_back '' I', sc_back '' D', fun i => sc_back '' V' i, fun i => sc_back (q' i),
    sc_back.isOpenMap _ hI'_o, ?_, ?_, hD'_c.image sc_back.continuous, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨sc x, hKI' ⟨x, hx, rfl⟩, hsc_inv x⟩
  · rw [← sc_back.image_closure]; exact image_mono hclI'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxU, rfl⟩ := hD'U' hy
    rwa [hsc_inv x]
  · intro i
    refine ⟨sc_back.isOpenMap _ (hV' i).1, ?_, ?_⟩
    · rw [← sc_back.image_closure]; exact (hV' i).2.1.image sc_back.continuous
    · rw [← sc_back.image_closure]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hyU', hynotK'⟩ := (hV' i).2.2 hy
      obtain ⟨x, hxU, rfl⟩ := hyU'
      rw [hsc_inv x]
      exact ⟨hxU, fun hxK => hynotK' ⟨x, hxK, rfl⟩⟩
  · rintro _ ⟨y, hyD', rfl⟩
    rcases hcov' y hyD' with hyI' | ⟨i, hyV'⟩
    · exact Or.inl ⟨y, hyI', rfl⟩
    · exact Or.inr ⟨i, y, hyV', rfl⟩
  · intro x a w ha ha0 hw hw0 s z hs
    have hmem_iff : ∀ S : Set (Space n), x ∈ sc_back '' S ↔ sc x ∈ S := fun S =>
      ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, hsc_inv']; exact hy,
       fun h => ⟨sc x, h, hsc_inv x⟩⟩
    have ha0' : sc x ∉ I' → a = 0 := fun h => ha0 (mt (hmem_iff I').mp h)
    have hw0' : ∀ i, sc x ∉ V' i → w i = 0 := fun i h => hw0 i (mt (hmem_iff (V' i)).mp h)
    let z' : Space n := s⁻¹ • (a • sc x + ∑ i, w i • q' i)
    have hz_eq : z = sc_back z' := by
      ext i
      simp only [z, z', sc, sc_back, Homeomorph.smulOfNeZero_apply, PiLp.smul_apply,
        PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hh_pos.ne']
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hres := hrule' (sc x) a w ha ha0' hw hw0' hs
    constructor
    · intro hxD hxnotK hzK
      have hxD' : sc x ∈ D' := (hmem_iff D').mp hxD
      have hxnotK' : sc x ∉ K' := fun ⟨y, hyK, hyx⟩ =>
        hxnotK (sc.injective hyx ▸ hyK)
      exact hres.1 hxD' hxnotK' ⟨z, hzK, by rw [hz_eq, hsc_inv']⟩
    · intro hxnotD hzR
      have hxnotD' : sc x ∉ D' := mt (hmem_iff D').mpr hxnotD
      have hz'R : ‖z'‖ ≤ h⁻¹ * R := by
        have hnorm : ‖z‖ = h * ‖z'‖ := by
          rw [hz_eq]; change ‖h • z'‖ = h * ‖z'‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
        rw [hnorm] at hzR
        have := mul_le_mul_of_nonneg_left hzR (inv_nonneg.mpr hh_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hh_pos.ne', one_mul] at this
      obtain ⟨A, hAcard, hAout⟩ := hres.2 hxnotD' hz'R
      refine ⟨A, hAcard, fun i hi hcl => ?_⟩
      rw [← sc_back.image_closure] at hcl
      exact hAout i hi ((hmem_iff (closure (V' i))).mp hcl)

end Assembly


end OMA.P_mo_115427_R2_H2

theorem OMA.solution : OMA.R_mo_115427_R2.H2 :=
  OMA.P_mo_115427_R2_H2.h2_main
