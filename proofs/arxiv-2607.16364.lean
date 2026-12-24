import OMAStatements.S_arxiv_2607_16364
import Mathlib

open OMA.S_arxiv_2607_16364
namespace OMA_Helpers

variable {P C A : Type} [AddCommGroup P] [AddCommGroup C] [AddCommGroup A]
variable {G : Type} [Group G] [DistribMulAction G P]

lemma shift (B : P →+ P →+ C) (sym : ∀ p r, B p r = B r p) (r : P)
    (hr : B r r = 0) (n : ℕ) (p : Fin n → P) :
    correction B n (fun i ↦ p i + r) =
      correction B n p + (n+1) • B r (∑ i, p i) := by
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    rw [correction, correction, ih (fun i ↦ p i.succ), Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_add,
      AddMonoidHom.add_apply, map_nsmul, hr, add_zero, sym (p 0) r]
    rw [Fin.sum_univ_succ, map_add (B r), smul_add,
      succ_nsmul (B r (p 0)) (n+1), succ_nsmul (B r (∑ i : Fin n, p i.succ)) (n+1)]
    abel

def FR {I X : Type} (u : I → X) := (Set.range u).Finite

variable {I X Y Z : Type} {u : I → X} {v : I → Y}

lemma FR.map (hu : FR u) (f : X → Y) : FR (fun i ↦ f (u i)) := by
  unfold FR at *
  rw [← Function.comp_def, Set.range_comp]
  exact hu.image f

lemma FR.combine (hu : FR u) (hv : FR v) (f : X → Y → Z) :
    FR (fun i ↦ f (u i) (v i)) := by
  unfold FR at *
  apply (hu.image2 f hv).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨_, ⟨i, rfl⟩, _, ⟨i, rfl⟩, rfl⟩

lemma fr_lift (f : X → Y) (hf : ∀ y, {x | f x = y}.Finite)
    (hu : FR (fun i ↦ f (u i))) : FR u := by
  unfold FR at *
  apply (hu.biUnion (t := fun y ↦ {x | f x = y}) fun y _ ↦ hf y).subset
  rintro _ ⟨i, rfl⟩
  exact Set.mem_biUnion ⟨i, rfl⟩ rfl

lemma act_mul (g : G) (a : ℕ) (p : P) : g • (a • p) = a • (g • p) :=
  map_nsmul (DistribSMul.toAddMonoidHom P g) a p

lemma build (B : P →+ P →+ C) (sym : ∀ p r, B p r = B r p)
    (tors : ∀ d : ℕ, 0 < d → ∀ p : P, {b : P | d • b = p}.Finite)
    {n : ℕ} (q : Fin n → P) (ind : IndependentPoints q)
    (sq : ∀ (g : G) i, B (g • q i) (g • q i) = 0) :
    ∃ p : Fin n → P, Function.Injective p ∧
      (∀ i, p i ∈ AddSubgroup.closure (Set.range q)) ∧
      (∀ g : G, correction B n (fun i ↦ g • p i) = 0) ∧
      ∀ {I : Type} (f : I → G), (∀ i, FR (fun s ↦ f s • p i)) →
        ∀ i, FR (fun s ↦ f s • q i) := by
  induction n with
  | zero =>
    exact ⟨q, Function.injective_of_subsingleton _, fun i ↦ Fin.elim0 i,
      fun _ ↦ rfl, fun _ _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let r := fun i : Fin n ↦ q i.succ
    have hr : IndependentPoints r := by
      intro i a ha hi
      apply ind i.succ a ha
      refine AddSubgroup.closure_mono ?_ hi
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, rfl⟩
    obtain ⟨p, inj, mem, corr, recov⟩ := ih r hr (fun g i ↦ sq g i.succ)
    have sep (i : Fin n) : -((n+1) • q 0) ≠ p i + q 0 := by
      intro he
      apply ind 0 (n+1+1) (by omega)
      have eq : (n+1+1) • q 0 = -p i := by
        rw [succ_nsmul, ← neg_neg ((n+1) • q 0), he]
        abel
      rw [eq]
      apply AddSubgroup.neg_mem
      refine AddSubgroup.closure_mono ?_ (mem i)
      rintro _ ⟨j, rfl⟩
      exact ⟨j.succ, Fin.succ_pos _, rfl⟩
    let b : Fin (n+1) → P := Fin.cons (-((n+1) • q 0)) (fun i ↦ p i + q 0)
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · apply Fin.cons_injective_of_injective
      · rintro ⟨i, e⟩
        exact sep i e.symm
      · exact fun _ _ e ↦ inj (add_right_cancel e)
    · have h0 : q 0 ∈ AddSubgroup.closure (Set.range q) :=
        AddSubgroup.subset_closure (Set.mem_range_self _)
      intro i
      cases i using Fin.cases with
      | zero => exact AddSubgroup.neg_mem _ (AddSubgroup.nsmul_mem _ h0 _)
      | succ i =>
        refine AddSubgroup.add_mem _ (AddSubgroup.closure_mono ?_ (mem i)) h0
        rintro _ ⟨j, rfl⟩
        exact ⟨j.succ, rfl⟩
    · intro g
      rw [correction, Fin.sum_univ_succ]
      simp only [b, Fin.cons_zero, Fin.cons_succ, smul_neg, act_mul, smul_add]
      rw [shift B sym (g • q 0) (sq g 0) n (fun i ↦ g • p i), corr,
        Finset.sum_add_distrib]
      simp [map_add, map_nsmul, sq, Finset.smul_sum]
    · intro I f hf
      have h0 : FR (fun s ↦ f s • q 0) := by
        apply fr_lift (fun x : P ↦ (n+1) • x) (tors _ (by omega))
        simpa [b, act_mul] using (hf 0).map Neg.neg
      intro i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i =>
        apply recov f _ i
        intro j
        simpa [b, smul_add] using (hf j.succ).combine h0 (· - ·)

lemma FR.cover {J : Type} [Finite J] (hv : FR v) (w : I → J → X)
    (hw : ∀ s t, v s = v t → ∃ j, u s = w t j) : FR u := by
  unfold FR at *
  let T (y : Y) := {x | ∃ s, v s = y ∧ u s = x}
  have ht : ∀ y ∈ Set.range v, (T y).Finite := by
    rintro _ ⟨t, rfl⟩
    apply (Set.finite_range (w t)).subset
    rintro _ ⟨s, eq, rfl⟩
    obtain ⟨j, hj⟩ := hw s t eq
    exact ⟨j, hj.symm⟩
  apply (hv.biUnion ht).subset
  rintro _ ⟨s, rfl⟩
  exact Set.mem_biUnion (Set.mem_range_self s) ⟨s, rfl, rfl⟩

lemma finiteH (B : P →+ P →+ C) (H : P →+ C) (alb : C →+ A)
    (φ : A →+ P) (τ : A → C) (d : ℕ) (hd : 0 < d) (sur : Function.Surjective φ)
    (ht : ∀ a, τ a = 2 • H (φ a) + B (φ a) (φ a))
    (ha : ∀ a, alb (τ a) = -(d • a))
    (tors : ∀ b : ℕ, 0 < b → ∀ a : A, {r : A | b • r = a}.Finite)
    (y : C) : {p | H p = y}.Finite := by
  apply ((tors (d+d) (by omega) (-alb (2 • y + 2 • y))).image φ).subset
  intro p hp
  obtain ⟨a, rfl⟩ := sur p
  refine ⟨a, ?_, rfl⟩
  change H (φ a) = y at hp
  have he : τ a - τ (-a) = 2 • y + 2 • y := by
    simp [ht, hp, two_smul]
    abel
  change (d+d) • a = _
  rw [← he, map_sub, ha, ha, add_smul, smul_neg]
  abel

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_16364.main := by
  intro A P C K Ω L G _ _ _ _ _ _ _ _ _ _ _ pt ι B H alb φ τ d n h k c z q t a col E
    sym anti hd sur ht ha torsA torsP scalar hz hk lifts equiv ind alg ev
  have sq (g : G) (i : Fin n) : B (g • q i) (g • q i) = 0 := by
    obtain ⟨u, eq, hu⟩ := lifts g i
    have hu' : B (φ u) (φ u) + B (φ u) (φ u) = 0 := by
      simp [ht, two_smul] at hu
      convert hu using 1
      abel
    rw [eq, two_smul, map_add B, AddMonoidHom.add_apply, map_add, hu', add_zero]
  obtain ⟨p, inj, mem, corr, recov⟩ := build B sym torsP q ind sq
  obtain ⟨x, π, cycle, ker, lift⟩ := ev p inj mem
  have hc : ConstantClass G pt ι z x := by
    intro g
    rw [Finset.sum_add_distrib, ← map_sum, cycle, corr, add_zero, map_sub, anti]
    abel
  have hm : Moves K Ω G x (n * (h + 1)) := by
    let S := {g : G // ∀ j, g • x j = x j}
    let f : S → G := Subtype.val
    let total (s : S) := ∑ i, f s • p i
    have hsum : FR total := by
      apply fr_lift H (finiteH B H alb φ τ d hd sur ht ha torsA)
      apply (Set.finite_singleton (z - ∑ j, pt (x j))).subset
      rintro _ ⟨s, rfl⟩
      have he := cycle (f s)
      rw [corr, add_zero] at he
      simp only [f, s.property] at he
      change H (∑ i, (s : G) • p i) = _
      rw [he]
      abel
    let w (s : S) (i : Fin n) := (f s • p i, fun j ↦ f s • a i j)
    have hw (i : Fin n) : FR (fun s ↦ w s i) := by
      apply hsum.cover w
      intro s r he
      obtain ⟨e, heE, heq⟩ := lift (f r) (f s)
        (fun j ↦ (r.property j).trans (s.property j).symm) he.symm
      have zero := (ker (f s) (f s • p i) (fun j ↦ f s • a i j)).mpr ⟨i, rfl, rfl⟩
      obtain ⟨b, hb⟩ := scalar e heE
      have zero' : π (f r) (col (f s • p i) (fun j ↦ f s • a i j)) = 0 := by
        rw [heq, LinearMap.comp_apply, hb, map_smul, zero, smul_zero]
      obtain ⟨j, hp, hu⟩ := (ker _ _ _).mp zero'
      exact ⟨j, Prod.ext hp hu⟩
    have hq := recov f (fun i ↦ (hw i).map Prod.fst)
    have hcoords (ij : Fin n × Fin (h+1)) :
        FR (fun s ↦ f s • coords t q a ij) := by
      obtain ⟨i, j⟩ := ij
      cases j using Fin.cases with
      | zero =>
        simpa only [coords, Fin.cons_zero, equiv] using (hq i).map t
      | succ j =>
        simpa only [coords, Fin.cons_succ] using (hw i).map (fun v ↦ v.2 j)
    let e : Fin (n * (h+1)) ≃ Fin n × Fin (h+1) := finProdFinEquiv.symm
    refine ⟨_, alg.comp e e.injective, ?_⟩
    apply (Set.Finite.pi' (fun i ↦ hcoords (e i))).subset
    rintro _ ⟨g, hg, rfl⟩ i
    exact ⟨⟨g, hg⟩, rfl⟩
  refine ⟨⟨x, hc, hm⟩, ?_⟩
  intro crit
  obtain ⟨y, b, hy⟩ := crit k _ x z hk hc hm
  obtain ⟨r, hr⟩ := hz
  refine ⟨y, b - r, ?_⟩
  rw [hr] at hy
  rw [sub_smul, ← add_sub_assoc, ← hy, add_sub_cancel_right]
