import OMAReductions.R_arxiv_2502_04540_R1
import Mathlib

-- Step arxiv-2502.04540.R1.H1: weak cop-number dichotomy for finitely presented groups
-- Credit: @longvvy

/-!
# Weak cop-number dichotomy for finitely presented groups (`arxiv-2502.04540.R1.H1`)

We prove that for every finitely presented group `G` and every finite generating set `S` of `G`,
the Cayley graph `Γ = cayleyGraph S` satisfies either `WeakWin Γ 1` or `¬ ∃ k, WeakWin Γ k`.
-/

namespace OMA.WeakCopDichotomy

open OMA.S_arxiv_2502_04540 OMA.R_arxiv_2502_04540_R1

/-! ### Section 1: Cayley graph metric, balls, and vertex-transitivity -/

section CayleyBasics

variable {G : Type} [Group G] (S : Finset G)

def leftMulIso (g : G) : cayleyGraph S ≃g cayleyGraph S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by
    intro x y
    simp [cayleyGraph, mul_assoc]

lemma dist_left_mul (g x y : G) :
    (cayleyGraph S).dist (g * x) (g * y) = (cayleyGraph S).dist x y :=
  dist_iso (leftMulIso S g) x y

lemma cayley_reachable_one (hS : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    (cayleyGraph S).Reachable 1 x := by
  have hx : x ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    by_cases h1 : s = 1
    · subst h1; exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm h1, Or.inl (by simpa using hs)⟩
  | one => exact SimpleGraph.Reachable.refl 1
  | mul a b _ _ ha hb =>
    have h1 : (cayleyGraph S).Reachable (a * 1) (a * b) := hb.map (leftMulIso S a).toHom
    rw [mul_one] at h1
    exact ha.trans h1
  | inv a _ ha =>
    have h1 : (cayleyGraph S).Reachable (a⁻¹ * 1) (a⁻¹ * a) := ha.map (leftMulIso S a⁻¹).toHom
    rw [mul_one, inv_mul_cancel] at h1
    exact h1.symm

lemma cayley_connected (hS : Subgroup.closure (S : Set G) = ⊤) :
    (cayleyGraph S).Connected := by
  refine ⟨fun x y => (cayley_reachable_one S hS x).symm.trans (cayley_reachable_one S hS y)⟩

lemma dist_eq_zero_iff_eq (hS : Subgroup.closure (S : Set G) = ⊤) {x y : G} :
    (cayleyGraph S).dist x y = 0 ↔ x = y := by
  have hc := cayley_connected S hS
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  exact ⟨fun h => h.resolve_right (fun hn => hn (hc x y)), Or.inl⟩

lemma dist_triangle (hS : Subgroup.closure (S : Set G) = ⊤) (x y z : G) :
    (cayleyGraph S).dist x z ≤ (cayleyGraph S).dist x y + (cayleyGraph S).dist y z := by
  have hc := cayley_connected S hS
  obtain ⟨p, hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hc y z).exists_walk_length_eq_dist
  calc (cayleyGraph S).dist x z ≤ (p.append q).length := SimpleGraph.dist_le _
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = (cayleyGraph S).dist x y + (cayleyGraph S).dist y z := by rw [hp, hq]

lemma dist_adj_le (x y : G) (h : (cayleyGraph S).Adj x y) :
    (cayleyGraph S).dist x y ≤ 1 := by
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa using this

lemma dist_le_of_mem_support {x y z : G} (w : (cayleyGraph S).Walk x y)
    (hz : z ∈ w.support) : (cayleyGraph S).dist x z ≤ w.length := by
  classical
  have h1 := SimpleGraph.dist_le (w.takeUntil z hz)
  have h2 := SimpleGraph.Walk.length_takeUntil_le_length w hz
  exact h1.trans h2

noncomputable def neighborsFinset (y : G) : Finset G := by
  classical
  exact (S.image (fun s => y * s) ∪ S.image (fun s => y * s⁻¹)).erase y

lemma mem_neighborsFinset (y z : G) :
    z ∈ neighborsFinset S y ↔ (cayleyGraph S).Adj y z := by
  classical
  simp only [neighborsFinset, Finset.mem_erase, Finset.mem_union, Finset.mem_image, cayleyGraph]
  constructor
  · rintro ⟨hne, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩⟩
    · refine ⟨hne.symm, Or.inl ?_⟩
      simpa using hs
    · refine ⟨hne.symm, Or.inr ?_⟩
      simpa using hs
  · rintro ⟨hne, h1 | h2⟩
    · refine ⟨hne.symm, Or.inl ⟨y⁻¹ * z, h1, by group⟩⟩
    · refine ⟨hne.symm, Or.inr ⟨z⁻¹ * y, h2, by group⟩⟩

noncomputable def ball (x : G) : ℕ → Finset G
  | 0 => {x}
  | r + 1 => by
    classical
    exact ball x r ∪ (ball x r).biUnion (neighborsFinset S)

lemma mem_ball_iff (hS : Subgroup.closure (S : Set G) = ⊤) (x y : G) (r : ℕ) :
    y ∈ ball S x r ↔ (cayleyGraph S).dist x y ≤ r := by
  classical
  induction r generalizing y with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero, dist_eq_zero_iff_eq S hS, eq_comm]
  | succ r ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, ih, mem_neighborsFinset]
    constructor
    · rintro (hle | ⟨z, hz, hadj⟩)
      · exact Nat.le_succ_of_le hle
      · exact (dist_triangle S hS x z y).trans (Nat.add_le_add hz (dist_adj_le S z y hadj))
    · intro hle
      by_cases hr : (cayleyGraph S).dist x y ≤ r
      · exact Or.inl hr
      · right
        have hlen : (cayleyGraph S).dist x y = r + 1 := by omega
        obtain ⟨p, hp⟩ := (cayley_connected S hS x y).exists_walk_length_eq_dist
        rw [hlen] at hp
        have hp' : p.reverse.length = r + 1 := by rw [SimpleGraph.Walk.length_reverse, hp]
        cases hrev : p.reverse with
        | nil => simp [hrev] at hp'
        | @cons _ z _ hadj rest =>
          have hrest : rest.length = r := by
            rw [hrev, SimpleGraph.Walk.length_cons] at hp'
            omega
          refine ⟨z, ?_, hadj.symm⟩
          have hd := SimpleGraph.dist_le rest.reverse
          rw [SimpleGraph.Walk.length_reverse, hrest] at hd
          exact hd

noncomputable def ballCard (r : ℕ) : ℕ := (ball S 1 r).card

lemma card_ball (hS : Subgroup.closure (S : Set G) = ⊤) (x : G) (r : ℕ) :
    (ball S x r).card = ballCard S r := by
  unfold ballCard
  refine Finset.card_bij (fun y _ => x⁻¹ * y) ?_ ?_ ?_
  · intro y hy
    rw [mem_ball_iff S hS] at hy ⊢
    have h := dist_left_mul S x⁻¹ x y
    rw [inv_mul_cancel] at h
    rw [h]
    exact hy
  · intro y₁ _ y₂ _ h
    exact mul_left_cancel h
  · intro y hy
    refine ⟨x * y, ?_, by group⟩
    rw [mem_ball_iff S hS] at hy ⊢
    have h := dist_left_mul S x 1 y
    rw [mul_one] at h
    rw [h]
    exact hy

lemma ballCard_pos (hS : Subgroup.closure (S : Set G) = ⊤) (r : ℕ) :
    0 < ballCard S r := by
  unfold ballCard
  refine Finset.card_pos.mpr ⟨1, ?_⟩
  rw [mem_ball_iff S hS]
  simp

lemma ball_mono (hS : Subgroup.closure (S : Set G) = ⊤) {x : G} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ball S x r₁ ⊆ ball S x r₂ := by
  intro y hy
  rw [mem_ball_iff S hS] at hy ⊢
  exact hy.trans h

noncomputable def sphere (x : G) (r : ℕ) : Finset G := by
  classical
  exact (ball S x r).filter (fun y => (cayleyGraph S).dist x y = r)

lemma mem_sphere_iff (hS : Subgroup.closure (S : Set G) = ⊤) (x y : G) (r : ℕ) :
    y ∈ sphere S x r ↔ (cayleyGraph S).dist x y = r := by
  classical
  simp only [sphere, Finset.mem_filter, mem_ball_iff S hS]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

end CayleyBasics

/-! ### Section 2: Finite presentation, relator length bound, and coarse connectedness of cuts -/

section CoarseCuts

variable {G : Type} [Group G] (S : Finset G)

def evalFree : FreeGroup S →* G := FreeGroup.lift Subtype.val

lemma evalFree_surjective (hS : Subgroup.closure (S : Set G) = ⊤) :
    Function.Surjective (evalFree S) := by
  intro g
  have hg : g ∈ (evalFree S).range := by
    have hle : Subgroup.closure (S : Set G) ≤ (evalFree S).range := by
      rw [Subgroup.closure_le]
      intro s hs
      exact ⟨FreeGroup.of ⟨s, hs⟩, by simp [evalFree]⟩
    rw [hS] at hle
    exact hle trivial
  exact hg

lemma exists_finite_relators [Group.IsFinitelyPresented G]
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ R : Finset (FreeGroup S),
      (∀ r ∈ R, evalFree S r = 1) ∧
      (evalFree S).ker ≤ Subgroup.normalClosure (R : Set (FreeGroup S)) := by
  classical
  obtain ⟨n, rels, hrels_fin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have hsurj := evalFree_surjective S hS
  choose sec hsec using hsurj
  let ψ : FreeGroup (Fin n) →* FreeGroup S :=
    FreeGroup.lift (fun i => sec (e.symm (PresentedGroup.of i)))
  have hφψ : ∀ w : FreeGroup (Fin n), evalFree S (ψ w) = e.symm (PresentedGroup.mk rels w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp [ψ]
    | of i =>
      simp [ψ, hsec]
      rfl
    | inv_of i ih =>
      simp only [map_inv, ih]
    | mul x y ihx ihy =>
      simp only [map_mul, ihx, ihy]
  have hmk_surj : Function.Surjective (PresentedGroup.mk rels) := QuotientGroup.mk'_surjective _
  choose liftP hliftP using hmk_surj
  let τ : FreeGroup S →* FreeGroup (Fin n) :=
    FreeGroup.lift (fun a => liftP (e a.val))
  have hmkτ : ∀ w : FreeGroup S, PresentedGroup.mk rels (τ w) = e (evalFree S w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp [τ]
    | of a =>
      simp [τ, evalFree, hliftP]
    | inv_of a ih =>
      simp only [map_inv, ih]
    | mul x y ihx ihy =>
      simp only [map_mul, ihx, ihy]
  let R : Finset (FreeGroup S) :=
    hrels_fin.toFinset.image ψ ∪
      Finset.univ.image (fun a : S => FreeGroup.of a * (ψ (τ (FreeGroup.of a)))⁻¹)
  refine ⟨R, ?_, ?_⟩
  · intro r hr
    simp only [R, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, Finset.mem_univ,
      true_and] at hr
    rcases hr with ⟨w, hw, rfl⟩ | ⟨a, rfl⟩
    · rw [hφψ w]
      have h1 : PresentedGroup.mk rels w = 1 :=
        (QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_normalClosure hw)
      rw [h1, map_one]
    · simp only [map_mul, map_inv, hφψ, hmkτ, MulEquiv.symm_apply_apply, mul_inv_cancel]
  · intro w hw
    let N := Subgroup.normalClosure (R : Set (FreeGroup S))
    have hdiff : ∀ u : FreeGroup S, u * (ψ (τ u))⁻¹ ∈ N := by
      intro u
      induction u using FreeGroup.induction_on with
      | C1 => simp [N]
      | of a =>
        apply Subgroup.subset_normalClosure
        simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨a, rfl⟩
      | inv_of a ih =>
        have h1 : (FreeGroup.of a * (ψ (τ (FreeGroup.of a)))⁻¹)⁻¹ ∈ N := N.inv_mem ih
        have h2 : (FreeGroup.of a)⁻¹ * (FreeGroup.of a * (ψ (τ (FreeGroup.of a)))⁻¹)⁻¹ *
            ((FreeGroup.of a)⁻¹)⁻¹ ∈ N := Subgroup.Normal.conj_mem' inferInstance _ h1 _
        simpa [mul_assoc] using h2
      | mul x y ihx ihy =>
        have hconj : ψ (τ x) * (y * (ψ (τ y))⁻¹) * (ψ (τ x))⁻¹ ∈ N :=
          Subgroup.Normal.conj_mem inferInstance _ ihy _
        have hprod := N.mul_mem ihx hconj
        have heq : (x * (ψ (τ x))⁻¹) * (ψ (τ x) * (y * (ψ (τ y))⁻¹) * (ψ (τ x))⁻¹) =
            (x * y) * (ψ (τ (x * y)))⁻¹ := by
          simp only [map_mul, mul_inv_rev, mul_assoc]
          group
        rwa [heq] at hprod
    have hτ_mem : τ w ∈ Subgroup.normalClosure rels := by
      have h1 : PresentedGroup.mk rels (τ w) = 1 := by
        rw [hmkτ w, hw, map_one]
      exact (QuotientGroup.eq_one_iff (τ w)).mp h1
    have hψτ_mem : ψ (τ w) ∈ N := by
      have hle : Subgroup.normalClosure rels ≤ N.comap ψ :=
        Subgroup.normalClosure_le_normal fun r hr => by
          show ψ r ∈ N
          apply Subgroup.subset_normalClosure
          simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
            Set.Finite.mem_toFinset]
          exact Or.inl ⟨r, hr, rfl⟩
      exact hle hτ_mem
    have hprod := N.mul_mem (hdiff w) hψτ_mem
    simpa [mul_assoc] using hprod

/-! #### `ZMod 2` edge-crossing cocycle on `FreeGroup S` -/

noncomputable def crossInd (A F₁ : Set G) (u v : G) : ZMod 2 := by
  classical
  exact if (u ∈ A ∧ v ∈ F₁) ∨ (u ∈ F₁ ∧ v ∈ A) then 1 else 0

omit [Group G] in
lemma crossInd_symm (A F₁ : Set G) (u v : G) :
    crossInd A F₁ u v = crossInd A F₁ v u := by
  classical
  simp only [crossInd, or_comm, and_comm]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

def wordEval (l : List (S × Bool)) : G :=
  evalFree S (FreeGroup.mk l)

lemma wordEval_nil : wordEval S [] = 1 :=
  map_one (evalFree S)

lemma wordEval_cons (a : S) (b : Bool) (l : List (S × Bool)) :
    wordEval S ((a, b) :: l) = (if b then a.val else a.val⁻¹) * wordEval S l := by
  have h : FreeGroup.mk ((a, b) :: l) =
      (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk l := by
    cases b <;> rfl
  simp only [wordEval, h, map_mul]
  cases b <;> simp [evalFree]

noncomputable def wordCocycle (A F₁ : Set G) : G → List (S × Bool) → ZMod 2
  | _, [] => 0
  | p, (a, b) :: l =>
      let p' := p * (if b then a.val else a.val⁻¹)
      crossInd A F₁ p p' + wordCocycle A F₁ p' l

lemma wordCocycle_append (A F₁ : Set G) (p : G) (l₁ l₂ : List (S × Bool)) :
    wordCocycle S A F₁ p (l₁ ++ l₂) =
      wordCocycle S A F₁ p l₁ + wordCocycle S A F₁ (p * wordEval S l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => simp [wordCocycle, wordEval_nil]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, wordCocycle, wordEval_cons, ih, add_assoc, mul_assoc]

lemma wordCocycle_red_step (A F₁ : Set G) (p : G) {l₁ l₂ : List (S × Bool)}
    (h : FreeGroup.Red.Step l₁ l₂) :
    wordCocycle S A F₁ p l₁ = wordCocycle S A F₁ p l₂ := by
  cases h with
  | @not L₁ L₂ x b =>
    rw [wordCocycle_append, wordCocycle_append]
    congr 1
    simp only [wordCocycle]
    have hmul : p * wordEval S L₁ * (if b then x.val else x.val⁻¹) *
        (if (!b) then x.val else x.val⁻¹) = p * wordEval S L₁ := by
      cases b <;> simp [mul_assoc]
    rw [hmul, crossInd_symm A F₁ (p * wordEval S L₁ * (if b then x.val else x.val⁻¹)) (p * wordEval S L₁)]
    rw [← add_assoc, zmod2_add_self, zero_add]

noncomputable def freeCocycle (A F₁ : Set G) (p : G) (w : FreeGroup S) : ZMod 2 :=
  Quot.liftOn w (wordCocycle S A F₁ p) (fun _ _ h => wordCocycle_red_step S A F₁ p h)

lemma freeCocycle_mk (A F₁ : Set G) (p : G) (l : List (S × Bool)) :
    freeCocycle S A F₁ p (FreeGroup.mk l) = wordCocycle S A F₁ p l := rfl

lemma freeCocycle_one (A F₁ : Set G) (p : G) : freeCocycle S A F₁ p 1 = 0 := rfl

lemma freeCocycle_mul (A F₁ : Set G) (p : G) (w₁ w₂ : FreeGroup S) :
    freeCocycle S A F₁ p (w₁ * w₂) =
      freeCocycle S A F₁ p w₁ + freeCocycle S A F₁ (p * evalFree S w₁) w₂ := by
  induction w₁ using Quot.inductionOn with
  | _ l₁ =>
    induction w₂ using Quot.inductionOn with
    | _ l₂ =>
      exact wordCocycle_append S A F₁ p l₁ l₂

lemma freeCocycle_inv (A F₁ : Set G) (p : G) (w : FreeGroup S) :
    freeCocycle S A F₁ p w⁻¹ = freeCocycle S A F₁ (p * evalFree S w⁻¹) w := by
  have h := freeCocycle_mul S A F₁ p w⁻¹ w
  rw [inv_mul_cancel, freeCocycle_one] at h
  have h2 := congrArg (· + freeCocycle S A F₁ (p * evalFree S w⁻¹) w) h
  simp only [zero_add, add_assoc, zmod2_add_self, add_zero] at h2
  exact h2.symm

lemma freeCocycle_conj (A F₁ : Set G) (p : G) (u r : FreeGroup S) (hr : evalFree S r = 1) :
    freeCocycle S A F₁ p (u * r * u⁻¹) = freeCocycle S A F₁ (p * evalFree S u) r := by
  rw [freeCocycle_mul, freeCocycle_mul, map_mul, hr, mul_one, freeCocycle_inv, map_inv]
  have h1 : p * evalFree S u * (evalFree S u)⁻¹ = p := by group
  rw [h1]
  have h2 : freeCocycle S A F₁ p u + freeCocycle S A F₁ (p * evalFree S u) r +
      freeCocycle S A F₁ p u =
      (freeCocycle S A F₁ p u + freeCocycle S A F₁ p u) +
        freeCocycle S A F₁ (p * evalFree S u) r := by ring
  rw [h2, zmod2_add_self, zero_add]

lemma dist_mul_gen_le (p : G) (a : S) (b : Bool) :
    (cayleyGraph S).dist p (p * (if b then a.val else a.val⁻¹)) ≤ 1 := by
  by_cases h1 : a.val = 1
  · cases b <;> simp [h1]
  · apply dist_adj_le
    cases b
    · refine ⟨?_, Or.inr (by simp [a.property])⟩
      intro heq
      apply h1
      have h' : p * 1 = p * a.val⁻¹ := (mul_one p).trans heq
      exact inv_eq_one.mp (mul_left_cancel h').symm
    · refine ⟨?_, Or.inl (by simp [a.property])⟩
      intro heq
      apply h1
      have h' : p * 1 = p * a.val := (mul_one p).trans heq
      exact (mul_left_cancel h').symm

def wordTrace (p : G) : List (S × Bool) → List G
  | [] => [p]
  | (a, b) :: l => p :: wordTrace (p * (if b then a.val else a.val⁻¹)) l

lemma mem_wordTrace_self (p : G) (l : List (S × Bool)) : p ∈ wordTrace S p l := by
  cases l with
  | nil => simp [wordTrace]
  | cons hd tl => rcases hd with ⟨a, b⟩; simp [wordTrace]

lemma wordTrace_dist_le (hS : Subgroup.closure (S : Set G) = ⊤) (p : G)
    (l : List (S × Bool)) {x y : G}
    (hx : x ∈ wordTrace S p l) (hy : y ∈ wordTrace S p l) :
    (cayleyGraph S).dist x y ≤ l.length := by
  induction l generalizing p x y with
  | nil =>
    simp only [wordTrace, List.mem_singleton] at hx hy
    subst hx; subst hy; simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    set p' := p * (if b then a.val else a.val⁻¹)
    simp only [wordTrace, List.mem_cons] at hx hy
    have hstep : ∀ z ∈ wordTrace S p' tl, (cayleyGraph S).dist p z ≤ tl.length + 1 := by
      intro z hz
      have h1 : (cayleyGraph S).dist p p' ≤ 1 := dist_mul_gen_le S p a b
      have h2 : (cayleyGraph S).dist p' z ≤ tl.length := ih p' (mem_wordTrace_self S p' tl) hz
      exact (dist_triangle S hS p p' z).trans (by omega)
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · simp
    · exact hstep y hy'
    · rw [SimpleGraph.dist_comm]; exact hstep x hx'
    · exact (ih p' hx' hy').trans (Nat.le_succ _)

lemma wordCocycle_eq_zero_of_avoid_F1 (A F₁ : Set G) (p : G) (l : List (S × Bool))
    (h : ∀ v ∈ wordTrace S p l, v ∉ F₁) :
    wordCocycle S A F₁ p l = 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    set p' := p * (if b then a.val else a.val⁻¹)
    change crossInd A F₁ p p' + wordCocycle S A F₁ p' tl = 0
    have hp : p ∉ F₁ := h p (by simp [wordTrace])
    have hp' : p' ∉ F₁ := h p' (by simp only [wordTrace, List.mem_cons]; exact Or.inr (mem_wordTrace_self S p' tl))
    have hc : crossInd A F₁ p p' = 0 := by
      classical
      simp [crossInd, hp, hp']
    rw [hc, zero_add]
    exact ih p' (fun v hv => h v (by simp only [wordTrace, List.mem_cons]; exact Or.inr hv))

lemma wordCocycle_eq_diff_of_avoid_F2 (A F₁ F₂ : Set G)
    (hdisj : Disjoint A F₁)
    (hbdry : ∀ u ∈ A, ∀ v, (cayleyGraph S).Adj u v → v ∉ A → v ∈ F₁ ∨ v ∈ F₂)
    (p : G) (l : List (S × Bool))
    (h : ∀ v ∈ wordTrace S p l, v ∉ F₂) :
    wordCocycle S A F₁ p l =
      (by classical exact (if p ∈ A then (1 : ZMod 2) else 0) +
        (if p * wordEval S l ∈ A then (1 : ZMod 2) else 0)) := by
  classical
  induction l generalizing p with
  | nil =>
    simp only [wordCocycle, wordEval_nil, mul_one]
    exact (zmod2_add_self _).symm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    set p' := p * (if b then a.val else a.val⁻¹)
    have htl := ih p' (fun v hv => h v (by simp only [wordTrace, List.mem_cons]; exact Or.inr hv))
    change crossInd A F₁ p p' + wordCocycle S A F₁ p' tl = _
    rw [htl]
    have hstep_ind : crossInd A F₁ p p' =
        (if p ∈ A then (1 : ZMod 2) else 0) + (if p' ∈ A then (1 : ZMod 2) else 0) := by
      have hp2 : p ∉ F₂ := h p (by simp [wordTrace])
      have hp'2 : p' ∉ F₂ := h p' (by simp only [wordTrace, List.mem_cons]; exact Or.inr (mem_wordTrace_self S p' tl))
      have hadj_or_eq : p = p' ∨ (cayleyGraph S).Adj p p' := by
        by_cases heq : p = p'
        · exact Or.inl heq
        · right
          refine ⟨heq, ?_⟩
          cases b
          · right; simp only [p']; simp [a.property]
          · left; simp only [p']; simp [a.property]
      rcases hadj_or_eq with heq | hadj
      · rw [← heq]
        simp only [crossInd, zmod2_add_self]
        split_ifs with hcond
        · rcases hcond with ⟨ha, hf1⟩ | ⟨hf1, ha⟩
          · exact (Set.disjoint_left.mp hdisj ha hf1).elim
          · exact (Set.disjoint_left.mp hdisj ha hf1).elim
        · rfl
      · by_cases hpA : p ∈ A <;> by_cases hp'A : p' ∈ A
        · have hp1 : p ∉ F₁ := Set.disjoint_left.mp hdisj hpA
          have hp'1 : p' ∉ F₁ := Set.disjoint_left.mp hdisj hp'A
          simp [crossInd, hpA, hp'A, hp1, hp'1, zmod2_add_self]
        · have hf1 : p' ∈ F₁ := (hbdry p hpA p' hadj hp'A).resolve_right hp'2
          simp [crossInd, hpA, hp'A, hf1]
        · have hf1 : p ∈ F₁ := (hbdry p' hp'A p hadj.symm hpA).resolve_right hp2
          simp [crossInd, hpA, hp'A, hf1]
        · simp [crossInd, hpA, hp'A]
    rw [hstep_ind, wordEval_cons]
    have hmul : p * ((if b then a.val else a.val⁻¹) * wordEval S tl) = p' * wordEval S tl := by
      simp [p', mul_assoc]
    rw [hmul]
    calc (if p ∈ A then (1 : ZMod 2) else 0) + (if p' ∈ A then 1 else 0) +
          ((if p' ∈ A then 1 else 0) + (if p' * wordEval S tl ∈ A then 1 else 0))
        = (if p ∈ A then (1 : ZMod 2) else 0) +
          ((if p' ∈ A then 1 else 0) + (if p' ∈ A then 1 else 0)) +
          (if p' * wordEval S tl ∈ A then 1 else 0) := by ring
      _ = (if p ∈ A then (1 : ZMod 2) else 0) + (if p' * wordEval S tl ∈ A then 1 else 0) := by
          rw [zmod2_add_self, add_zero]

lemma freeCocycle_eq_zero_of_ker [DecidableEq G] (hS : Subgroup.closure (S : Set G) = ⊤)
    (R : Finset (FreeGroup S)) (hR_ker : ∀ r ∈ R, evalFree S r = 1)
    (hR_gen : (evalFree S).ker ≤ Subgroup.normalClosure (R : Set (FreeGroup S)))
    (L : ℕ) (hL : ∀ r ∈ R, r.toWord.length < L)
    (A F₁ F₂ : Set G) (hdisj : Disjoint A F₁)
    (hbdry : ∀ u ∈ A, ∀ v, (cayleyGraph S).Adj u v → v ∉ A → v ∈ F₁ ∨ v ∈ F₂)
    (hsep : ∀ u ∈ F₁, ∀ v ∈ F₂, L ≤ (cayleyGraph S).dist u v) :
    ∀ w ∈ (evalFree S).ker, ∀ p : G, freeCocycle S A F₁ p w = 0 := by
  let K : Subgroup (FreeGroup S) :=
    { carrier := {w | evalFree S w = 1 ∧ ∀ p : G, freeCocycle S A F₁ p w = 0}
      one_mem' := ⟨map_one _, fun _ => freeCocycle_one S A F₁ _⟩
      mul_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], fun p => by
        rw [freeCocycle_mul, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun {x} hx => ⟨by simp [hx.1], fun p => by
        rw [freeCocycle_inv, hx.2]⟩ }
  have : K.Normal := by
    constructor
    intro w hw g
    refine ⟨by simp [hw.1], fun p => ?_⟩
    rw [freeCocycle_conj S A F₁ p g w hw.1, hw.2]
  have hle : Subgroup.normalClosure (R : Set (FreeGroup S)) ≤ K := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    have hr1 : evalFree S r = 1 := hR_ker r hr
    refine ⟨hr1, fun p => ?_⟩
    have hmk : FreeGroup.mk r.toWord = r := FreeGroup.mk_toWord
    rw [← hmk, freeCocycle_mk]
    by_cases h1 : ∃ v ∈ wordTrace S p r.toWord, v ∈ F₁
    · obtain ⟨v₁, hv₁_mem, hv₁_F1⟩ := h1
      have h2 : ∀ v ∈ wordTrace S p r.toWord, v ∉ F₂ := by
        intro v₂ hv₂_mem hv₂_F2
        have hd := wordTrace_dist_le S hS p r.toWord hv₁_mem hv₂_mem
        have hs := hsep v₁ hv₁_F1 v₂ hv₂_F2
        have hl := hL r hr
        omega
      rw [wordCocycle_eq_diff_of_avoid_F2 S A F₁ F₂ hdisj hbdry p r.toWord h2]
      have hev : wordEval S r.toWord = 1 := by
        unfold wordEval; rw [hmk]; exact hr1
      rw [hev, mul_one, zmod2_add_self]
    · push Not at h1
      exact wordCocycle_eq_zero_of_avoid_F1 S A F₁ p r.toWord h1
  intro w hw
  exact (hle (hR_gen hw)).2

/-- Lift a walk in `cayleyGraph S` to a word in `FreeGroup S` evaluating to `x⁻¹ * y`,
tracking the `ZMod 2` crossing count along the walk. -/
lemma walk_to_word (A F₁ : Set G) :
    ∀ {x y : G} (w : (cayleyGraph S).Walk x y),
      ∃ l : List (S × Bool),
        x * wordEval S l = y ∧
        wordCocycle S A F₁ x l =
          (w.edges.map (fun e => Sym2.lift ⟨crossInd A F₁, crossInd_symm A F₁⟩ e)).sum := by
  intro x y w
  induction w with
  | nil =>
    exact ⟨[], by simp [wordEval_nil], rfl⟩
  | @cons u v z huv rest ih =>
    obtain ⟨l, hl_eval, hl_coc⟩ := ih
    rcases huv.2 with h1 | h2
    · refine ⟨(⟨u⁻¹ * v, h1⟩, true) :: l, ?_, ?_⟩
      · rw [wordEval_cons]
        have hstep : u * (u⁻¹ * v) = v := by group
        simp only [↓reduceIte, ← mul_assoc, hstep, hl_eval]
      · simp only [wordCocycle, ↓reduceIte, mul_inv_cancel_left, hl_coc,
          SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    · refine ⟨(⟨v⁻¹ * u, h2⟩, false) :: l, ?_, ?_⟩
      · rw [wordEval_cons]
        have hstep : u * (v⁻¹ * u)⁻¹ = v := by group
        simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc, hstep, hl_eval]
      · have hstep : u * (v⁻¹ * u)⁻¹ = v := by group
        simp only [wordCocycle, Bool.false_eq_true, ↓reduceIte, hstep, hl_coc,
          SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]

lemma edges_cross_sum_eq_zero_of_avoid (A F₁ : Set G) {x y : G} (w : (cayleyGraph S).Walk x y)
    (h : ∀ v ∈ w.support, v ∉ A) :
    (w.edges.map (fun e => Sym2.lift ⟨crossInd A F₁, crossInd_symm A F₁⟩ e)).sum = 0 := by
  induction w with
  | nil => simp
  | @cons u v z huv rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    have hu : u ∉ A := h u (by simp)
    have hv : v ∉ A := h v (by simp)
    have hc : crossInd A F₁ u v = 0 := by classical simp [crossInd, hu, hv]
    rw [hc, zero_add]
    exact ih (fun a ha => h a (by simp [ha]))

lemma edges_cross_sum_eq_zero_of_all_in (A F₁ : Set G) (hdisj : Disjoint A F₁)
    {x y : G} (w : (cayleyGraph S).Walk x y)
    (h : ∀ v ∈ w.support, v ∈ A) :
    (w.edges.map (fun e => Sym2.lift ⟨crossInd A F₁, crossInd_symm A F₁⟩ e)).sum = 0 := by
  induction w with
  | nil => simp
  | @cons u v z huv rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    have hu : u ∉ F₁ := Set.disjoint_left.mp hdisj (h u (by simp))
    have hv : v ∉ F₁ := Set.disjoint_left.mp hdisj (h v (by simp))
    have hc : crossInd A F₁ u v = 0 := by classical simp [crossInd, hu, hv]
    rw [hc, zero_add]
    exact ih (fun a ha => h a (by simp [ha]))

/-- **Coarse connectedness of cut boundaries**: in the Cayley graph of a finitely presented group
with relator length bound `L`, if `A` is a connected component of `Γ \ F` and `B'` is connected
and disjoint from `A`, then any two vertices of `F` adjacent to both `A` and `B'` have distance
at most `L * F.card`. -/
theorem coarse_cut_diameter [DecidableEq G] (hS : Subgroup.closure (S : Set G) = ⊤)
    (R : Finset (FreeGroup S)) (hR_ker : ∀ r ∈ R, evalFree S r = 1)
    (hR_gen : (evalFree S).ker ≤ Subgroup.normalClosure (R : Set (FreeGroup S)))
    (L : ℕ) (hL : ∀ r ∈ R, r.toWord.length < L)
    (F : Finset G) (A B' : Set G)
    (hA_disj : ∀ a ∈ A, a ∉ F)
    (hA_conn : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∃ w : (cayleyGraph S).Walk a₁ a₂, ∀ z ∈ w.support, z ∈ A)
    (hA_bdry : ∀ a ∈ A, ∀ v, (cayleyGraph S).Adj a v → v ∉ A → v ∈ F)
    (hB_disjA : Disjoint B' A)
    (hB_conn : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∃ w : (cayleyGraph S).Walk b₁ b₂, ∀ z ∈ w.support, z ∈ B')
    {x y : G} (hxF : x ∈ F) (hyF : y ∈ F)
    (hxA : ∃ a ∈ A, (cayleyGraph S).Adj x a) (hyA : ∃ a ∈ A, (cayleyGraph S).Adj y a)
    (hxB : ∃ b ∈ B', (cayleyGraph S).Adj x b) (hyB : ∃ b ∈ B', (cayleyGraph S).Adj y b) :
    (cayleyGraph S).dist x y ≤ L * F.card := by
  classical
  let FA : Finset G := F.filter (fun z => ∃ a ∈ A, (cayleyGraph S).Adj z a)
  have hxFA : x ∈ FA := Finset.mem_filter.mpr ⟨hxF, hxA⟩
  have hyFA : y ∈ FA := Finset.mem_filter.mpr ⟨hyF, hyA⟩
  let G_L : SimpleGraph FA :=
    { Adj := fun u v => u ≠ v ∧ (cayleyGraph S).dist u.val v.val < L
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  by_cases hreach : G_L.Reachable ⟨x, hxFA⟩ ⟨y, hyFA⟩
  · obtain ⟨p⟩ := hreach
    let q := p.bypass
    have hq_len : q.length ≤ F.card := by
      have h1 : q.support.length ≤ Fintype.card FA := p.bypass_isPath.support_nodup.length_le_card
      have h2 : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
      have h3 : Fintype.card FA = FA.card := Fintype.card_coe FA
      have h4 : FA.card ≤ F.card := Finset.card_filter_le _ _
      omega
    have hdist_le : ∀ {u v : FA} (w : G_L.Walk u v),
        (cayleyGraph S).dist u.val v.val ≤ L * w.length := by
      intro u v w
      induction w with
      | nil => simp
      | @cons a b c hab rest ih =>
        have h1 : (cayleyGraph S).dist a.val b.val ≤ L := le_of_lt hab.2
        calc (cayleyGraph S).dist a.val c.val
            ≤ (cayleyGraph S).dist a.val b.val + (cayleyGraph S).dist b.val c.val :=
              dist_triangle S hS _ _ _
          _ ≤ L + L * rest.length := Nat.add_le_add h1 ih
          _ = L * (rest.length + 1) := by ring
    exact (hdist_le q).trans (Nat.mul_le_mul_left L hq_len)
  · exfalso
    let F₁ : Set G := {z | ∃ hz : z ∈ FA, G_L.Reachable ⟨x, hxFA⟩ ⟨z, hz⟩}
    let F₂ : Set G := {z | ∃ hz : z ∈ FA, ¬ G_L.Reachable ⟨x, hxFA⟩ ⟨z, hz⟩}
    have hxF1 : x ∈ F₁ := ⟨hxFA, SimpleGraph.Reachable.refl _⟩
    have hy_not_F1 : y ∉ F₁ := fun ⟨_, hr⟩ => hreach hr
    have hdisj : Disjoint A F₁ := by
      rw [Set.disjoint_left]
      rintro a ha ⟨haFA, -⟩
      exact hA_disj a ha (Finset.mem_filter.mp haFA).1
    have hbdry : ∀ u ∈ A, ∀ v, (cayleyGraph S).Adj u v → v ∉ A → v ∈ F₁ ∨ v ∈ F₂ := by
      intro u hu v huv hvA
      have hvFA : v ∈ FA := Finset.mem_filter.mpr ⟨hA_bdry u hu v huv hvA, ⟨u, hu, huv.symm⟩⟩
      by_cases hr : G_L.Reachable ⟨x, hxFA⟩ ⟨v, hvFA⟩
      · exact Or.inl ⟨hvFA, hr⟩
      · exact Or.inr ⟨hvFA, hr⟩
    have hsep : ∀ u ∈ F₁, ∀ v ∈ F₂, L ≤ (cayleyGraph S).dist u v := by
      rintro u ⟨huFA, hur⟩ v ⟨hvFA, hvr⟩
      by_contra hlt
      push Not at hlt
      by_cases huv : u = v
      · subst huv; exact hvr hur
      · exact hvr (hur.trans (SimpleGraph.Adj.reachable ⟨fun heq => huv (congrArg Subtype.val heq), hlt⟩))
    obtain ⟨a₁, ha₁A, hxa₁⟩ := hxA
    obtain ⟨a₂, ha₂A, hya₂⟩ := hyA
    obtain ⟨b₁, hb₁B, hxb₁⟩ := hxB
    obtain ⟨b₂, hb₂B, hyb₂⟩ := hyB
    obtain ⟨wA, hwA⟩ := hA_conn a₁ ha₁A a₂ ha₂A
    obtain ⟨wB, hwB⟩ := hB_conn b₂ hb₂B b₁ hb₁B
    let γ : (cayleyGraph S).Walk x x :=
      SimpleGraph.Walk.cons hxa₁
        (wA.append (SimpleGraph.Walk.cons hya₂.symm
          (SimpleGraph.Walk.cons hyb₂
            (wB.append (SimpleGraph.Walk.cons hxb₁.symm SimpleGraph.Walk.nil)))))
    obtain ⟨l, hl_eval, hl_coc⟩ := walk_to_word S A F₁ γ
    have hker : FreeGroup.mk l ∈ (evalFree S).ker := by
      change evalFree S (FreeGroup.mk l) = 1
      have h1 : x * evalFree S (FreeGroup.mk l) = x * 1 := hl_eval.trans (mul_one x).symm
      exact mul_left_cancel h1
    have hzero : wordCocycle S A F₁ x l = 0 :=
      freeCocycle_eq_zero_of_ker S hS R hR_ker hR_gen L hL A F₁ F₂ hdisj hbdry hsep _ hker x
    rw [hl_coc] at hzero
    have hsumA : (wA.edges.map (fun e => Sym2.lift ⟨crossInd A F₁, crossInd_symm A F₁⟩ e)).sum = 0 :=
      edges_cross_sum_eq_zero_of_all_in S A F₁ hdisj wA hwA
    have hsumB : (wB.edges.map (fun e => Sym2.lift ⟨crossInd A F₁, crossInd_symm A F₁⟩ e)).sum = 0 :=
      edges_cross_sum_eq_zero_of_avoid S A F₁ wB (fun z hz => Set.disjoint_left.mp hB_disjA (hwB z hz))
    have hc1 : crossInd A F₁ x a₁ = 1 := by simp [crossInd, hxF1, ha₁A]
    have hc2 : crossInd A F₁ a₂ y = 0 := by
      have ha2_not : a₂ ∉ F₁ := Set.disjoint_left.mp hdisj ha₂A
      have hy_notA : y ∉ A := fun hyA' => hA_disj y hyA' hyF
      simp [crossInd, ha2_not, hy_not_F1, hy_notA]
    have hc3 : crossInd A F₁ y b₂ = 0 := by
      have hy_notA : y ∉ A := fun hyA' => hA_disj y hyA' hyF
      have hb2_notA : b₂ ∉ A := Set.disjoint_left.mp hB_disjA hb₂B
      simp [crossInd, hy_notA, hb2_notA]
    have hc4 : crossInd A F₁ b₁ x = 0 := by
      have hx_notA : x ∉ A := fun hxA' => hA_disj x hxA' hxF
      have hb1_notA : b₁ ∉ A := Set.disjoint_left.mp hB_disjA hb₁B
      simp [crossInd, hx_notA, hb1_notA]
    simp only [γ, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_nil, List.map_cons, List.map_append, List.map_nil,
      List.sum_cons, List.sum_append, List.sum_nil, Sym2.lift_mk,
      hsumA, hsumB, hc1, hc2, hc3, hc4, add_zero] at hzero
    exact (by decide : (1 : ZMod 2) ≠ 0) hzero

end CoarseCuts

/-! ### Section 3: Case 1 — Bottleneck property implies `WeakWin Γ 1` -/

section BottleneckWin

variable {G : Type} [Group G] (S : Finset G)

def Bottleneck (Δ : ℕ) : Prop :=
  ∀ (x y : G) (p : (cayleyGraph S).Walk x y),
    p.length = (cayleyGraph S).dist x y →
    ∀ m ∈ p.support, ∀ q : (cayleyGraph S).Walk x y,
      ∃ z ∈ q.support, (cayleyGraph S).dist z m ≤ Δ

lemma walk_getVert_dist_le (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∀ {x y : G} (p : (cayleyGraph S).Walk x y) (k : ℕ), k ≤ p.length →
      (cayleyGraph S).dist x (p.getVert k) ≤ k ∧
      (cayleyGraph S).dist (p.getVert k) y ≤ p.length - k := by
  intro x y p
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | @cons u v z huv rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.dist_self, le_refl, Nat.sub_zero, true_and]
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons huv rest)
    | succ k =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons,
        Nat.add_sub_add_right]
      have hk' : k ≤ rest.length := by simp at hk; omega
      obtain ⟨h1, h2⟩ := ih k hk'
      exact ⟨(dist_triangle S hS u v (rest.getVert k)).trans
        (Nat.add_le_add (dist_adj_le S u v huv) h1 |>.trans (by omega)), h2⟩

lemma geodesic_getVert_dist (hS : Subgroup.closure (S : Set G) = ⊤)
    {x y : G} (p : (cayleyGraph S).Walk x y) (hp : p.length = (cayleyGraph S).dist x y)
    (k : ℕ) (hk : k ≤ p.length) :
    (cayleyGraph S).dist x (p.getVert k) = k ∧
    (cayleyGraph S).dist (p.getVert k) y = p.length - k := by
  obtain ⟨h1, h2⟩ := walk_getVert_dist_le S hS p k hk
  have htri := dist_triangle S hS x (p.getVert k) y
  omega

lemma walk_getVert_pair_dist_le (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∀ {x y : G} (p : (cayleyGraph S).Walk x y) (i j : ℕ), i ≤ j → j ≤ p.length →
      (cayleyGraph S).dist (p.getVert i) (p.getVert j) ≤ j - i := by
  intro x y p
  induction p with
  | nil =>
    intro i j hij hj
    have hi0 : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; simp
  | @cons u v z huv rest ih =>
    intro i j hij hj
    cases i with
    | zero =>
      simpa using (walk_getVert_dist_le S hS (SimpleGraph.Walk.cons huv rest) j hj).1
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.add_sub_add_right]
        exact ih i j (by omega) (by simp at hj; omega)

lemma mem_support_iff_getVert {x y : G} (p : (cayleyGraph S).Walk x y) (u : G) :
    u ∈ p.support → ∃ k ≤ p.length, p.getVert k = u := by
  induction p with
  | nil =>
    intro hu
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    exact ⟨0, le_rfl, hu.symm⟩
  | @cons a b c hab rest ih =>
    intro hu
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, hget⟩ := ih hu'
      exact ⟨k + 1, by simp; omega, by simpa using hget⟩

/-- If every walk from `base` to `r` hits `B(c, Δ)` and a walk `w` from `r` to `r'` avoids
`B(c, Δ)`, then every walk from `base` to `r'` still hits `B(c, Δ)`. -/
lemma sep_preserved_by_walk {base c r r' : G} {Δ : ℕ}
    (hsep : ∀ q : (cayleyGraph S).Walk base r, ∃ z ∈ q.support, (cayleyGraph S).dist z c ≤ Δ)
    (w : (cayleyGraph S).Walk r r')
    (havoid : ∀ z ∈ w.support, Δ < (cayleyGraph S).dist c z) :
    ∀ q : (cayleyGraph S).Walk base r', ∃ z ∈ q.support, (cayleyGraph S).dist z c ≤ Δ := by
  intro q
  obtain ⟨z, hz, hdz⟩ := hsep (q.append w.reverse)
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hzq | hzw
  · exact ⟨z, hzq, hdz⟩
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzw
    have hlt := havoid z hzw
    rw [SimpleGraph.dist_comm] at hlt
    omega

/-- If every walk from `base` to `r` hits `B(c, Δ)` and `dist base c > R + Δ`, then any walk
starting at `r` that avoids `B(c, Δ)` stays strictly outside `B(base, R)`. -/
lemma sep_defends_ball (hS : Subgroup.closure (S : Set G) = ⊤)
    {base c r r' : G} {R Δ : ℕ}
    (hfar : R + Δ < (cayleyGraph S).dist base c)
    (hsep : ∀ q : (cayleyGraph S).Walk base r, ∃ z ∈ q.support, (cayleyGraph S).dist z c ≤ Δ)
    (w : (cayleyGraph S).Walk r r')
    (havoid : ∀ z ∈ w.support, Δ < (cayleyGraph S).dist c z) :
    ∀ x ∈ w.support, R < (cayleyGraph S).dist base x := by
  classical
  intro x hx
  by_contra hle
  push Not at hle
  obtain ⟨px, hpx⟩ := (cayley_connected S hS base x).exists_walk_length_eq_dist
  let q : (cayleyGraph S).Walk base r := px.append (w.takeUntil x hx).reverse
  obtain ⟨z, hz, hdz⟩ := hsep q
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hzp | hzw
  · have h1 := dist_le_of_mem_support S px hzp
    have htri := dist_triangle S hS base z c
    omega
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzw
    have hzw' := SimpleGraph.Walk.support_takeUntil_subset_support w hx hzw
    have hlt := havoid z hzw'
    rw [SimpleGraph.dist_comm] at hlt
    omega

/-- **Case 1**: If `cayleyGraph S` satisfies the bottleneck property with parameter `Δ`,
then one cop wins the weak game (`WeakWin (cayleyGraph S) 1`). -/
theorem bottleneck_implies_weakWin_one (hS : Subgroup.closure (S : Set G) = ⊤)
    {Δ : ℕ} (hB : Bottleneck S Δ) :
    WeakWin (cayleyGraph S) 1 := by
  classical
  let Γ := cayleyGraph S
  have hconn := cayley_connected S hS
  refine ⟨Nat.zero_lt_one, fun base => ?_⟩
  refine ⟨2 * Δ + 1, 2 * Δ + 1, by omega, by omega, fun rs R _ _ => ?_⟩
  -- Helper: given current cop position `c` and robber position `r`, choose the next cop move.
  let nextMove : G → G → ℕ → Move (cayleyGraph S) := fun c r t =>
    if _h1 : t < R + Δ + 1 then
      let p := Classical.choose (hconn base r).exists_walk_length_eq_dist
      if _h2 : t + 1 < p.length then
        let c' := p.getVert (t + 1)
        if _h3 : (cayleyGraph S).dist c c' ≤ 2 * Δ + 1 then
          ⟨c, c', Classical.choose (hconn c c').exists_walk_length_eq_dist⟩
        else
          ⟨c, c, SimpleGraph.Walk.nil⟩
      else
        ⟨c, c, SimpleGraph.Walk.nil⟩
    else
      ⟨c, c, SimpleGraph.Walk.nil⟩
  let copPosFold (start : G) (hist : List (Move (cayleyGraph S))) : G :=
    (hist.foldl (fun (acc : G × G × ℕ) (m : Move (cayleyGraph S)) =>
      let (c, r, t) := acc
      let c' := (nextMove c r t).arrival
      (c', m.arrival, t + 1)) (base, start, 0)).1
  let robberPosOf (start : G) (hist : List (Move (cayleyGraph S))) : G :=
    match hist.getLast? with
    | none => start
    | some m => m.arrival
  let strat : CopStrategy (cayleyGraph S) 1 :=
    { initial := fun _ => base
      move := fun start hist _ =>
        nextMove (copPosFold start hist) (robberPosOf start hist) hist.length }
  refine ⟨strat, fun start robber hleg => ?_⟩
  intro cops
  have hfold : ∀ t : ℕ,
      ((List.range t).map robber).foldl (fun (acc : G × G × ℕ) (m : Move (cayleyGraph S)) =>
        let (c, r, s) := acc
        ((nextMove c r s).arrival, m.arrival, s + 1)) (base, start, 0) =
      (position base (cops 0) t, position start robber t, t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hr : robberPosOf start ((List.range t).map robber) = position start robber t := by
        cases t with
        | zero => rfl
        | succ t' =>
          simp only [robberPosOf, List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            position]
      have hc : copPosFold start ((List.range t).map robber) = position base (cops 0) t := by
        simp only [copPosFold, ih]
      have hlen : ((List.range t).map robber).length = t := by simp
      have hmove : cops 0 t = nextMove (position base (cops 0) t) (position start robber t) t := by
        change strat.move start ((List.range t).map robber) 0 = _
        simp only [strat, hc, hr, hlen]
      simp only [position, hmove]
  have hcops_eq : ∀ t : ℕ,
      cops 0 t = nextMove (position base (cops 0) t) (position start robber t) t := by
    intro t
    have hr : robberPosOf start ((List.range t).map robber) = position start robber t := by
      cases t with
      | zero => rfl
      | succ t' =>
        simp only [robberPosOf, List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          position]
    have hc : copPosFold start ((List.range t).map robber) = position base (cops 0) t := by
      simp only [copPosFold, hfold t]
    have hlen : ((List.range t).map robber).length = t := by simp
    change strat.move start ((List.range t).map robber) 0 = _
    simp only [strat, hc, hr, hlen]
  have hnext_legal : ∀ c r t, (nextMove c r t).departure = c ∧ (nextMove c r t).walk.length ≤ 2 * Δ + 1 := by
    intro c r t
    dsimp only [nextMove]
    by_cases h1 : t < R + Δ + 1
    · rw [dif_pos h1]
      by_cases h2 : t + 1 < (Classical.choose (hconn base r).exists_walk_length_eq_dist).length
      · rw [dif_pos h2]
        by_cases h3 : (cayleyGraph S).dist c ((Classical.choose (hconn base r).exists_walk_length_eq_dist).getVert (t + 1)) ≤ 2 * Δ + 1
        · rw [dif_pos h3]
          refine ⟨rfl, ?_⟩
          have hw := Classical.choose_spec (hconn c ((Classical.choose (hconn base r).exists_walk_length_eq_dist).getVert (t + 1))).exists_walk_length_eq_dist
          dsimp only
          rw [hw]
          exact h3
        · rw [dif_neg h3]; exact ⟨rfl, by simp⟩
      · rw [dif_neg h2]; exact ⟨rfl, by simp⟩
    · rw [dif_neg h1]; exact ⟨rfl, by simp⟩
  have hcops_legal : ∀ i : Fin 1, LegalMoves (2 * Δ + 1) (strat.initial i) (cops i) := by
    intro i t
    fin_cases i
    change (cops 0 t).departure = position base (cops 0) t ∧ (cops 0 t).walk.length ≤ 2 * Δ + 1
    rw [hcops_eq t]
    exact hnext_legal _ _ _
  refine ⟨hcops_legal, ?_⟩
  by_cases hcap : Captured (2 * Δ + 1) start robber cops
  · exact Or.inl hcap
  · right
    have hno_cap_cop : ∀ t, ∀ x ∈ (cops 0 t).walk.support,
        2 * Δ + 1 < (cayleyGraph S).dist x (position start robber t) := by
      intro t x hx
      by_contra hle; push Not at hle
      exact hcap ⟨t, 0, Or.inl ⟨x, hx, hle⟩⟩
    have hno_cap_rob : ∀ t, ∀ x ∈ (robber t).walk.support,
        2 * Δ + 1 < (cayleyGraph S).dist (cops 0 t).arrival x := by
      intro t x hx
      by_contra hle; push Not at hle
      exact hcap ⟨t, 0, Or.inr ⟨x, hx, hle⟩⟩
    have hinv : ∀ t : ℕ,
        (cayleyGraph S).dist base (position base (cops 0) t) = min t (R + Δ + 1) ∧
        (∀ q : (cayleyGraph S).Walk base (position start robber t),
          ∃ z ∈ q.support, (cayleyGraph S).dist z (position base (cops 0) t) ≤ Δ) := by
      intro t
      induction t with
      | zero =>
        refine ⟨by simp [position], fun q => ⟨base, SimpleGraph.Walk.start_mem_support q, by simp [position]⟩⟩
      | succ t ih =>
        obtain ⟨hdist_t, hsep_t⟩ := ih
        set c := position base (cops 0) t
        set r := position start robber t
        have hrob_dep : (robber t).departure = r := (hleg t).1
        have hrob_avoid : ∀ x ∈ (robber t).walk.support, Δ < (cayleyGraph S).dist (cops 0 t).arrival x := by
          intro x hx
          have := hno_cap_rob t x hx
          omega
        by_cases h1 : t < R + Δ + 1
        · have hdist_c : (cayleyGraph S).dist base c = t := by rw [hdist_t]; omega
          set p := Classical.choose (hconn base r).exists_walk_length_eq_dist
          have hp : p.length = (cayleyGraph S).dist base r :=
            Classical.choose_spec (hconn base r).exists_walk_length_eq_dist
          obtain ⟨u, hu_supp, hdu⟩ := hsep_t p
          obtain ⟨k, hk_le, hku⟩ := mem_support_iff_getVert S p u hu_supp
          obtain ⟨hdk_left, hdk_right⟩ := geodesic_getVert_dist S hS p hp k hk_le
          rw [hku] at hdk_left hdk_right
          have h2 : t + 1 < p.length := by
            by_contra hle
            push Not at hle
            have htri1 := dist_triangle S hS base u c
            have htri2 := dist_triangle S hS c u r
            have hdu' : (cayleyGraph S).dist c u ≤ Δ := by rw [SimpleGraph.dist_comm]; exact hdu
            have hcr : (cayleyGraph S).dist c r ≤ 2 * Δ + 1 := by omega
            have hmem : c ∈ (cops 0 t).walk.support := by
              have hdep : (cops 0 t).departure = c := (hcops_legal 0 t).1
              rw [← hdep]
              exact SimpleGraph.Walk.start_mem_support _
            have hgt : 2 * Δ + 1 < (cayleyGraph S).dist c r := hno_cap_cop t c hmem
            omega
          set c' := p.getVert (t + 1)
          have h3 : (cayleyGraph S).dist c c' ≤ 2 * Δ + 1 := by
            have htri_u1 := dist_triangle S hS base u c
            have htri_u2 := dist_triangle S hS base c u
            have hdu' : (cayleyGraph S).dist c u ≤ Δ := by rw [SimpleGraph.dist_comm]; exact hdu
            have hdist_uc' : (cayleyGraph S).dist u c' ≤ Δ + 1 := by
              rw [← hku]
              by_cases hkt : k ≤ t + 1
              · exact (walk_getVert_pair_dist_le S hS p k (t + 1) hkt (by omega)).trans (by omega)
              · rw [SimpleGraph.dist_comm]
                exact (walk_getVert_pair_dist_le S hS p (t + 1) k (by omega) hk_le).trans (by omega)
            exact (dist_triangle S hS c u c').trans (by omega)
          have harr : (cops 0 t).arrival = c' := by
            rw [hcops_eq t]
            change (nextMove c r t).arrival = c'
            dsimp only [nextMove]
            rw [dif_pos h1, dif_pos h2, dif_pos h3]
          have hpos_succ : position base (cops 0) (t + 1) = c' := harr
          rw [hpos_succ]
          refine ⟨?_, ?_⟩
          · have hd' := (geodesic_getVert_dist S hS p hp (t + 1) (by omega)).1
            rw [hd']; omega
          · have hsep_c' : ∀ q : (cayleyGraph S).Walk base r, ∃ z ∈ q.support, (cayleyGraph S).dist z c' ≤ Δ :=
              hB base r p hp c' (SimpleGraph.Walk.getVert_mem_support p (t + 1))
            let hwalk : (cayleyGraph S).Walk r (position start robber (t + 1)) :=
              (robber t).walk.copy hrob_dep rfl
            have hwalk_supp : hwalk.support = (robber t).walk.support :=
              SimpleGraph.Walk.support_copy _ _ _
            have havoid' : ∀ z ∈ hwalk.support, Δ < (cayleyGraph S).dist c' z := by
              intro z hz
              rw [hwalk_supp] at hz
              rw [← harr]
              exact hrob_avoid z hz
            exact sep_preserved_by_walk S hsep_c' hwalk havoid'
        · have harr : (cops 0 t).arrival = c := by
            rw [hcops_eq t]
            change (nextMove c r t).arrival = c
            dsimp only [nextMove]
            rw [dif_neg h1]
          have hpos_succ : position base (cops 0) (t + 1) = c := harr
          rw [hpos_succ]
          refine ⟨by rw [hdist_t]; omega, ?_⟩
          let hwalk : (cayleyGraph S).Walk r (position start robber (t + 1)) :=
            (robber t).walk.copy hrob_dep rfl
          have hwalk_supp : hwalk.support = (robber t).walk.support :=
            SimpleGraph.Walk.support_copy _ _ _
          have havoid' : ∀ z ∈ hwalk.support, Δ < (cayleyGraph S).dist c z := by
            intro z hz
            rw [hwalk_supp] at hz
            rw [← harr]
            exact hrob_avoid z hz
          exact sep_preserved_by_walk S hsep_t hwalk havoid'
    refine ⟨R + Δ + 1, fun t ht x hx => ?_⟩
    obtain ⟨hdist_t, hsep_t⟩ := hinv t
    have hfar : R + Δ < (cayleyGraph S).dist base (position base (cops 0) t) := by rw [hdist_t]; omega
    have h1 : ¬ (t < R + Δ + 1) := by omega
    have harr : (cops 0 t).arrival = position base (cops 0) t := by
      rw [hcops_eq t]
      dsimp only [nextMove]
      rw [dif_neg h1]
    have hrob_dep : (robber t).departure = position start robber t := (hleg t).1
    let hwalk : (cayleyGraph S).Walk (position start robber t) (position start robber (t + 1)) :=
      (robber t).walk.copy hrob_dep rfl
    have hwalk_supp : hwalk.support = (robber t).walk.support :=
      SimpleGraph.Walk.support_copy _ _ _
    have hx' : x ∈ hwalk.support := by rw [hwalk_supp]; exact hx
    have havoid : ∀ z ∈ hwalk.support, Δ < (cayleyGraph S).dist (position base (cops 0) t) z := by
      intro z hz
      rw [hwalk_supp] at hz
      rw [← harr]
      have := hno_cap_rob t z hz
      omega
    exact sep_defends_ball S hS hfar hsep_t hwalk havoid x hx'

end BottleneckWin

/-! ### Section 4: Vertex-Disjoint Menger's Theorem via Augmenting Paths -/

section Menger

variable {V : Type*}

/-- Directed edges along a walk. -/
def walkDirEdges {Γ : SimpleGraph V} : ∀ {a b : V}, Γ.Walk a b → List (V × V)
  | _, _, .nil => []
  | a, _, @SimpleGraph.Walk.cons _ _ _ u _ _ rest => (a, u) :: walkDirEdges rest

lemma mem_walkDirEdges_adj {Γ : SimpleGraph V} {a b : V} (w : Γ.Walk a b) {e : V × V}
    (he : e ∈ walkDirEdges w) : Γ.Adj e.1 e.2 := by
  induction w with
  | nil => simp [walkDirEdges] at he
  | @cons u v _ huv rest ih =>
    simp only [walkDirEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact huv
    · exact ih he

lemma mem_walkDirEdges_support {Γ : SimpleGraph V} {a b : V} (w : Γ.Walk a b) {e : V × V}
    (he : e ∈ walkDirEdges w) : e.1 ∈ w.support ∧ e.2 ∈ w.support := by
  induction w with
  | nil => simp [walkDirEdges] at he
  | @cons u v _ _ rest ih =>
    simp only [walkDirEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)⟩
    · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

lemma walkDirEdges_getVert {Γ : SimpleGraph V} {a b : V} (w : Γ.Walk a b) (i : ℕ)
    (hi : i < w.length) : (w.getVert i, w.getVert (i + 1)) ∈ walkDirEdges w := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons u v _ _ rest ih =>
    cases i with
    | zero => simp [walkDirEdges, SimpleGraph.Walk.getVert]
    | succ i =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      simp only [walkDirEdges, List.mem_cons, SimpleGraph.Walk.getVert]
      right
      exact ih i (by omega)

lemma walkDirEdges_mem_iff_getVert {Γ : SimpleGraph V} {a b : V} (w : Γ.Walk a b) (e : V × V) :
    e ∈ walkDirEdges w ↔ ∃ i < w.length, w.getVert i = e.1 ∧ w.getVert (i + 1) = e.2 := by
  constructor
  · intro he
    induction w with
    | nil => simp [walkDirEdges] at he
    | @cons u v _ _ rest ih =>
      simp only [walkDirEdges, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨0, by simp, rfl, by simp⟩
      · obtain ⟨i, hi, h1, h2⟩ := ih he
        exact ⟨i + 1, by simp; omega, h1, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    rcases e with ⟨u, v⟩
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact walkDirEdges_getVert w i hi

private lemma walkDirEdges_map_fst {Γ : SimpleGraph V} {a b : V} (w : Γ.Walk a b) :
    (walkDirEdges w).map Prod.fst = w.support.dropLast := by
  induction w with
  | nil => simp [walkDirEdges]
  | @cons u v c _ rest ih =>
    simp only [walkDirEdges, List.map_cons, SimpleGraph.Walk.support_cons]
    rw [List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest), ih]

private lemma walkDirEdges_length {Γ : SimpleGraph V} {a b : V} (w : Γ.Walk a b) :
    (walkDirEdges w).length = w.length := by
  induction w with
  | nil => simp [walkDirEdges]
  | @cons _ _ _ _ rest ih => simp [walkDirEdges, ih]

private lemma walkDirEdges_append {Γ : SimpleGraph V} {a b c : V}
    (p : Γ.Walk a b) (q : Γ.Walk b c) :
    walkDirEdges (p.append q) = walkDirEdges p ++ walkDirEdges q := by
  induction p with
  | nil => simp [walkDirEdges]
  | @cons x y z hxy rest ihp =>
    simp [walkDirEdges, ihp]

private lemma walkDirEdges_concat {Γ : SimpleGraph V} {a b c : V} (p : Γ.Walk a b) (hbc : Γ.Adj b c) :
    walkDirEdges (p.concat hbc) = walkDirEdges p ++ [(b, c)] := by
  rw [SimpleGraph.Walk.concat_eq_append, walkDirEdges_append]
  rfl

private lemma mem_support_iff_getVert_gen {Γ : SimpleGraph V} {a b : V} (w : Γ.Walk a b) (u : V)
    (hu : u ∈ w.support) : ∃ k ≤ w.length, w.getVert k = u := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    exact ⟨0, le_refl 0, hu.symm⟩
  | @cons x y z _ rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, hku⟩ := ih hu
      exact ⟨k + 1, Nat.succ_le_succ hk, hku⟩

/-- A clean family of `j` pairwise vertex-disjoint simple walks from `Src` to `Tgt` avoiding `Forb`,
    meeting `Src` only at their start and `Tgt` only at their end. -/
structure DisjointPaths (Γ : SimpleGraph V) (Forb Src Tgt : Set V) (j : ℕ) where
  src : Fin j → V
  tgt : Fin j → V
  walk : ∀ i : Fin j, Γ.Walk (src i) (tgt i)
  src_mem : ∀ i, src i ∈ Src
  tgt_mem : ∀ i, tgt i ∈ Tgt
  isPath : ∀ i, (walk i).IsPath
  avoid_forb : ∀ i, ∀ z ∈ (walk i).support, z ∉ Forb
  internal_not_src : ∀ i, ∀ k, 0 < k → k ≤ (walk i).length → (walk i).getVert k ∉ Src
  internal_not_tgt : ∀ i, ∀ k, k < (walk i).length → (walk i).getVert k ∉ Tgt
  disjoint : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ z, z ∈ (walk i₁).support → z ∉ (walk i₂).support

/-- A valid unit vertex-capacity flow of value `j` from `Src` to `Tgt` avoiding `Forb`. -/
structure ValidFlow [DecidableEq V] (Γ : SimpleGraph V) (Forb Src Tgt : Set V)
    (E : Finset (V × V)) (j : ℕ) : Prop where
  adj : ∀ e ∈ E, Γ.Adj e.1 e.2
  avoid : ∀ e ∈ E, e.1 ∉ Forb ∧ e.2 ∉ Forb
  no_leave_tgt : ∀ e ∈ E, e.1 ∉ Tgt
  no_enter_src : ∀ e ∈ E, e.2 ∉ Src
  in_le : ∀ v, (E.filter (fun e => e.2 = v)).card ≤ 1
  out_le : ∀ v, (E.filter (fun e => e.1 = v)).card ≤ 1
  src_in_zero : ∀ v ∈ Src, (E.filter (fun e => e.2 = v)).card = 0
  tgt_out_zero : ∀ v ∈ Tgt, (E.filter (fun e => e.1 = v)).card = 0
  balanced : ∀ v, v ∉ Src → v ∉ Tgt →
    (E.filter (fun e => e.2 = v)).card = (E.filter (fun e => e.1 = v)).card
  flow_val : ∃ S_src : Finset (V × V), (∀ e, e ∈ S_src ↔ e ∈ E ∧ e.1 ∈ Src) ∧ S_src.card = j

/-- Follow unique outgoing edges in a valid flow from a vertex `s`. -/
private lemma trace_flow_path [DecidableEq V] {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    {E : Finset (V × V)} {j : ℕ} (hF : ValidFlow Γ Forb Src Tgt E j)
    (hDisjST : Disjoint Src Tgt)
    (s : V) (hs : s ∈ Src) (hs_out : ∃ v, (s, v) ∈ E) :
    ∃ (t : V) (w : Γ.Walk s t),
      t ∈ Tgt ∧ w.IsPath ∧
      (∀ e ∈ walkDirEdges w, e ∈ E) ∧
      (∀ z ∈ w.support, z ∉ Forb) ∧
      (∀ k, 0 < k → k ≤ w.length → w.getVert k ∉ Src) ∧
      (∀ k, k < w.length → w.getVert k ∉ Tgt) := by
  classical
  have hstep : ∀ (u : V) (w : Γ.Walk s u),
      w.IsPath → (∀ e ∈ walkDirEdges w, e ∈ E) →
      (u = s ∨ (∃ x, (x, u) ∈ E)) →
      u ∉ Tgt →
      ∃ v, (u, v) ∈ E ∧ v ∉ w.support := by
    intro u w hw_path hw_E hu_in hu_ntgt
    have hout : ∃ v, (u, v) ∈ E := by
      rcases hu_in with rfl | ⟨x, hxu⟩
      · exact hs_out
      · have hnsrc : u ∉ Src := hF.no_enter_src (x, u) hxu
        have hin1 : 0 < (E.filter (fun e => e.2 = u)).card :=
          Finset.card_pos.mpr ⟨(x, u), Finset.mem_filter.mpr ⟨hxu, rfl⟩⟩
        have hout1 : 0 < (E.filter (fun e => e.1 = u)).card := by
          rw [← hF.balanced u hnsrc hu_ntgt]; exact hin1
        obtain ⟨⟨a, b⟩, he⟩ := Finset.card_pos.mp hout1
        rw [Finset.mem_filter] at he
        dsimp only at he
        exact ⟨b, he.2 ▸ he.1⟩
    obtain ⟨v, huv⟩ := hout
    refine ⟨v, huv, ?_⟩
    intro hv_mem
    obtain ⟨k, hk_le, hkv⟩ := mem_support_iff_getVert_gen w v hv_mem
    cases k with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero] at hkv
      rw [hkv] at hs
      exact hF.no_enter_src (u, v) huv hs
    | succ k' =>
      have hk'_lt : k' < w.length := by omega
      have hedge : (w.getVert k', w.getVert (k' + 1)) ∈ walkDirEdges w :=
        walkDirEdges_getVert w k' hk'_lt
      rw [hkv] at hedge
      have hmem1 : (w.getVert k', v) ∈ E := hw_E _ hedge
      have heq_pred : w.getVert k' = u := by
        have hle1 := hF.in_le v
        have h1 : (w.getVert k', v) ∈ E.filter (fun e => e.2 = v) :=
          Finset.mem_filter.mpr ⟨hmem1, rfl⟩
        have h2 : (u, v) ∈ E.filter (fun e => e.2 = v) :=
          Finset.mem_filter.mpr ⟨huv, rfl⟩
        have hsub := Finset.card_le_one.mp hle1 _ h1 _ h2
        exact (Prod.mk.inj hsub).1
      have hdup := hw_path.support_nodup
      have hlen_supp : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
      have hget1 : w.support[k']'(by omega) = w.getVert k' :=
        (SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)).symm
      have hget2 : w.support[w.length]'(by omega) = u := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem w (le_refl _), SimpleGraph.Walk.getVert_length]
      have hval : w.support[k']'(by omega) = w.support[w.length]'(by omega) := by
        rw [hget1, hget2, heq_pred]
      have hidx_eq : k' = w.length :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hdup) (a₁ := ⟨k', by omega⟩) (a₂ := ⟨w.length, by omega⟩) hval)
      omega
  have hbuild : ∀ (n : ℕ) (u : V) (w : Γ.Walk s u),
      w.IsPath → (∀ e ∈ walkDirEdges w, e ∈ E) →
      (u = s ∨ ∃ x, (x, u) ∈ E) →
      E.card + 1 - w.length ≤ n →
      ∃ (t : V) (w' : Γ.Walk s t),
        t ∈ Tgt ∧ w'.IsPath ∧ (∀ e ∈ walkDirEdges w', e ∈ E) := by
    intro n
    induction n with
    | zero =>
      intro u w hw_path hw_E _ hlen
      exfalso
      have hdistinct : (walkDirEdges w).Nodup := by
        have hnodup_map : ((walkDirEdges w).map Prod.fst).Nodup := by
          rw [walkDirEdges_map_fst]
          exact hw_path.support_nodup.sublist (List.dropLast_sublist _)
        exact List.Nodup.of_map Prod.fst hnodup_map
      have hcard_le : (walkDirEdges w).toFinset.card ≤ E.card :=
        Finset.card_le_card (fun e he => hw_E e (List.mem_toFinset.mp he))
      rw [List.toFinset_card_of_nodup hdistinct, walkDirEdges_length] at hcard_le
      omega
    | succ n ih =>
      intro u w hw_path hw_E hu_in hlen
      by_cases hu_tgt : u ∈ Tgt
      · exact ⟨u, w, hu_tgt, hw_path, hw_E⟩
      · obtain ⟨v, huv, hv_not⟩ := hstep u w hw_path hw_E hu_in hu_tgt
        let w1 : Γ.Walk s v := w.concat (hF.adj (u, v) huv)
        have hw1_path : w1.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
          refine ⟨hw_path.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
          simp only [List.mem_singleton] at hy
          exact hv_not (by rwa [← hy, ← hxy])
        have hw1_E : ∀ e ∈ walkDirEdges w1, e ∈ E := by
          intro e he
          rw [walkDirEdges_concat w (hF.adj (u, v) huv), List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hw_E e he
          · exact huv
        have hw1_len : w1.length = w.length + 1 := SimpleGraph.Walk.length_concat w _
        exact ih v w1 hw1_path hw1_E (Or.inr ⟨u, huv⟩) (by omega)
  obtain ⟨t, w, ht, hw_path, hw_E⟩ :=
    hbuild (E.card + 1) s SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp [walkDirEdges]) (Or.inl rfl) (by simp)
  have hw_pos : 0 < w.length := by
    by_contra h0
    have hlen0 : w.length = 0 := by omega
    have hst : s = t := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
    rw [hst] at hs
    exact Set.disjoint_left.mp hDisjST hs ht
  refine ⟨t, w, ht, hw_path, hw_E, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk_le, rfl⟩ := mem_support_iff_getVert_gen w z hz
    by_cases hk : k < w.length
    · exact (hF.avoid _ (hw_E _ (walkDirEdges_getVert w k hk))).1
    · have hk_eq : k = w.length := by omega
      rw [hk_eq]
      have hprev := walkDirEdges_getVert w (w.length - 1) (by omega)
      have hsub : w.length - 1 + 1 = w.length := by omega
      rw [hsub] at hprev
      exact (hF.avoid _ (hw_E _ hprev)).2
  · intro k hk_pos hk_le
    have hprev := walkDirEdges_getVert w (k - 1) (by omega)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub] at hprev
    exact hF.no_enter_src _ (hw_E _ hprev)
  · intro k hk_lt
    exact hF.no_leave_tgt _ (hw_E _ (walkDirEdges_getVert w k hk_lt))

/-- Convert any valid flow of value `j` into `j` pairwise vertex-disjoint clean simple paths. -/
lemma flow_to_disjointPaths [DecidableEq V] {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    {E : Finset (V × V)} {j : ℕ} (hF : ValidFlow Γ Forb Src Tgt E j)
    (hDisjST : Disjoint Src Tgt) :
    Nonempty (DisjointPaths Γ Forb Src Tgt j) := by
  classical
  obtain ⟨E_src, hE_src_mem, hcard⟩ := hF.flow_val
  let eFin : Fin j ≃ E_src := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  have hsrc_inj : Function.Injective (fun i : Fin j => (eFin i).val.1) := by
    intro i₁ i₂ heq
    have h1 : (eFin i₁).val ∈ E.filter (fun e => e.1 = (eFin i₁).val.1) :=
      Finset.mem_filter.mpr ⟨(hE_src_mem _ |>.mp (eFin i₁).prop).1, rfl⟩
    have h2 : (eFin i₂).val ∈ E.filter (fun e => e.1 = (eFin i₁).val.1) :=
      Finset.mem_filter.mpr ⟨(hE_src_mem _ |>.mp (eFin i₂).prop).1, heq.symm⟩
    have hveq : (eFin i₁).val = (eFin i₂).val := Finset.card_le_one.mp (hF.out_le _) _ h1 _ h2
    exact eFin.injective (Subtype.ext hveq)
  have hex : ∀ i : Fin j, ∃ (t : V) (w : Γ.Walk (eFin i).val.1 t),
      t ∈ Tgt ∧ w.IsPath ∧
      (∀ e ∈ walkDirEdges w, e ∈ E) ∧
      (∀ z ∈ w.support, z ∉ Forb) ∧
      (∀ k, 0 < k → k ≤ w.length → w.getVert k ∉ Src) ∧
      (∀ k, k < w.length → w.getVert k ∉ Tgt) := by
    intro i
    have hi := (hE_src_mem _).mp (eFin i).prop
    exact trace_flow_path hF hDisjST (eFin i).val.1 hi.2 ⟨(eFin i).val.2, hi.1⟩
  let tgtFn : Fin j → V := fun i => Classical.choose (hex i)
  let walkFn : ∀ i : Fin j, Γ.Walk (eFin i).val.1 (tgtFn i) :=
    fun i => Classical.choose (Classical.choose_spec (hex i))
  have hspec : ∀ i : Fin j,
      tgtFn i ∈ Tgt ∧ (walkFn i).IsPath ∧
      (∀ e ∈ walkDirEdges (walkFn i), e ∈ E) ∧
      (∀ z ∈ (walkFn i).support, z ∉ Forb) ∧
      (∀ k, 0 < k → k ≤ (walkFn i).length → (walkFn i).getVert k ∉ Src) ∧
      (∀ k, k < (walkFn i).length → (walkFn i).getVert k ∉ Tgt) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  refine ⟨{
    src := fun i => (eFin i).val.1
    tgt := tgtFn
    walk := walkFn
    src_mem := fun i => ((hE_src_mem _).mp (eFin i).prop).2
    tgt_mem := fun i => (hspec i).1
    isPath := fun i => (hspec i).2.1
    avoid_forb := fun i => (hspec i).2.2.2.1
    internal_not_src := fun i => (hspec i).2.2.2.2.1
    internal_not_tgt := fun i => (hspec i).2.2.2.2.2
    disjoint := ?_
  }⟩
  intro i₁ i₂ hne z hz₁ hz₂
  have hexk : ∃ k, k ≤ (walkFn i₁).length ∧ (walkFn i₁).getVert k ∈ (walkFn i₂).support := by
    obtain ⟨k, hk, hkz⟩ := mem_support_iff_getVert_gen (walkFn i₁) z hz₁
    exact ⟨k, hk, hkz.symm ▸ hz₂⟩
  have hk₁_spec := Nat.find_spec hexk
  generalize hk₁_def : Nat.find hexk = k₁ at hk₁_spec
  obtain ⟨k₂, hk₂_le, hk₂_eq⟩ := mem_support_iff_getVert_gen (walkFn i₂) ((walkFn i₁).getVert k₁) hk₁_spec.2
  cases k₁ with
  | zero =>
    simp only [SimpleGraph.Walk.getVert_zero] at hk₂_eq
    cases k₂ with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero] at hk₂_eq
      exact hne (hsrc_inj hk₂_eq.symm)
    | succ k₂' =>
      have hnsrc := (hspec i₂).2.2.2.2.1 (k₂' + 1) (Nat.succ_pos _) hk₂_le
      rw [hk₂_eq] at hnsrc
      exact hnsrc ((hE_src_mem _).mp (eFin i₁).prop).2
  | succ k₁' =>
    cases k₂ with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero] at hk₂_eq
      have hnsrc := (hspec i₁).2.2.2.2.1 (k₁' + 1) (Nat.succ_pos _) hk₁_spec.1
      rw [← hk₂_eq] at hnsrc
      exact hnsrc ((hE_src_mem _).mp (eFin i₂).prop).2
    | succ k₂' =>
      have he₁ : ((walkFn i₁).getVert k₁', (walkFn i₁).getVert (k₁' + 1)) ∈ E :=
        (hspec i₁).2.2.1 _ (walkDirEdges_getVert (walkFn i₁) k₁' (by omega))
      have he₂ : ((walkFn i₂).getVert k₂', (walkFn i₂).getVert (k₂' + 1)) ∈ E :=
        (hspec i₂).2.2.1 _ (walkDirEdges_getVert (walkFn i₂) k₂' (by omega))
      rw [hk₂_eq] at he₂
      have hpred_eq : (walkFn i₁).getVert k₁' = (walkFn i₂).getVert k₂' := by
        have h1 : ((walkFn i₁).getVert k₁', (walkFn i₁).getVert (k₁' + 1)) ∈
            E.filter (fun e => e.2 = (walkFn i₁).getVert (k₁' + 1)) :=
          Finset.mem_filter.mpr ⟨he₁, rfl⟩
        have h2 : ((walkFn i₂).getVert k₂', (walkFn i₁).getVert (k₁' + 1)) ∈
            E.filter (fun e => e.2 = (walkFn i₁).getVert (k₁' + 1)) :=
          Finset.mem_filter.mpr ⟨he₂, rfl⟩
        exact (Prod.mk.inj (Finset.card_le_one.mp (hF.in_le _) _ h1 _ h2)).1
      have hk_lt : k₁' < Nat.find hexk := by omega
      have hmin := Nat.find_min hexk hk_lt
      exact hmin ⟨by omega, hpred_eq ▸ SimpleGraph.Walk.getVert_mem_support (walkFn i₂) k₂'⟩

/-- Residual adjacency on `V × Bool` (`false` = in-copy, `true` = out-copy) for a clean path family. -/
def ResAdj (Γ : SimpleGraph V) (Forb Src Tgt : Set V)
    (E : Finset (V × V)) (used : Finset V) (a b : V × Bool) : Prop :=
  (a.2 = false ∧ b.2 = true ∧ a.1 = b.1 ∧ a.1 ∉ Forb ∧ a.1 ∉ used) ∨
  (a.2 = true ∧ b.2 = false ∧ a.1 = b.1 ∧ a.1 ∈ used) ∨
  (a.2 = true ∧ b.2 = false ∧ Γ.Adj a.1 b.1 ∧ a.1 ∉ Forb ∧ b.1 ∉ Forb ∧
    a.1 ∉ Tgt ∧ b.1 ∉ Src ∧ (a.1, b.1) ∉ E) ∨
  (a.2 = false ∧ b.2 = true ∧ (b.1, a.1) ∈ E)

/-- A directed walk in `ResAdj` represented as a non-empty list of nodes. -/
def IsResWalk (Γ : SimpleGraph V) (Forb Src Tgt : Set V)
    (E : Finset (V × V)) (used : Finset V) : List (V × Bool) → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => ResAdj Γ Forb Src Tgt E used a b ∧ IsResWalk Γ Forb Src Tgt E used (b :: rest)

/-- Shortcut any residual walk to a `Nodup` residual walk with the same endpoints. -/
private lemma exists_nodup_resWalk {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    {E : Finset (V × V)} {used : Finset V} {a b : V × Bool}
    (h : ∃ Q : List (V × Bool), IsResWalk Γ Forb Src Tgt E used Q ∧
      Q.head? = some a ∧ Q.getLast? = some b) :
    ∃ Q : List (V × Bool), IsResWalk Γ Forb Src Tgt E used Q ∧
      Q.head? = some a ∧ Q.getLast? = some b ∧ Q.Nodup := by
  classical
  have hexlen : ∃ n, ∃ Q : List (V × Bool), Q.length = n ∧
      IsResWalk Γ Forb Src Tgt E used Q ∧ Q.head? = some a ∧ Q.getLast? = some b := by
    obtain ⟨Q, hQ⟩ := h
    exact ⟨Q.length, Q, rfl, hQ⟩
  let n := Nat.find hexlen
  obtain ⟨Q, hQlen, hQw, hQh, hQl⟩ := Nat.find_spec hexlen
  refine ⟨Q, hQw, hQh, hQl, ?_⟩
  by_contra hnot
  -- Extract a repeated element and delete the cycle between its two occurrences.
  have hsplit : ∀ (L : List (V × Bool)), ¬ L.Nodup →
      ∃ L₁ x L₂ L₃, L = L₁ ++ x :: L₂ ++ x :: L₃ := by
    intro L
    induction L with
    | nil => intro h; exact absurd List.nodup_nil h
    | cons y ys ih =>
      intro h
      rw [List.nodup_cons] at h
      by_cases hy : y ∈ ys
      · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hy
        exact ⟨[], y, L₂, L₃, by simp⟩
      · have hnot' : ¬ ys.Nodup := fun hys => h ⟨hy, hys⟩
        obtain ⟨L₁, x, L₂, L₃, rfl⟩ := ih hnot'
        exact ⟨y :: L₁, x, L₂, L₃, by simp⟩
  obtain ⟨L₁, x, L₂, L₃, hQeq⟩ := hsplit Q hnot
  let Q' := L₁ ++ x :: L₃
  have hcut : ∀ (A B C : List (V × Bool)) (z : V × Bool),
      IsResWalk Γ Forb Src Tgt E used (A ++ z :: B ++ z :: C) →
      IsResWalk Γ Forb Src Tgt E used (A ++ z :: C) := by
    intro A B C z
    induction A with
    | nil =>
      simp only [List.nil_append]
      intro hW
      have hsuff : ∀ (P R : List (V × Bool)),
          IsResWalk Γ Forb Src Tgt E used (P ++ R) → R ≠ [] →
          IsResWalk Γ Forb Src Tgt E used R := by
        intro P R
        induction P with
        | nil => intro h _; exact h
        | cons u us ihp =>
          intro h hne
          cases us with
          | nil =>
            cases R with
            | nil => exact absurd rfl hne
            | cons r rs => exact h.2
          | cons u2 us2 =>
            exact ihp h.2 hne
      exact hsuff (z :: B) (z :: C) (by simpa [List.cons_append] using hW) (List.cons_ne_nil _ _)
    | cons u us iha =>
      intro hW
      cases us with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hW ⊢
        exact ⟨hW.1, iha hW.2⟩
      | cons u2 us2 =>
        simp only [List.cons_append] at hW ⊢
        exact ⟨hW.1, iha hW.2⟩
  have hQ'w : IsResWalk Γ Forb Src Tgt E used Q' := hcut L₁ L₂ L₃ x (hQeq ▸ hQw)
  have hQ'h : Q'.head? = some a := by
    cases L₁ with
    | nil =>
      simp only [Q', List.nil_append, List.head?_cons]
      simp only [hQeq, List.nil_append, List.cons_append, List.head?_cons] at hQh
      exact hQh
    | cons u us =>
      simp only [Q', List.cons_append, List.head?_cons]
      simp only [hQeq, List.cons_append, List.head?_cons] at hQh
      exact hQh
  have hQ'l : Q'.getLast? = some b := by
    have h1 : (L₁ ++ x :: L₃).getLast? = (x :: L₃).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    have h2 : (L₁ ++ x :: L₂ ++ x :: L₃).getLast? = (x :: L₃).getLast? := by
      have hassoc : L₁ ++ x :: L₂ ++ x :: L₃ = (L₁ ++ x :: L₂) ++ (x :: L₃) := by
        simp [List.append_assoc]
      exact hassoc ▸ List.getLast?_append_of_ne_nil (L₁ ++ x :: L₂) (List.cons_ne_nil x L₃)
    rw [hQeq] at hQl
    rw [h1, ← h2]
    exact hQl
  have hQ'lt : Q'.length < n := by
    have : Q'.length < Q.length := by rw [hQeq]; simp [Q']
    omega
  exact Nat.find_min hexlen hQ'lt ⟨Q', rfl, hQ'w, hQ'h, hQ'l⟩

/-- List of consecutive pairs (arcs) of a list. -/
private def listArcs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: listArcs (b :: rest)

private lemma listArcs_nodup {α : Type*} {L : List α} (h : L.Nodup) : (listArcs L).Nodup := by
  induction L with
  | nil => simp [listArcs]
  | cons a rest ih =>
    cases rest with
    | nil => simp [listArcs]
    | cons b rest' =>
      rw [List.nodup_cons] at h
      simp only [listArcs, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      have hfst : ∀ {L' : List α} {p : α × α}, p ∈ listArcs L' → p.1 ∈ L' := by
        intro L' p hp
        induction L' with
        | nil => simp [listArcs] at hp
        | cons x xs ihx =>
          cases xs with
          | nil => simp [listArcs] at hp
          | cons y ys =>
            simp only [listArcs, List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ihx hp)
      exact h.1 (hfst hmem)

private lemma listArcs_mem_resAdj {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    {E : Finset (V × V)} {used : Finset V} {Q : List (V × Bool)}
    (hQ : IsResWalk Γ Forb Src Tgt E used Q) {p : (V × Bool) × (V × Bool)}
    (hp : p ∈ listArcs Q) : ResAdj Γ Forb Src Tgt E used p.1 p.2 := by
  induction Q with
  | nil => exact False.elim hQ
  | cons a rest ih =>
    cases rest with
    | nil => simp [listArcs] at hp
    | cons b rest' =>
      simp only [listArcs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hQ.1
      · exact ih hQ.2 hp

/-- Flow balance along any non-empty list `Q` from `a₀` to `aN`:
    `outCount(x) - inCount(x) = [x = a₀] - [x = aN]`. -/
private lemma listArcs_balance {α : Type*} [DecidableEq α] (Q : List α) (a₀ aN x : α)
    (hhead : Q.head? = some a₀) (hlast : Q.getLast? = some aN) :
    (((listArcs Q).filter (fun p => p.1 = x)).length : ℤ) -
    (((listArcs Q).filter (fun p => p.2 = x)).length : ℤ) =
    (if x = a₀ then 1 else 0) - (if x = aN then 1 else 0) := by
  induction Q generalizing a₀ with
  | nil => simp at hhead
  | cons u rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [listArcs]
    | cons v rest' =>
      have hlast' : (v :: rest').getLast? = some aN := by
        simpa [List.getLast?_cons_cons] using hlast
      have hih := ih v rfl hlast'
      simp only [listArcs, List.filter_cons]
      by_cases hux : u = x <;> by_cases hvx : v = x <;> by_cases hax : x = aN
      all_goals
        subst_vars
        simp_all [eq_comm]
        try omega

/-- Convert a clean family of `j` disjoint paths into its edge-set valid flow of value `j`. -/
private lemma disjointPaths_to_validFlow [DecidableEq V] {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    (hDisjST : Disjoint Src Tgt) {j : ℕ} (P : DisjointPaths Γ Forb Src Tgt j) :
    ValidFlow Γ Forb Src Tgt
      (Finset.univ.biUnion (fun i : Fin j => (walkDirEdges (P.walk i)).toFinset)) j := by
  classical
  let E : Finset (V × V) := Finset.univ.biUnion (fun i : Fin j => (walkDirEdges (P.walk i)).toFinset)
  have hE_adj : ∀ e ∈ E, Γ.Adj e.1 e.2 := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    exact mem_walkDirEdges_adj (P.walk i) (List.mem_toFinset.mp hi)
  have hwalk_pos : ∀ i : Fin j, 0 < (P.walk i).length := by
    intro i
    by_contra h0
    have hlen0 : (P.walk i).length = 0 := by omega
    have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
    exact Set.disjoint_left.mp hDisjST (P.src_mem i) (heq ▸ P.tgt_mem i)
  have hE_no_tgt : ∀ e ∈ E, e.1 ∉ Tgt := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi
    obtain ⟨k, hk, h1, _⟩ := hi
    rw [← h1]; exact P.internal_not_tgt i k hk
  have hE_no_src : ∀ e ∈ E, e.2 ∉ Src := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi
    obtain ⟨k, hk, _, h2⟩ := hi
    rw [← h2]; exact P.internal_not_src i (k + 1) (Nat.succ_pos _) (by omega)
  have hE_avoid : ∀ e ∈ E, e.1 ∉ Forb ∧ e.2 ∉ Forb := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    have hsup := mem_walkDirEdges_support (P.walk i) (List.mem_toFinset.mp hi)
    exact ⟨P.avoid_forb i _ hsup.1, P.avoid_forb i _ hsup.2⟩
  have hgetVert_inj : ∀ (i : Fin j) (k₁ k₂ : ℕ),
      k₁ ≤ (P.walk i).length → k₂ ≤ (P.walk i).length →
      (P.walk i).getVert k₁ = (P.walk i).getVert k₂ → k₁ = k₂ := by
    intro i k₁ k₂ hk₁ hk₂ heq
    have hnodup := (P.isPath i).support_nodup
    have hlen := SimpleGraph.Walk.length_support (P.walk i)
    have h1 := SimpleGraph.Walk.getVert_eq_support_getElem (P.walk i) hk₁
    have h2 := SimpleGraph.Walk.getVert_eq_support_getElem (P.walk i) hk₂
    have hval : (P.walk i).support[k₁]'(by omega) = (P.walk i).support[k₂]'(by omega) := by
      rw [← h1, ← h2, heq]
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨k₁, by omega⟩) (a₂ := ⟨k₂, by omega⟩) hval)
  have hin_le : ∀ v, (E.filter (fun e => e.2 = v)).card ≤ 1 := by
    intro v
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    rw [Finset.mem_filter] at he₁ he₂
    rw [Finset.mem_biUnion] at he₁ he₂
    obtain ⟨⟨i₁, _, hi₁⟩, hv₁⟩ := he₁
    obtain ⟨⟨i₂, _, hi₂⟩, hv₂⟩ := he₂
    rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi₁ hi₂
    obtain ⟨k₁, hk₁, ha₁, hb₁⟩ := hi₁
    obtain ⟨k₂, hk₂, ha₂, hb₂⟩ := hi₂
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have h1 : v ∈ (P.walk i₁).support := by
        rw [← hv₁, ← hb₁]; exact SimpleGraph.Walk.getVert_mem_support _ _
      have h2 : v ∈ (P.walk i₂).support := by
        rw [← hv₂, ← hb₂]; exact SimpleGraph.Walk.getVert_mem_support _ _
      exact P.disjoint i₁ i₂ hne v h1 h2
    subst hi_eq
    have hk_eq : k₁ + 1 = k₂ + 1 :=
      hgetVert_inj i₁ (k₁ + 1) (k₂ + 1) (by omega) (by omega) (by rw [hb₁, hb₂, hv₁, hv₂])
    have hk12 : k₁ = k₂ := by omega
    ext
    · rw [← ha₁, ← ha₂, hk12]
    · rw [hv₁, hv₂]
  have hout_le : ∀ v, (E.filter (fun e => e.1 = v)).card ≤ 1 := by
    intro v
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    rw [Finset.mem_filter] at he₁ he₂
    rw [Finset.mem_biUnion] at he₁ he₂
    obtain ⟨⟨i₁, _, hi₁⟩, hv₁⟩ := he₁
    obtain ⟨⟨i₂, _, hi₂⟩, hv₂⟩ := he₂
    rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi₁ hi₂
    obtain ⟨k₁, hk₁, ha₁, hb₁⟩ := hi₁
    obtain ⟨k₂, hk₂, ha₂, hb₂⟩ := hi₂
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have h1 : v ∈ (P.walk i₁).support := by
        rw [← hv₁, ← ha₁]; exact SimpleGraph.Walk.getVert_mem_support _ _
      have h2 : v ∈ (P.walk i₂).support := by
        rw [← hv₂, ← ha₂]; exact SimpleGraph.Walk.getVert_mem_support _ _
      exact P.disjoint i₁ i₂ hne v h1 h2
    subst hi_eq
    have hk12 : k₁ = k₂ :=
      hgetVert_inj i₁ k₁ k₂ (by omega) (by omega) (by rw [ha₁, ha₂, hv₁, hv₂])
    ext
    · rw [hv₁, hv₂]
    · rw [← hb₁, ← hb₂, hk12]
  have hsrc_in : ∀ v ∈ Src, (E.filter (fun e => e.2 = v)).card = 0 := by
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h2
    exact hE_no_src e he (h2 ▸ hv)
  have htgt_out : ∀ v ∈ Tgt, (E.filter (fun e => e.1 = v)).card = 0 := by
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h1
    exact hE_no_tgt e he (h1 ▸ hv)
  have hbal : ∀ v, v ∉ Src → v ∉ Tgt →
      (E.filter (fun e => e.2 = v)).card = (E.filter (fun e => e.1 = v)).card := by
    intro v hns hnt
    have hiff : (E.filter (fun e => e.2 = v)).Nonempty ↔ (E.filter (fun e => e.1 = v)).Nonempty := by
      constructor
      · rintro ⟨e, he⟩
        rw [Finset.mem_filter] at he
        obtain ⟨heE, hv2⟩ := he
        rw [Finset.mem_biUnion] at heE
        obtain ⟨i, _, hi⟩ := heE
        rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi
        obtain ⟨k, hk, _, h2⟩ := hi
        have hk1_lt : k + 1 < (P.walk i).length := by
          by_contra hge
          have hkeq : k + 1 = (P.walk i).length := by omega
          have hvt : v = P.tgt i := by
            rw [← hv2, ← h2, hkeq, SimpleGraph.Walk.getVert_length]
          exact hnt (hvt ▸ P.tgt_mem i)
        refine ⟨((P.walk i).getVert (k + 1), (P.walk i).getVert (k + 2)),
          Finset.mem_filter.mpr ⟨?_, by rw [h2, hv2]⟩⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          List.mem_toFinset.mpr (walkDirEdges_getVert (P.walk i) (k + 1) hk1_lt)⟩
      · rintro ⟨e, he⟩
        rw [Finset.mem_filter] at he
        obtain ⟨heE, hv1⟩ := he
        rw [Finset.mem_biUnion] at heE
        obtain ⟨i, _, hi⟩ := heE
        rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi
        obtain ⟨k, hk, h1, _⟩ := hi
        have hk_pos : 0 < k := by
          by_contra h0
          have hkeq : k = 0 := by omega
          have hvs : v = P.src i := by
            rw [← hv1, ← h1, hkeq, SimpleGraph.Walk.getVert_zero]
          exact hns (hvs ▸ P.src_mem i)
        have hsub : k - 1 + 1 = k := by omega
        refine ⟨((P.walk i).getVert (k - 1), (P.walk i).getVert k),
          Finset.mem_filter.mpr ⟨?_, by rw [h1, hv1]⟩⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          List.mem_toFinset.mpr (by rw [← hsub]; exact walkDirEdges_getVert (P.walk i) (k - 1) (by omega))⟩
    have h1 := hin_le v
    have h2 := hout_le v
    by_cases hne : (E.filter (fun e => e.2 = v)).Nonempty
    · have hne2 := hiff.mp hne
      have hp1 := Finset.card_pos.mpr hne
      have hp2 := Finset.card_pos.mpr hne2
      omega
    · have hne2 : ¬ (E.filter (fun e => e.1 = v)).Nonempty := fun h => hne (hiff.mpr h)
      rw [Finset.not_nonempty_iff_eq_empty] at hne hne2
      simp [hne, hne2]
  have hval : ∃ S_src : Finset (V × V), (∀ e, e ∈ S_src ↔ e ∈ E ∧ e.1 ∈ Src) ∧ S_src.card = j := by
    let f : Fin j → V × V := fun i => (P.src i, (P.walk i).getVert 1)
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ?_⟩, P.src_mem i⟩
        have := walkDirEdges_getVert (P.walk i) 0 (hwalk_pos i)
        simpa using this
      · rintro ⟨heE, heSrc⟩
        rw [Finset.mem_biUnion] at heE
        obtain ⟨i, _, hi⟩ := heE
        rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi
        obtain ⟨k, hk, h1, h2⟩ := hi
        have hk0 : k = 0 := by
          by_contra hpos
          exact P.internal_not_src i k (by omega) (by omega) (h1.symm ▸ heSrc)
        subst hk0
        refine ⟨i, Prod.ext ?_ h2⟩
        simpa using h1
    · rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ heq
        have hsrc : P.src i₁ = P.src i₂ := (Prod.mk.inj heq).1
        by_contra hne
        have h1 : P.src i₁ ∈ (P.walk i₁).support := SimpleGraph.Walk.start_mem_support _
        have h2 : P.src i₁ ∈ (P.walk i₂).support := by rw [hsrc]; exact SimpleGraph.Walk.start_mem_support _
        exact P.disjoint i₁ i₂ hne (P.src i₁) h1 h2
  exact ⟨hE_adj, hE_avoid, hE_no_tgt, hE_no_src, hin_le, hout_le, hsrc_in, htgt_out, hbal, hval⟩

/-- Given a valid flow `E` (whose edge endpoints lie in `used`) and a simple augmenting path `Q`
    from an unused `Src` vertex to an unused `Tgt` vertex, produce a valid flow of value `j + 1`. -/
private lemma augment_validFlow [DecidableEq V] {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    (hDisjST : Disjoint Src Tgt)
    {E : Finset (V × V)} {used : Finset V} {j : ℕ}
    (hE_valid : ValidFlow Γ Forb Src Tgt E j)
    (hE_used : ∀ e ∈ E, e.1 ∈ used ∧ e.2 ∈ used)
    {a b : V × Bool} {Q : List (V × Bool)}
    (haStart : a.2 = false ∧ a.1 ∈ Src ∧ a.1 ∉ Forb ∧ a.1 ∉ used)
    (hbEnd : b.2 = true ∧ b.1 ∈ Tgt ∧ b.1 ∉ Forb ∧ b.1 ∉ used)
    (hQw : IsResWalk Γ Forb Src Tgt E used Q)
    (hQh : Q.head? = some a) (hQl : Q.getLast? = some b) (hQnd : Q.Nodup) :
    ∃ E' : Finset (V × V), ValidFlow Γ Forb Src Tgt E' (j + 1) := by
  classical
  let s : V := a.1
  let t : V := b.1
  have ha_eq : a = (s, false) := Prod.ext rfl haStart.1
  have hb_eq : b = (t, true) := Prod.ext rfl hbEnd.1
  have hs_src : s ∈ Src := haStart.2.1
  have ht_tgt : t ∈ Tgt := hbEnd.2.1
  have harcs_nd : (listArcs Q).Nodup := listArcs_nodup hQnd
  let arcsFin : Finset ((V × Bool) × (V × Bool)) := (listArcs Q).toFinset
  let Add : Finset (V × V) :=
    (arcsFin.filter (fun p => p.1.2 = true ∧ p.2.2 = false ∧ p.1.1 ≠ p.2.1)).image
      (fun p => (p.1.1, p.2.1))
  let Rem : Finset (V × V) :=
    (arcsFin.filter (fun p => p.1.2 = false ∧ p.2.2 = true ∧ p.1.1 ≠ p.2.1)).image
      (fun p => (p.2.1, p.1.1))
  have hAdd_disj_E : Disjoint Add E := by
    rw [Finset.disjoint_left]
    intro e heA heE
    rw [Finset.mem_image] at heA
    obtain ⟨p, hp, rfl⟩ := heA
    rw [Finset.mem_filter] at hp
    have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp.1)
    rcases hres with h1 | h2 | h3 | h4
    · exact absurd h1.1 (by rw [hp.2.1]; decide)
    · exact hp.2.2.2 h2.2.2.1
    · exact h3.2.2.2.2.2.2.2 heE
    · exact absurd h4.1 (by rw [hp.2.1]; decide)
  have hRem_sub_E : Rem ⊆ E := by
    intro e heR
    rw [Finset.mem_image] at heR
    obtain ⟨p, hp, rfl⟩ := heR
    rw [Finset.mem_filter] at hp
    have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp.1)
    rcases hres with h1 | h2 | h3 | h4
    · exact absurd h1.2.2.1 hp.2.2.2
    · exact absurd h2.1 (by rw [hp.2.1]; decide)
    · exact absurd h3.1 (by rw [hp.2.1]; decide)
    · exact h4.2.2
  let E' : Finset (V × V) := (E \ Rem) ∪ Add
  have hAdd_props : ∀ e ∈ Add, Γ.Adj e.1 e.2 ∧ e.1 ∉ Forb ∧ e.2 ∉ Forb ∧ e.1 ∉ Tgt ∧ e.2 ∉ Src := by
    intro e heA
    rw [Finset.mem_image] at heA
    obtain ⟨p, hp, rfl⟩ := heA
    rw [Finset.mem_filter] at hp
    have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp.1)
    rcases hres with h1 | h2 | h3 | h4
    · exact absurd h1.1 (by rw [hp.2.1]; decide)
    · exact absurd h2.2.2.1 hp.2.2.2
    · exact ⟨h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1⟩
    · exact absurd h4.1 (by rw [hp.2.1]; decide)
  have hcard_list_fin : ∀ (pred : (V × Bool) × (V × Bool) → Prop) [DecidablePred pred],
      (arcsFin.filter pred).card = ((listArcs Q).filter (fun p => decide (pred p))).length := by
    intro pred _
    have hfilt_nd : ((listArcs Q).filter (fun p => decide (pred p))).Nodup := harcs_nd.filter _
    have heq : arcsFin.filter pred = ((listArcs Q).filter (fun p => decide (pred p))).toFinset := by
      ext p; simp [arcsFin]
    rw [heq, List.toFinset_card_of_nodup hfilt_nd]
  have hAdd_in : ∀ v, (Add.filter (fun e => e.2 = v)).card =
      (arcsFin.filter (fun p => p.2 = (v, false) ∧ p.1 ≠ (v, true))).card := by
    intro v
    have hEq : Add.filter (fun e => e.2 = v) =
        (arcsFin.filter (fun p => p.2 = (v, false) ∧ p.1 ≠ (v, true))).image (fun p => (p.1.1, p.2.1)) := by
      ext e
      simp only [Add, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, ⟨hp1, hp21, hp22, hpne⟩, rfl⟩, hv⟩
        refine ⟨p, ⟨hp1, Prod.ext hv hp22, fun hpeq => hpne ((congrArg Prod.fst hpeq).trans hv.symm)⟩, rfl⟩
      · rintro ⟨p, ⟨hp1, hp2eq, hp1ne⟩, rfl⟩
        have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp1)
        have hp22 : p.2.2 = false := congrArg Prod.snd hp2eq
        have hp21 : p.2.1 = v := congrArg Prod.fst hp2eq
        rcases hres with h1 | h2 | h3 | h4
        · exact absurd h1.2.1 (by rw [hp22]; decide)
        · exact absurd (Prod.ext (h2.2.2.1.trans hp21) h2.1) hp1ne
        · exact ⟨⟨p, ⟨hp1, h3.1, hp22, h3.2.2.1.ne⟩, rfl⟩, hp21⟩
        · exact absurd h4.2.1 (by rw [hp22]; decide)
    rw [hEq, Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hres₁ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₁.1)
    have hres₂ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₂.1)
    have hb₁ : p₁.1.2 = true := by
      have hp22 : p₁.2.2 = false := congrArg Prod.snd hp₁.2.1
      rcases hres₁ with h | h | h | h
      · exact absurd h.2.1 (by rw [hp22]; decide)
      · exact h.1
      · exact h.1
      · exact absurd h.2.1 (by rw [hp22]; decide)
    have hb₂ : p₂.1.2 = true := by
      have hp22 : p₂.2.2 = false := congrArg Prod.snd hp₂.2.1
      rcases hres₂ with h | h | h | h
      · exact absurd h.2.1 (by rw [hp22]; decide)
      · exact h.1
      · exact h.1
      · exact absurd h.2.1 (by rw [hp22]; decide)
    exact Prod.ext (Prod.ext (Prod.mk.inj heq).1 (by rw [hb₁, hb₂])) (by rw [hp₁.2.1, hp₂.2.1])
  have hRem_in : ∀ v, (Rem.filter (fun e => e.2 = v)).card =
      (arcsFin.filter (fun p => p.1 = (v, false) ∧ p.2 ≠ (v, true))).card := by
    intro v
    have hEq : Rem.filter (fun e => e.2 = v) =
        (arcsFin.filter (fun p => p.1 = (v, false) ∧ p.2 ≠ (v, true))).image (fun p => (p.2.1, p.1.1)) := by
      ext e
      simp only [Rem, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, ⟨hp1, hp12, hp22, hpne⟩, rfl⟩, hv⟩
        refine ⟨p, ⟨hp1, Prod.ext hv hp12, fun hpeq => hpne (hv.trans (congrArg Prod.fst hpeq).symm)⟩, rfl⟩
      · rintro ⟨p, ⟨hp1, hp1eq, hp2ne⟩, rfl⟩
        have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp1)
        have hp12 : p.1.2 = false := congrArg Prod.snd hp1eq
        have hp11 : p.1.1 = v := congrArg Prod.fst hp1eq
        rcases hres with h1 | h2 | h3 | h4
        · exact absurd (Prod.ext (h1.2.2.1.symm.trans hp11) h1.2.1) hp2ne
        · exact absurd h2.1 (by rw [hp12]; decide)
        · exact absurd h3.1 (by rw [hp12]; decide)
        · exact ⟨⟨p, ⟨hp1, hp12, h4.2.1, (hE_valid.adj _ h4.2.2).ne.symm⟩, rfl⟩, hp11⟩
    rw [hEq, Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hres₁ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₁.1)
    have hres₂ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₂.1)
    have hb₁ : p₁.2.2 = true := by
      have hp12 : p₁.1.2 = false := congrArg Prod.snd hp₁.2.1
      rcases hres₁ with h | h | h | h
      · exact h.2.1
      · exact absurd h.1 (by rw [hp12]; decide)
      · exact absurd h.1 (by rw [hp12]; decide)
      · exact h.2.1
    have hb₂ : p₂.2.2 = true := by
      have hp12 : p₂.1.2 = false := congrArg Prod.snd hp₂.2.1
      rcases hres₂ with h | h | h | h
      · exact h.2.1
      · exact absurd h.1 (by rw [hp12]; decide)
      · exact absurd h.1 (by rw [hp12]; decide)
      · exact h.2.1
    exact Prod.ext (by rw [hp₁.2.1, hp₂.2.1]) (Prod.ext (Prod.mk.inj heq).1 (by rw [hb₁, hb₂]))
  have hAdd_out : ∀ v, (Add.filter (fun e => e.1 = v)).card =
      (arcsFin.filter (fun p => p.1 = (v, true) ∧ p.2 ≠ (v, false))).card := by
    intro v
    have hEq : Add.filter (fun e => e.1 = v) =
        (arcsFin.filter (fun p => p.1 = (v, true) ∧ p.2 ≠ (v, false))).image (fun p => (p.1.1, p.2.1)) := by
      ext e
      simp only [Add, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, ⟨hp1, hp12, hp22, hpne⟩, rfl⟩, hv⟩
        refine ⟨p, ⟨hp1, Prod.ext hv hp12, fun hpeq => hpne (hv.trans (congrArg Prod.fst hpeq).symm)⟩, rfl⟩
      · rintro ⟨p, ⟨hp1, hp1eq, hp2ne⟩, rfl⟩
        have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp1)
        have hp12 : p.1.2 = true := congrArg Prod.snd hp1eq
        have hp11 : p.1.1 = v := congrArg Prod.fst hp1eq
        rcases hres with h1 | h2 | h3 | h4
        · exact absurd h1.1 (by rw [hp12]; decide)
        · exact absurd (Prod.ext (h2.2.2.1.symm.trans hp11) h2.2.1) hp2ne
        · exact ⟨⟨p, ⟨hp1, hp12, h3.2.1, h3.2.2.1.ne⟩, rfl⟩, hp11⟩
        · exact absurd h4.1 (by rw [hp12]; decide)
    rw [hEq, Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hres₁ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₁.1)
    have hres₂ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₂.1)
    have hb₁ : p₁.2.2 = false := by
      have hp12 : p₁.1.2 = true := congrArg Prod.snd hp₁.2.1
      rcases hres₁ with h | h | h | h
      · exact absurd h.1 (by rw [hp12]; decide)
      · exact h.2.1
      · exact h.2.1
      · exact absurd h.1 (by rw [hp12]; decide)
    have hb₂ : p₂.2.2 = false := by
      have hp12 : p₂.1.2 = true := congrArg Prod.snd hp₂.2.1
      rcases hres₂ with h | h | h | h
      · exact absurd h.1 (by rw [hp12]; decide)
      · exact h.2.1
      · exact h.2.1
      · exact absurd h.1 (by rw [hp12]; decide)
    exact Prod.ext (by rw [hp₁.2.1, hp₂.2.1]) (Prod.ext (Prod.mk.inj heq).2 (by rw [hb₁, hb₂]))
  have hRem_out : ∀ v, (Rem.filter (fun e => e.1 = v)).card =
      (arcsFin.filter (fun p => p.2 = (v, true) ∧ p.1 ≠ (v, false))).card := by
    intro v
    have hEq : Rem.filter (fun e => e.1 = v) =
        (arcsFin.filter (fun p => p.2 = (v, true) ∧ p.1 ≠ (v, false))).image (fun p => (p.2.1, p.1.1)) := by
      ext e
      simp only [Rem, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, ⟨hp1, hp12, hp22, hpne⟩, rfl⟩, hv⟩
        refine ⟨p, ⟨hp1, Prod.ext hv hp22, fun hpeq => hpne (by rw [hpeq, hv])⟩, rfl⟩
      · rintro ⟨p, ⟨hp1, hp2eq, hp1ne⟩, rfl⟩
        have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp1)
        have hp22 : p.2.2 = true := congrArg Prod.snd hp2eq
        have hp21 : p.2.1 = v := congrArg Prod.fst hp2eq
        rcases hres with h1 | h2 | h3 | h4
        · exact absurd (Prod.ext (h1.2.2.1.trans hp21) h1.1) hp1ne
        · exact absurd h2.2.1 (by rw [hp22]; decide)
        · exact absurd h3.2.1 (by rw [hp22]; decide)
        · exact ⟨⟨p, ⟨hp1, h4.1, hp22, (hE_valid.adj _ h4.2.2).ne.symm⟩, rfl⟩, hp21⟩
    rw [hEq, Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hres₁ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₁.1)
    have hres₂ := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hp₂.1)
    have hb₁ : p₁.1.2 = false := by
      have hp22 : p₁.2.2 = true := congrArg Prod.snd hp₁.2.1
      rcases hres₁ with h | h | h | h
      · exact h.1
      · exact absurd h.2.1 (by rw [hp22]; decide)
      · exact absurd h.2.1 (by rw [hp22]; decide)
      · exact h.1
    have hb₂ : p₂.1.2 = false := by
      have hp22 : p₂.2.2 = true := congrArg Prod.snd hp₂.2.1
      rcases hres₂ with h | h | h | h
      · exact h.1
      · exact absurd h.2.1 (by rw [hp22]; decide)
      · exact absurd h.2.1 (by rw [hp22]; decide)
      · exact h.1
    exact Prod.ext (Prod.ext (Prod.mk.inj heq).2 (by rw [hb₁, hb₂])) (by rw [hp₁.2.1, hp₂.2.1])
  have hdeg_change : ∀ (P_e : V × V → Prop) [DecidablePred P_e],
      ((E'.filter P_e).card : ℤ) - ((E.filter P_e).card : ℤ) =
      ((Add.filter P_e).card : ℤ) - ((Rem.filter P_e).card : ℤ) := by
    intro P_e _
    have hdisj : Disjoint ((E \ Rem).filter P_e) (Add.filter P_e) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.mp hAdd_disj_E (Finset.mem_filter.mp he2).1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).1
    have h1 : E'.filter P_e = (E \ Rem).filter P_e ∪ Add.filter P_e := by
      ext e
      simp only [E', Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h, hp⟩ => h.elim (fun h1 => Or.inl ⟨h1, hp⟩) (fun h2 => Or.inr ⟨h2, hp⟩),
        fun h => h.elim (fun ⟨h1, hp⟩ => ⟨Or.inl h1, hp⟩) (fun ⟨h2, hp⟩ => ⟨Or.inr h2, hp⟩)⟩
    have h2 : (E \ Rem).filter P_e = E.filter P_e \ Rem.filter P_e := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨he, hnr⟩, hp⟩ => ⟨⟨he, hp⟩, fun ⟨hr, _⟩ => hnr hr⟩,
        fun ⟨⟨he, hp⟩, hnr⟩ => ⟨⟨he, fun hr => hnr ⟨hr, hp⟩⟩, hp⟩⟩
    have hsub : Rem.filter P_e ⊆ E.filter P_e := Finset.filter_subset_filter _ hRem_sub_E
    rw [h1, Finset.card_union_of_disjoint hdisj, h2, Finset.card_sdiff_of_subset hsub]
    have hle := Finset.card_le_card hsub
    omega
  let fwdInt (v : V) : ℤ := if ((v, false), (v, true)) ∈ arcsFin then 1 else 0
  let bwdInt (v : V) : ℤ := if ((v, true), (v, false)) ∈ arcsFin then 1 else 0
  have hfwd_nused : ∀ v, fwdInt v = 1 → v ∉ used := by
    intro v hv
    have hmem : ((v, false), (v, true)) ∈ arcsFin := by
      dsimp only [fwdInt] at hv; split_ifs at hv with h; exact h; omega
    have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hmem)
    rcases hres with h1 | h2 | h3 | h4
    · exact h1.2.2.2.2
    · simp at h2
    · simp at h3
    · exact absurd rfl (hE_valid.adj _ h4.2.2).ne
  have hbwd_used : ∀ v, bwdInt v = 1 → v ∈ used := by
    intro v hv
    have hmem : ((v, true), (v, false)) ∈ arcsFin := by
      dsimp only [bwdInt] at hv; split_ifs at hv with h; exact h; omega
    have hres := listArcs_mem_resAdj hQw (List.mem_toFinset.mp hmem)
    rcases hres with h1 | h2 | h3 | h4
    · simp at h1
    · exact h2.2.2.2
    · exact absurd rfl h3.2.2.1.ne
    · simp at h4
  have hsplit_card : ∀ (S0 : Finset ((V × Bool) × (V × Bool))) (p0 : (V × Bool) × (V × Bool)),
      (S0.card : ℤ) = ((S0.filter (fun p => p ≠ p0)).card : ℤ) + (if p0 ∈ S0 then 1 else 0) := by
    intro S0 p0
    by_cases hp0 : p0 ∈ S0
    · rw [if_pos hp0]
      have hEq : S0.filter (fun p => p ≠ p0) = S0.erase p0 := by
        ext p; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
      rw [hEq, Finset.card_erase_of_mem hp0]
      have hpos : 0 < S0.card := Finset.card_pos.mpr ⟨p0, hp0⟩
      omega
    · rw [if_neg hp0]
      have hEq : S0.filter (fun p => p ≠ p0) = S0 := by
        rw [Finset.filter_eq_self]; intro p hp hne; exact hp0 (hne ▸ hp)
      rw [hEq]; omega
  have hdelta_in : ∀ v,
      ((E'.filter (fun e => e.2 = v)).card : ℤ) - ((E.filter (fun e => e.2 = v)).card : ℤ) =
      fwdInt v - bwdInt v - (if v = s then 1 else 0) := by
    intro v
    rw [hdeg_change, hAdd_in, hRem_in]
    have hbal := listArcs_balance Q a b (v, false) hQh hQl
    have hout_eq : ((listArcs Q).filter (fun p => decide (p.1 = (v, false)))).length =
        (arcsFin.filter (fun p => p.1 = (v, false))).card := (hcard_list_fin _).symm
    have hin_eq : ((listArcs Q).filter (fun p => decide (p.2 = (v, false)))).length =
        (arcsFin.filter (fun p => p.2 = (v, false))).card := (hcard_list_fin _).symm
    have h1 := hsplit_card (arcsFin.filter (fun p => p.1 = (v, false))) ((v, false), (v, true))
    have h2 := hsplit_card (arcsFin.filter (fun p => p.2 = (v, false))) ((v, true), (v, false))
    have h1f : (arcsFin.filter (fun p => p.1 = (v, false))).filter (fun p => p ≠ ((v, false), (v, true))) =
        arcsFin.filter (fun p => p.1 = (v, false) ∧ p.2 ≠ (v, true)) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ha, h1⟩, hne⟩ => ⟨ha, h1, fun h2 => hne (Prod.ext h1 h2)⟩,
        fun ⟨ha, h1, h2⟩ => ⟨⟨ha, h1⟩, fun heq => h2 (Prod.mk.inj heq).2⟩⟩
    have h2f : (arcsFin.filter (fun p => p.2 = (v, false))).filter (fun p => p ≠ ((v, true), (v, false))) =
        arcsFin.filter (fun p => p.2 = (v, false) ∧ p.1 ≠ (v, true)) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ha, h2⟩, hne⟩ => ⟨ha, h2, fun h1 => hne (Prod.ext h1 h2)⟩,
        fun ⟨ha, h2, h1⟩ => ⟨⟨ha, h2⟩, fun heq => h1 (Prod.mk.inj heq).1⟩⟩
    rw [h1f] at h1; rw [h2f] at h2
    have h1m : ((v, false), (v, true)) ∈ arcsFin.filter (fun p => p.1 = (v, false)) ↔
        ((v, false), (v, true)) ∈ arcsFin := by simp
    have h2m : ((v, true), (v, false)) ∈ arcsFin.filter (fun p => p.2 = (v, false)) ↔
        ((v, true), (v, false)) ∈ arcsFin := by simp
    simp only [h1m] at h1; simp only [h2m] at h2
    have hne_b : (v, false) ≠ b := by rw [hb_eq]; simp
    have heq_a : ((v, false) = a) ↔ (v = s) := by rw [ha_eq]; simp
    simp only [hne_b, ↓reduceIte, heq_a] at hbal
    dsimp only [fwdInt, bwdInt]
    omega
  have hdelta_out : ∀ v,
      ((E'.filter (fun e => e.1 = v)).card : ℤ) - ((E.filter (fun e => e.1 = v)).card : ℤ) =
      fwdInt v - bwdInt v - (if v = t then 1 else 0) := by
    intro v
    rw [hdeg_change, hAdd_out, hRem_out]
    have hbal := listArcs_balance Q a b (v, true) hQh hQl
    have hout_eq : ((listArcs Q).filter (fun p => decide (p.1 = (v, true)))).length =
        (arcsFin.filter (fun p => p.1 = (v, true))).card := (hcard_list_fin _).symm
    have hin_eq : ((listArcs Q).filter (fun p => decide (p.2 = (v, true)))).length =
        (arcsFin.filter (fun p => p.2 = (v, true))).card := (hcard_list_fin _).symm
    have h1 := hsplit_card (arcsFin.filter (fun p => p.1 = (v, true))) ((v, true), (v, false))
    have h2 := hsplit_card (arcsFin.filter (fun p => p.2 = (v, true))) ((v, false), (v, true))
    have h1f : (arcsFin.filter (fun p => p.1 = (v, true))).filter (fun p => p ≠ ((v, true), (v, false))) =
        arcsFin.filter (fun p => p.1 = (v, true) ∧ p.2 ≠ (v, false)) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ha, h1⟩, hne⟩ => ⟨ha, h1, fun h2 => hne (Prod.ext h1 h2)⟩,
        fun ⟨ha, h1, h2⟩ => ⟨⟨ha, h1⟩, fun heq => h2 (Prod.mk.inj heq).2⟩⟩
    have h2f : (arcsFin.filter (fun p => p.2 = (v, true))).filter (fun p => p ≠ ((v, false), (v, true))) =
        arcsFin.filter (fun p => p.2 = (v, true) ∧ p.1 ≠ (v, false)) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ha, h2⟩, hne⟩ => ⟨ha, h2, fun h1 => hne (Prod.ext h1 h2)⟩,
        fun ⟨ha, h2, h1⟩ => ⟨⟨ha, h2⟩, fun heq => h1 (Prod.mk.inj heq).1⟩⟩
    rw [h1f] at h1; rw [h2f] at h2
    have h1m : ((v, true), (v, false)) ∈ arcsFin.filter (fun p => p.1 = (v, true)) ↔
        ((v, true), (v, false)) ∈ arcsFin := by simp
    have h2m : ((v, false), (v, true)) ∈ arcsFin.filter (fun p => p.2 = (v, true)) ↔
        ((v, false), (v, true)) ∈ arcsFin := by simp
    simp only [h1m] at h1; simp only [h2m] at h2
    have hne_a : (v, true) ≠ a := by rw [ha_eq]; simp
    have heq_b : ((v, true) = b) ↔ (v = t) := by rw [hb_eq]; simp
    simp only [hne_a, ↓reduceIte, heq_b] at hbal
    dsimp only [fwdInt, bwdInt]
    omega
  have hE'_no_tgt : ∀ e ∈ E', e.1 ∉ Tgt := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hE_valid.no_leave_tgt e (Finset.mem_sdiff.mp he).1
    · exact (hAdd_props e he).2.2.2.1
  have hE'_no_src : ∀ e ∈ E', e.2 ∉ Src := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hE_valid.no_enter_src e (Finset.mem_sdiff.mp he).1
    · exact (hAdd_props e he).2.2.2.2
  have hE'_src_in : ∀ v ∈ Src, (E'.filter (fun e => e.2 = v)).card = 0 := by
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h2; exact hE'_no_src e he (h2 ▸ hv)
  have hE'_tgt_out : ∀ v ∈ Tgt, (E'.filter (fun e => e.1 = v)).card = 0 := by
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h1; exact hE'_no_tgt e he (h1 ▸ hv)
  have hnot_both : ∀ v, ¬ (fwdInt v = 1 ∧ bwdInt v = 1) :=
    fun v ⟨h1, h2⟩ => hfwd_nused v h1 (hbwd_used v h2)
  have hbound_int : ∀ v, (fwdInt v = 0 ∨ fwdInt v = 1) ∧ (bwdInt v = 0 ∨ bwdInt v = 1) := by
    intro v; dsimp only [fwdInt, bwdInt]; split_ifs <;> simp
  have hnused_deg0 : ∀ v, v ∉ used →
      (E.filter (fun e => e.2 = v)).card = 0 ∧ (E.filter (fun e => e.1 = v)).card = 0 := by
    intro v hv
    refine ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he h2 => hv (h2 ▸ (hE_used e he).2)),
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he h1 => hv (h1 ▸ (hE_used e he).1))⟩
  refine ⟨E', ?_, ?_, hE'_no_tgt, hE'_no_src, ?_, ?_, hE'_src_in, hE'_tgt_out, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hE_valid.adj e (Finset.mem_sdiff.mp he).1
    · exact (hAdd_props e he).1
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hE_valid.avoid e (Finset.mem_sdiff.mp he).1
    · exact ⟨(hAdd_props e he).2.1, (hAdd_props e he).2.2.1⟩
  · intro v
    have hdi := hdelta_in v
    have hle := hE_valid.in_le v
    have hb := hbound_int v
    have hnb := hnot_both v
    by_cases hf : fwdInt v = 1
    · have h0 := (hnused_deg0 v (hfwd_nused v hf)).1
      omega
    · omega
  · intro v
    have hdo := hdelta_out v
    have hle := hE_valid.out_le v
    have hb := hbound_int v
    have hnb := hnot_both v
    by_cases hf : fwdInt v = 1
    · have h0 := (hnused_deg0 v (hfwd_nused v hf)).2
      omega
    · omega
  · intro v hns hnt
    have hdi := hdelta_in v
    have hdo := hdelta_out v
    have hbal := hE_valid.balanced v hns hnt
    have hvs : v ≠ s := fun h => hns (h ▸ hs_src)
    have hvt : v ≠ t := fun h => hnt (h ▸ ht_tgt)
    simp only [hvs, hvt, ↓reduceIte] at hdi hdo
    omega
  · obtain ⟨S_old, hS_old_mem, hS_old_card⟩ := hE_valid.flow_val
    refine ⟨E'.filter (fun e => e.1 ∈ Src), fun e => by simp, ?_⟩
    have hout_src : ∀ v ∈ Src,
        (E'.filter (fun e => e.1 = v)).card =
        (E.filter (fun e => e.1 = v)).card + (if v = s then 1 else 0) := by
      intro v hv
      have hdi := hdelta_in v
      have hdo := hdelta_out v
      have hi1 := hE_valid.src_in_zero v hv
      have hi2 := hE'_src_in v hv
      have hvt : v ≠ t := fun h => Set.disjoint_left.mp hDisjST hv (h ▸ ht_tgt)
      simp only [hvt, ↓reduceIte] at hdo
      by_cases hvs : v = s
      · subst hvs
        simp only [↓reduceIte] at hdi ⊢
        omega
      · simp only [hvs, ↓reduceIte] at hdi ⊢
        omega
    let Sfin : Finset V := ((E ∪ E').image Prod.fst ∪ {s}).filter (fun v => v ∈ Src)
    have hsum_eq : ∀ (F0 : Finset (V × V)), F0 ⊆ E ∪ E' →
        (F0.filter (fun e => e.1 ∈ Src)).card = ∑ v ∈ Sfin, (F0.filter (fun e => e.1 = v)).card := by
      intro F0 hF0
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_biUnion, Sfin, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨he, hes⟩
          exact ⟨e.1, ⟨Or.inl ⟨e, Finset.mem_union.mp (hF0 he), rfl⟩, hes⟩, he, rfl⟩
        · rintro ⟨v, ⟨_, hvs⟩, he, rfl⟩
          exact ⟨he, hvs⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    have hs_mem : s ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self s), hs_src⟩
    have hE_src_eq : E.filter (fun e => e.1 ∈ Src) = S_old := by
      ext e; simp [hS_old_mem]
    rw [hsum_eq E' Finset.subset_union_right, ← hS_old_card, ← hE_src_eq, hsum_eq E Finset.subset_union_left]
    calc ∑ v ∈ Sfin, (E'.filter (fun e => e.1 = v)).card
        = ∑ v ∈ Sfin, ((E.filter (fun e => e.1 = v)).card + (if v = s then 1 else 0)) :=
          Finset.sum_congr rfl fun v hv => hout_src v (Finset.mem_filter.mp hv).2
      _ = (∑ v ∈ Sfin, (E.filter (fun e => e.1 = v)).card) + ∑ v ∈ Sfin, (if v = s then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ v ∈ Sfin, (E.filter (fun e => e.1 = v)).card) + 1 := by
          rw [Finset.sum_ite_eq' Sfin s, if_pos hs_mem]

/-- When no augmenting path exists for `P`, extract a vertex cut `F` of size `≤ j` avoiding `Forb`. -/
private lemma no_augment_gives_cut [DecidableEq V] {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    {j : ℕ} (P : DisjointPaths Γ Forb Src Tgt j)
    (hno_aug :
      let E : Finset (V × V) := Finset.univ.biUnion (fun i : Fin j => (walkDirEdges (P.walk i)).toFinset)
      let used : Finset V := Finset.univ.biUnion (fun i : Fin j => (P.walk i).support.toFinset)
      ¬ ∃ a b : V × Bool, (a.2 = false ∧ a.1 ∈ Src ∧ a.1 ∉ Forb ∧ a.1 ∉ used) ∧
        (b.2 = true ∧ b.1 ∈ Tgt ∧ b.1 ∉ Forb ∧ b.1 ∉ used) ∧
        ∃ Q : List (V × Bool), IsResWalk Γ Forb Src Tgt E used Q ∧
          Q.head? = some a ∧ Q.getLast? = some b) :
    ∃ F : Finset V, F.card ≤ j ∧ (∀ v ∈ F, v ∉ Forb) ∧
      ∀ a ∈ Src, ∀ b ∈ Tgt, ∀ w : Γ.Walk a b, (∀ z ∈ w.support, z ∉ Forb) →
        ∃ z ∈ w.support, z ∈ F := by
  classical
  let E : Finset (V × V) := Finset.univ.biUnion (fun i : Fin j => (walkDirEdges (P.walk i)).toFinset)
  let used : Finset V := Finset.univ.biUnion (fun i : Fin j => (P.walk i).support.toFinset)
  let Start : Set (V × Bool) := {a | a.2 = false ∧ a.1 ∈ Src ∧ a.1 ∉ Forb ∧ a.1 ∉ used}
  let End : Set (V × Bool) := {b | b.2 = true ∧ b.1 ∈ Tgt ∧ b.1 ∉ Forb ∧ b.1 ∉ used}
  let Reach : Set (V × Bool) :=
    {x | ∃ a ∈ Start, ∃ Q : List (V × Bool),
      IsResWalk Γ Forb Src Tgt E used Q ∧ Q.head? = some a ∧ Q.getLast? = some x}
  have hno_end : ∀ b ∈ End, b ∉ Reach := by
    rintro b hb ⟨a, ha, Q, hQw, hQh, hQl⟩
    exact hno_aug ⟨a, b, ha, hb, Q, hQw, hQh, hQl⟩
  have hreach_step : ∀ {x y : V × Bool}, x ∈ Reach → ResAdj Γ Forb Src Tgt E used x y → y ∈ Reach := by
    intro x y ⟨a, haStart, Q, hQw, hQh, hQl⟩ hxy
    refine ⟨a, haStart, Q ++ [y], ?_, ?_, ?_⟩
    · clear hQh haStart
      induction Q with
      | nil => exact False.elim hQw
      | cons u rest ih =>
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hQl
          subst hQl
          exact ⟨hxy, trivial⟩
        | cons v rest' =>
          have hQl' : (v :: rest').getLast? = some x := by simpa [List.getLast?_cons_cons] using hQl
          exact ⟨hQw.1, ih hQw.2 hQl'⟩
    · cases Q with
      | nil => exact False.elim hQw
      | cons u rest => simpa using hQh
    · exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  let splitNode (i : Fin j) (m : ℕ) : V × Bool :=
    ((P.walk i).getVert (m / 2), decide (m % 2 = 1))
  have hsplit_bwd : ∀ (i : Fin j) (m : ℕ), m + 1 < 2 * ((P.walk i).length + 1) →
      ResAdj Γ Forb Src Tgt E used (splitNode i (m + 1)) (splitNode i m) := by
    intro i m hm
    by_cases hpar : m % 2 = 0
    · have hdiv : (m + 1) / 2 = m / 2 := by omega
      have hmod1 : (m + 1) % 2 = 1 := by omega
      right; left
      refine ⟨by simp [splitNode, hmod1], by simp [splitNode, hpar], by simp [splitNode, hdiv], ?_⟩
      simp only [splitNode, hdiv]
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support _ _)⟩
    · have hmod : m % 2 = 1 := by omega
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      have hmod1 : (m + 1) % 2 = 0 := by omega
      have hk_lt : m / 2 < (P.walk i).length := by omega
      right; right; right
      refine ⟨by simp [splitNode, hmod1], by simp [splitNode, hmod], ?_⟩
      simp only [splitNode, hdiv]
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (walkDirEdges_getVert (P.walk i) (m / 2) hk_lt)⟩
  have hsplit_down : ∀ (i : Fin j) (m₁ m₂ : ℕ),
      m₁ ≤ m₂ → m₂ < 2 * ((P.walk i).length + 1) →
      splitNode i m₂ ∈ Reach → splitNode i m₁ ∈ Reach := by
    intro i m₁ m₂ hle hlt hr
    induction hle with
    | refl => exact hr
    | @step m hle ih =>
      exact ih (by omega) (hreach_step hr (hsplit_bwd i m hlt))
  let tVal (i : Fin j) : ℕ :=
    ((Finset.range (2 * ((P.walk i).length + 1))).filter (fun m => splitNode i m ∈ Reach)).card
  have htVal_iff : ∀ (i : Fin j) (m : ℕ), m < 2 * ((P.walk i).length + 1) →
      (splitNode i m ∈ Reach ↔ m < tVal i) := by
    intro i m hm
    let N := 2 * ((P.walk i).length + 1)
    let S_i := (Finset.range N).filter (fun r => splitNode i r ∈ Reach)
    have hdown : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ∈ S_i → r₁ ∈ S_i := by
      intro r₁ r₂ hle hr₂
      rw [Finset.mem_filter, Finset.mem_range] at hr₂ ⊢
      exact ⟨by omega, hsplit_down i r₁ r₂ hle hr₂.1 hr₂.2⟩
    have hprefix : S_i = Finset.range S_i.card := by
      by_contra hne
      have hex : ∃ r ∈ S_i, S_i.card ≤ r := by
        by_contra hall
        push Not at hall
        have hsub : S_i ⊆ Finset.range S_i.card := fun r hr => Finset.mem_range.mpr (hall r hr)
        exact hne (Finset.eq_of_subset_of_card_le hsub (by simp))
      obtain ⟨r, hr, hge⟩ := hex
      have hsub : Finset.range (r + 1) ⊆ S_i := fun x hx =>
        hdown x r (by rw [Finset.mem_range] at hx; omega) hr
      have hcard_ge := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcard_ge
      omega
    have hmem : m ∈ S_i ↔ m < tVal i := by
      change m ∈ S_i ↔ m < S_i.card
      nth_rw 1 [hprefix]
      exact Finset.mem_range
    rw [← hmem]
    simp [S_i, N, hm]
  let cutVert (i : Fin j) : V := (P.walk i).getVert ((tVal i - 1) / 2)
  let F : Finset V := Finset.univ.image cutVert
  refine ⟨F, ?_, ?_, ?_⟩
  · calc F.card ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_image_le
      _ = j := by simp
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact P.avoid_forb i _ (SimpleGraph.Walk.getVert_mem_support _ _)
  · intro a ha b hb w hw_avoid
    by_contra hnoF
    push Not at hnoF
    have hdrop : ∀ {x y : V} (p : Γ.Walk x y) (k : ℕ), k ≤ p.length →
        ∃ p' : Γ.Walk (p.getVert k) y, p'.length = p.length - k ∧
          ∀ z ∈ p'.support, z ∈ p.support := by
      intro x y p
      induction p with
      | nil =>
        intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact ⟨.nil, rfl, fun _ h => h⟩
      | @cons u v z h rest ih =>
        intro k hk
        cases k with
        | zero => exact ⟨.cons h rest, rfl, fun _ hz => hz⟩
        | succ k =>
          obtain ⟨p', hlen, hsub⟩ := ih k (by simpa using hk)
          exact ⟨p', by simp [hlen], fun x hx => List.mem_cons_of_mem _ (hsub x hx)⟩
    have htake : ∀ {x y : V} (p : Γ.Walk x y) (k : ℕ), k ≤ p.length →
        ∃ p' : Γ.Walk x (p.getVert k), p'.length = k ∧
          ∀ z ∈ p'.support, z ∈ p.support := by
      intro x y p
      induction p with
      | nil =>
        intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact ⟨.nil, rfl, fun _ h => h⟩
      | @cons u v z h rest ih =>
        intro k hk
        cases k with
        | zero =>
          refine ⟨.nil, rfl, fun x hx => ?_⟩
          dsimp only [SimpleGraph.Walk.support] at hx ⊢
          rcases List.mem_singleton.mp hx with rfl
          exact List.mem_cons_self ..
        | succ k =>
          obtain ⟨p', hlen, hsub⟩ := ih k (by simpa using hk)
          refine ⟨.cons h p', by simp [hlen], fun x hx => ?_⟩
          dsimp only [SimpleGraph.Walk.support] at hx ⊢
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hsub x hx)
    have hmin : ∃ (a' b' : V) (w' : Γ.Walk a' b'),
        a' ∈ Src ∧ b' ∈ Tgt ∧
        (∀ z ∈ w'.support, z ∉ Forb ∧ z ∉ F) ∧
        (∀ k, 0 < k → k ≤ w'.length → w'.getVert k ∉ Src) ∧
        (∀ k, k < w'.length → w'.getVert k ∉ Tgt) := by
      have hlen_ex : ∃ n, ∃ (a' b' : V) (w' : Γ.Walk a' b'),
          w'.length = n ∧ a' ∈ Src ∧ b' ∈ Tgt ∧ (∀ z ∈ w'.support, z ∉ Forb ∧ z ∉ F) :=
        ⟨w.length, a, b, w, rfl, ha, hb, fun z hz => ⟨hw_avoid z hz, hnoF z hz⟩⟩
      let n0 := Nat.find hlen_ex
      obtain ⟨a', b', w', hw'len, ha', hb', hw'ok⟩ := Nat.find_spec hlen_ex
      refine ⟨a', b', w', ha', hb', hw'ok, ?_, ?_⟩
      · intro k hk_pos hk_le hk_src
        obtain ⟨w_suf, hsuf_len, hsuf_sub⟩ := hdrop w' k hk_le
        have hsuf_lt : w_suf.length < n0 := by omega
        exact Nat.find_min hlen_ex hsuf_lt ⟨w'.getVert k, b', w_suf, rfl, hk_src, hb',
          fun z hz => hw'ok z (hsuf_sub z hz)⟩
      · intro k hk_lt hk_tgt
        obtain ⟨w_pre, hpre_len, hpre_sub⟩ := htake w' k (by omega)
        have hpre_lt : w_pre.length < n0 := by omega
        exact Nat.find_min hlen_ex hpre_lt ⟨a', w'.getVert k, w_pre, rfl, ha', hk_tgt,
          fun z hz => hw'ok z (hpre_sub z hz)⟩
    obtain ⟨a', b', w', ha', hb', hw'ok, hw'_nsrc, hw'_ntgt⟩ := hmin
    have htVal_le : ∀ i : Fin j, tVal i ≤ 2 * ((P.walk i).length + 1) := by
      intro i
      calc tVal i ≤ (Finset.range (2 * ((P.walk i).length + 1))).card := Finset.card_filter_le _ _
        _ = 2 * ((P.walk i).length + 1) := Finset.card_range _
    have hcut_ne : ∀ (i : Fin j) (k : ℕ), k ≤ (P.walk i).length →
        (P.walk i).getVert k ∉ F → k ≠ (tVal i - 1) / 2 := by
      intro i k hk hnotF heq
      apply hnotF
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [cutVert, heq]⟩
    have hpath_in_to_out : ∀ (i : Fin j) (k : ℕ), k ≤ (P.walk i).length →
        (P.walk i).getVert k ∉ F →
        ((P.walk i).getVert k, false) ∈ Reach → ((P.walk i).getVert k, true) ∈ Reach := by
      intro i k hk hnotF hin
      have hne := hcut_ne i k hk hnotF
      have h2k : 2 * k < tVal i := (htVal_iff i (2 * k) (by omega)).mp (by simpa [splitNode] using hin)
      have h2k1 : 2 * k + 1 < tVal i := by omega
      simpa [splitNode, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega] using
        (htVal_iff i (2 * k + 1) (by omega)).mpr h2k1
    have hreach_true : ∀ k ≤ w'.length, (w'.getVert k, true) ∈ Reach := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [SimpleGraph.Walk.getVert_zero]
        have ha'ok := hw'ok a' (SimpleGraph.Walk.start_mem_support w')
        by_cases ha_used : a' ∈ used
        · rw [Finset.mem_biUnion] at ha_used
          obtain ⟨i, _, hi⟩ := ha_used
          obtain ⟨r, hr_le, hra⟩ := mem_support_iff_getVert_gen (P.walk i) a' (List.mem_toFinset.mp hi)
          have hr0 : r = 0 := by
            by_contra hpos
            exact P.internal_not_src i r (by omega) hr_le (hra.symm ▸ ha')
          subst hr0
          rw [← hra]
          have hne := hcut_ne i 0 (Nat.zero_le _) (hra.symm ▸ ha'ok.2)
          have ht3 : 1 < tVal i := by omega
          simpa [splitNode] using (htVal_iff i 1 (by omega)).mpr ht3
        · have ha_start : (a', false) ∈ Reach :=
            ⟨(a', false), ⟨rfl, ha', ha'ok.1, ha_used⟩, [(a', false)], trivial, rfl, rfl⟩
          exact hreach_step ha_start (Or.inl ⟨rfl, rfl, rfl, ha'ok.1, ha_used⟩)
      | succ k ih =>
        intro hk_le
        have hprev_true : (w'.getVert k, true) ∈ Reach := ih (by omega)
        let u := w'.getVert k
        let v := w'.getVert (k + 1)
        have huv_adj : Γ.Adj u v := SimpleGraph.Walk.adj_getVert_succ w' (by omega)
        have hu_ok := hw'ok u (SimpleGraph.Walk.getVert_mem_support w' k)
        have hv_ok := hw'ok v (SimpleGraph.Walk.getVert_mem_support w' (k + 1))
        have hv_in : (v, false) ∈ Reach := by
          by_cases huv_E : (u, v) ∈ E
          · rw [Finset.mem_biUnion] at huv_E
            obtain ⟨i, _, hi⟩ := huv_E
            rw [List.mem_toFinset, walkDirEdges_mem_iff_getVert] at hi
            obtain ⟨r, hr_lt, hru, hrv⟩ := hi
            have hne := hcut_ne i r (by omega) (hru.symm ▸ hu_ok.2)
            have h2r1 : 2 * r + 1 < tVal i :=
              (htVal_iff i (2 * r + 1) (by omega)).mp
                (by simpa [splitNode, show (2 * r + 1) / 2 = r by omega,
                  show (2 * r + 1) % 2 = 1 by omega, hru] using hprev_true)
            have h2r2 : 2 * (r + 1) < tVal i := by omega
            have := (htVal_iff i (2 * (r + 1)) (by omega)).mpr h2r2
            simpa [splitNode, hrv] using this
          · exact hreach_step hprev_true (Or.inr (Or.inr (Or.inl
              ⟨rfl, rfl, huv_adj, hu_ok.1, hv_ok.1, hw'_ntgt k (by omega),
                hw'_nsrc (k + 1) (Nat.succ_pos _) hk_le, huv_E⟩)))
        by_cases hv_used : v ∈ used
        · rw [Finset.mem_biUnion] at hv_used
          obtain ⟨i, _, hi⟩ := hv_used
          obtain ⟨r, hr_le, hrv⟩ := mem_support_iff_getVert_gen (P.walk i) v (List.mem_toFinset.mp hi)
          change (v, true) ∈ Reach
          rw [← hrv] at hv_in ⊢
          exact hpath_in_to_out i r hr_le (hrv.symm ▸ hv_ok.2) hv_in
        · exact hreach_step hv_in (Or.inl ⟨rfl, rfl, rfl, hv_ok.1, hv_used⟩)
    have hb_reach : (b', true) ∈ Reach := by
      simpa [SimpleGraph.Walk.getVert_length] using hreach_true w'.length (le_refl _)
    have hb_ok := hw'ok b' (SimpleGraph.Walk.end_mem_support w')
    by_cases hb_used : b' ∈ used
    · rw [Finset.mem_biUnion] at hb_used
      obtain ⟨i, _, hi⟩ := hb_used
      obtain ⟨r, hr_le, hrb⟩ := mem_support_iff_getVert_gen (P.walk i) b' (List.mem_toFinset.mp hi)
      have hrm : r = (P.walk i).length := by
        by_contra hlt
        exact P.internal_not_tgt i r (by omega) (hrb.symm ▸ hb')
      subst hrm
      have hne := hcut_ne i (P.walk i).length (le_refl _) (hrb.symm ▸ hb_ok.2)
      have h2m1 : 2 * (P.walk i).length + 1 < tVal i :=
        (htVal_iff i (2 * (P.walk i).length + 1) (by omega)).mp
          (by simpa [splitNode, show (2 * (P.walk i).length + 1) / 2 = (P.walk i).length by omega,
            show (2 * (P.walk i).length + 1) % 2 = 1 by omega, hrb] using hb_reach)
      have htle := htVal_le i
      omega
    · exact hno_end (b', true) ⟨rfl, hb', hb_ok.1, hb_used⟩ hb_reach

/-- One augmentation step: given `j` clean disjoint paths, either we obtain `j + 1` clean disjoint
    paths, or a vertex cut `F` of size `≤ j` avoiding `Forb` separating `Src` from `Tgt`. -/
lemma augment_or_cut [DecidableEq V] {Γ : SimpleGraph V} {Forb Src Tgt : Set V}
    (hDisjST : Disjoint Src Tgt)
    {j : ℕ} (P : DisjointPaths Γ Forb Src Tgt j) :
    Nonempty (DisjointPaths Γ Forb Src Tgt (j + 1)) ∨
    ∃ F : Finset V, F.card ≤ j ∧ (∀ v ∈ F, v ∉ Forb) ∧
      ∀ a ∈ Src, ∀ b ∈ Tgt, ∀ w : Γ.Walk a b, (∀ z ∈ w.support, z ∉ Forb) →
        ∃ z ∈ w.support, z ∈ F := by
  classical
  let E : Finset (V × V) := Finset.univ.biUnion (fun i : Fin j => (walkDirEdges (P.walk i)).toFinset)
  let used : Finset V := Finset.univ.biUnion (fun i : Fin j => (P.walk i).support.toFinset)
  by_cases haug : ∃ a b : V × Bool,
      (a.2 = false ∧ a.1 ∈ Src ∧ a.1 ∉ Forb ∧ a.1 ∉ used) ∧
      (b.2 = true ∧ b.1 ∈ Tgt ∧ b.1 ∉ Forb ∧ b.1 ∉ used) ∧
      ∃ Q : List (V × Bool), IsResWalk Γ Forb Src Tgt E used Q ∧
        Q.head? = some a ∧ Q.getLast? = some b
  · left
    obtain ⟨a, b, haStart, hbEnd, Q0, hQ0w, hQ0h, hQ0l⟩ := haug
    obtain ⟨Q, hQw, hQh, hQl, hQnd⟩ := exists_nodup_resWalk ⟨Q0, hQ0w, hQ0h, hQ0l⟩
    have hE_valid := disjointPaths_to_validFlow hDisjST P
    have hE_used : ∀ e ∈ E, e.1 ∈ used ∧ e.2 ∈ used := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨i, _, hi⟩ := he
      have hsup := mem_walkDirEdges_support (P.walk i) (List.mem_toFinset.mp hi)
      exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hsup.1⟩,
             Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hsup.2⟩⟩
    obtain ⟨E', hE'_valid⟩ := augment_validFlow hDisjST hE_valid hE_used haStart hbEnd hQw hQh hQl hQnd
    exact flow_to_disjointPaths hE'_valid hDisjST
  · right
    exact no_augment_gives_cut P haug

/-- Vertex-disjoint Menger's theorem on arbitrary (possibly infinite) simple graphs:
    For any `K`, either there are `K` pairwise vertex-disjoint clean simple paths from `Src` to `Tgt`
    avoiding `Forb`, or a finite cut `F` of size `< K` avoiding `Forb` separates `Src` from `Tgt`. -/
theorem menger_or_cut [DecidableEq V] (Γ : SimpleGraph V) (Forb Src Tgt : Set V)
    (hDisjST : Disjoint Src Tgt) (K : ℕ) :
    Nonempty (DisjointPaths Γ Forb Src Tgt K) ∨
    ∃ F : Finset V, F.card < K ∧ (∀ v ∈ F, v ∉ Forb) ∧
      ∀ a ∈ Src, ∀ b ∈ Tgt, ∀ w : Γ.Walk a b, (∀ z ∈ w.support, z ∉ Forb) →
        ∃ z ∈ w.support, z ∈ F := by
  induction K with
  | zero =>
    left
    exact ⟨{
      src := Fin.elim0
      tgt := Fin.elim0
      walk := fun i => i.elim0
      src_mem := fun i => i.elim0
      tgt_mem := fun i => i.elim0
      isPath := fun i => i.elim0
      avoid_forb := fun i => i.elim0
      internal_not_src := fun i => i.elim0
      internal_not_tgt := fun i => i.elim0
      disjoint := fun i => i.elim0
    }⟩
  | succ K ih =>
    rcases ih with hP | ⟨F, hFcard, hFavoid, hFsep⟩
    · obtain ⟨P⟩ := hP
      rcases augment_or_cut hDisjST P with hP' | ⟨F, hFcard, hFavoid, hFsep⟩
      · exact Or.inl hP'
      · exact Or.inr ⟨F, Nat.lt_succ_of_le hFcard, hFavoid, hFsep⟩
    · exact Or.inr ⟨F, Nat.lt_succ_of_lt hFcard, hFavoid, hFsep⟩

end Menger

/-! ### Section 5: No Bottleneck Implies Infinite Weak Cop Number -/

section NoBottleneck

/-- Auxiliary: extract a subwalk between indices `i ≤ j ≤ p.length`. -/
private lemma exists_subwalk_getVert {G : Type} {Γ : SimpleGraph G} {x y : G} (p : Γ.Walk x y)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ w : Γ.Walk (p.getVert i) (p.getVert j),
      ∀ z ∈ w.support, ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = z := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨.nil, fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_refl 0, le_refl 0, hz.symm⟩
  | succ j ih =>
    by_cases hlt : i ≤ j
    · obtain ⟨w, hw⟩ := ih hlt (by omega)
      have hadj : Γ.Adj (p.getVert j) (p.getVert (j + 1)) :=
        SimpleGraph.Walk.adj_getVert_succ p (by omega)
      refine ⟨w.concat hadj, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · obtain ⟨k, h1, h2, hk⟩ := hw z hz
        exact ⟨k, h1, by omega, hk⟩
      · exact ⟨j + 1, by omega, le_refl _, rfl⟩
    · have heq : i = j + 1 := by omega
      subst heq
      refine ⟨.nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨j + 1, le_refl _, le_refl _, hz.symm⟩

/-- Auxiliary: from a ray `r : ℕ → G` with `∀ i, Γ.Adj (r i) (r (i+1))`, build a walk from `r a` to `r b`. -/
private lemma exists_ray_walk {G : Type} {Γ : SimpleGraph G} (r : ℕ → G)
    (hadj : ∀ i, Γ.Adj (r i) (r (i + 1))) (a b : ℕ) (hab : a ≤ b) :
    ∃ w : Γ.Walk (r a) (r b), ∀ z ∈ w.support, ∃ k, a ≤ k ∧ k ≤ b ∧ r k = z := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    refine ⟨.nil, fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_refl 0, le_refl 0, hz.symm⟩
  | succ b ih =>
    by_cases hlt : a ≤ b
    · obtain ⟨w, hw⟩ := ih hlt
      refine ⟨w.concat (hadj b), fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · obtain ⟨k, h1, h2, hk⟩ := hw z hz
        exact ⟨k, h1, by omega, hk⟩
      · exact ⟨b + 1, by omega, le_refl _, rfl⟩
    · have heq : a = b + 1 := by omega
      subst heq
      refine ⟨.nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨b + 1, le_refl _, le_refl _, hz.symm⟩

variable {G : Type} [Group G] (S : Finset G)

/-- Auxiliary: discrete intermediate value property along a walk in a Cayley graph. -/
private lemma walk_first_dist_le (hS : Subgroup.closure (S : Set G) = ⊤)
    {a b : G} (w : (cayleyGraph S).Walk a b) (d : ℕ)
    (ha : d < (cayleyGraph S).dist 1 a) (hb : (cayleyGraph S).dist 1 b ≤ d) :
    ∃ k ≤ w.length, (cayleyGraph S).dist 1 (w.getVert k) = d ∧
      ∀ i < k, d < (cayleyGraph S).dist 1 (w.getVert i) := by
  classical
  have hex : ∃ k, k ≤ w.length ∧ (cayleyGraph S).dist 1 (w.getVert k) ≤ d :=
    ⟨w.length, le_refl _, by simpa [SimpleGraph.Walk.getVert_length] using hb⟩
  let k := Nat.find hex
  have hk : k ≤ w.length ∧ (cayleyGraph S).dist 1 (w.getVert k) ≤ d := Nat.find_spec hex
  have hmin : ∀ i < k, d < (cayleyGraph S).dist 1 (w.getVert i) := by
    intro i hi
    have hni := Nat.find_min hex hi
    by_contra hle; push Not at hle
    exact hni ⟨by omega, hle⟩
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have h1 := hk.2
    rw [hk0, SimpleGraph.Walk.getVert_zero] at h1
    omega
  have hprev_gt : d < (cayleyGraph S).dist 1 (w.getVert (k - 1)) := hmin (k - 1) (by omega)
  have hadj : (cayleyGraph S).Adj (w.getVert (k - 1)) (w.getVert k) := by
    have hsub : k - 1 + 1 = k := by omega
    rw [← hsub]
    exact SimpleGraph.Walk.adj_getVert_succ w (by omega)
  have hstep : (cayleyGraph S).dist 1 (w.getVert (k - 1)) ≤ (cayleyGraph S).dist 1 (w.getVert k) + 1 := by
    have htri := dist_triangle S hS 1 (w.getVert k) (w.getVert (k - 1))
    have h1 := dist_adj_le S _ _ hadj.symm
    omega
  refine ⟨k, hk.1, by omega, hmin⟩

/-- **5a (Kőnig's lemma extraction)**: If `cayleyGraph S` does not satisfy the bottleneck property
    for any `Δ`, there is a bi-infinite geodesic `(u, v)` through `1` whose two rays reconnect
    outside every ball `B(1, r)`. -/
lemma exists_biinfinite_geodesic [DecidableEq G] (hS : Subgroup.closure (S : Set G) = ⊤)
    (hnoB : ∀ Δ : ℕ, ¬ Bottleneck S Δ) :
    ∃ (u v : ℕ → G),
      u 0 = 1 ∧ v 0 = 1 ∧
      (∀ i, (cayleyGraph S).Adj (u i) (u (i + 1)) ∧ (cayleyGraph S).Adj (v i) (v (i + 1))) ∧
      (∀ i j, (cayleyGraph S).dist (u i) (v j) = i + j) ∧
      (∀ r, ∃ w : (cayleyGraph S).Walk (u (r + 1)) (v (r + 1)),
        ∀ z ∈ w.support, r < (cayleyGraph S).dist 1 z) := by
  classical
  have hwit : ∀ Δ : ℕ, ∃ (x y : G) (p : (cayleyGraph S).Walk x y) (q : (cayleyGraph S).Walk x y) (a : ℕ),
      p.length = (cayleyGraph S).dist x y ∧ a ≤ p.length ∧ p.getVert a = 1 ∧
      (∀ z ∈ q.support, Δ < (cayleyGraph S).dist 1 z) := by
    intro Δ
    have h := hnoB Δ
    unfold Bottleneck at h
    push Not at h
    obtain ⟨x₀, y₀, p₀, hp₀, m, hm_supp, q₀, hq₀⟩ := h
    let e := leftMulIso S m⁻¹
    let p : (cayleyGraph S).Walk (e x₀) (e y₀) := p₀.map e.toHom
    let q : (cayleyGraph S).Walk (e x₀) (e y₀) := q₀.map e.toHom
    have hp_len : p.length = (cayleyGraph S).dist (e x₀) (e y₀) := by
      change (p₀.map e.toHom).length = (cayleyGraph S).dist (m⁻¹ * x₀) (m⁻¹ * y₀)
      rw [SimpleGraph.Walk.length_map, hp₀, dist_left_mul]
    obtain ⟨a, ha_le, ham⟩ := mem_support_iff_getVert S p₀ m hm_supp
    have hp_a : p.getVert a = 1 := by
      change (p₀.map e.toHom).getVert a = 1
      rw [SimpleGraph.Walk.getVert_map, ham]
      change m⁻¹ * m = 1
      exact inv_mul_cancel m
    refine ⟨e x₀, e y₀, p, q, a, hp_len, by simpa [p] using ha_le, hp_a, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hgt := hq₀ z₀ hz₀
    have hdist : (cayleyGraph S).dist 1 (e z₀) = (cayleyGraph S).dist z₀ m := by
      have h1 : (cayleyGraph S).dist (m⁻¹ * m) (m⁻¹ * z₀) = (cayleyGraph S).dist m z₀ :=
        dist_left_mul S m⁻¹ m z₀
      rw [inv_mul_cancel] at h1
      change (cayleyGraph S).dist 1 (m⁻¹ * z₀) = (cayleyGraph S).dist z₀ m
      rw [h1, SimpleGraph.dist_comm]
    change Δ < (cayleyGraph S).dist 1 (e z₀)
    rw [hdist]; exact hgt
  let GoodPrefix (n : ℕ) (f : Fin (n + 1) → G × G) : Prop :=
    ∀ M : ℕ, ∃ Δ ≥ M, ∃ (x y : G) (p : (cayleyGraph S).Walk x y) (q : (cayleyGraph S).Walk x y) (a : ℕ),
      p.length = (cayleyGraph S).dist x y ∧ a ≤ p.length ∧ p.getVert a = 1 ∧
      (∀ z ∈ q.support, Δ < (cayleyGraph S).dist 1 z) ∧
      (∀ i : Fin (n + 1), f i = (p.getVert (a - i.val), p.getVert (a + i.val)))
  have hwit_bounds : ∀ {Δ : ℕ} {x y : G} {p : (cayleyGraph S).Walk x y} {q : (cayleyGraph S).Walk x y} {a : ℕ},
      p.length = (cayleyGraph S).dist x y → a ≤ p.length → p.getVert a = 1 →
      (∀ z ∈ q.support, Δ < (cayleyGraph S).dist 1 z) →
      Δ < a ∧ Δ < p.length - a := by
    intro Δ x y p q a hp ha hp1 hq
    have hx := hq x (SimpleGraph.Walk.start_mem_support q)
    have hy := hq y (SimpleGraph.Walk.end_mem_support q)
    obtain ⟨hd1, hd2⟩ := geodesic_getVert_dist S hS p hp a ha
    rw [hp1, SimpleGraph.dist_comm] at hd1
    rw [hp1] at hd2
    omega
  have hbase : GoodPrefix 0 (fun _ => (1, 1)) := by
    intro M
    obtain ⟨x, y, p, q, a, hp, ha, hp1, hq⟩ := hwit M
    refine ⟨M, le_refl M, x, y, p, q, a, hp, ha, hp1, hq, ?_⟩
    intro i
    fin_cases i
    simp [hp1]
  have hextend : ∀ (n : ℕ) (f : Fin (n + 1) → G × G), GoodPrefix n f →
      ∃ pair : G × G, GoodPrefix (n + 1)
        (fun i : Fin (n + 2) => if h : i.val < n + 1 then f ⟨i.val, h⟩ else pair) := by
    intro n f hf
    by_contra hno
    push Not at hno
    let Cand : Finset (G × G) := sphere S 1 (n + 1) ×ˢ sphere S 1 (n + 1)
    have hbad : ∀ c : G × G, ∃ M : ℕ, ∀ Δ ≥ M,
        ∀ (x y : G) (p : (cayleyGraph S).Walk x y) (q : (cayleyGraph S).Walk x y) (a : ℕ),
          p.length = (cayleyGraph S).dist x y → a ≤ p.length → p.getVert a = 1 →
          (∀ z ∈ q.support, Δ < (cayleyGraph S).dist 1 z) →
          (∀ i : Fin (n + 1), f i = (p.getVert (a - i.val), p.getVert (a + i.val))) →
          c ≠ (p.getVert (a - (n + 1)), p.getVert (a + (n + 1))) := by
      intro c
      have hc := hno c
      unfold GoodPrefix at hc
      push Not at hc
      obtain ⟨M, hM⟩ := hc
      refine ⟨M, fun Δ hΔ x y p q a hp ha hp1 hq hfi heq => ?_⟩
      obtain ⟨i, hi⟩ := hM Δ hΔ x y p q a hp ha hp1 hq
      by_cases hilt : i.val < n + 1
      · rw [dif_pos hilt] at hi
        exact hi (hfi ⟨i.val, hilt⟩)
      · have hieq : i.val = n + 1 := by omega
        rw [dif_neg hilt, hieq] at hi
        exact hi heq
    let M_max : ℕ := max (n + 1) (Cand.sup (fun c => Classical.choose (hbad c)))
    obtain ⟨Δ, hΔ, x, y, p, q, a, hp, ha, hp1, hq, hfi⟩ := hf M_max
    obtain ⟨hΔa, hΔb⟩ := hwit_bounds hp ha hp1 hq
    let c0 : G × G := (p.getVert (a - (n + 1)), p.getVert (a + (n + 1)))
    have hc0_mem : c0 ∈ Cand := by
      have h1 : (cayleyGraph S).dist 1 c0.1 = n + 1 := by
        dsimp only [c0]
        have hd := walk_getVert_pair_dist_le S hS p (a - (n + 1)) a (by omega) ha
        have hge := (geodesic_getVert_dist S hS p hp (a - (n + 1)) (by omega)).1
        have hge2 := (geodesic_getVert_dist S hS p hp a ha).1
        have htri := dist_triangle S hS x (p.getVert (a - (n + 1))) 1
        rw [hp1] at hd hge2
        rw [SimpleGraph.dist_comm (u := p.getVert (a - (n + 1))) (v := 1)] at hd htri
        omega
      have h2 : (cayleyGraph S).dist 1 c0.2 = n + 1 := by
        dsimp only [c0]
        have hd := walk_getVert_pair_dist_le S hS p a (a + (n + 1)) (by omega) (by omega)
        have hge := (geodesic_getVert_dist S hS p hp (a + (n + 1)) (by omega)).2
        have hge2 := (geodesic_getVert_dist S hS p hp a ha).2
        have htri := dist_triangle S hS 1 (p.getVert (a + (n + 1))) y
        rw [hp1] at hd hge2
        omega
      exact Finset.mem_product.mpr ⟨(mem_sphere_iff S hS 1 c0.1 (n + 1)).mpr h1,
        (mem_sphere_iff S hS 1 c0.2 (n + 1)).mpr h2⟩
    have hΔ_ge : Classical.choose (hbad c0) ≤ Δ :=
      le_trans (le_trans (Finset.le_sup (f := fun c : G × G => Classical.choose (hbad c)) hc0_mem)
        (le_max_right _ _)) hΔ
    exact Classical.choose_spec (hbad c0) Δ hΔ_ge x y p q a hp ha hp1 hq hfi rfl
  let seq : ∀ n : ℕ, {f : Fin (n + 1) → G × G // GoodPrefix n f} :=
    Nat.rec ⟨fun _ => (1, 1), hbase⟩ fun n prev =>
      let pair := Classical.choose (hextend n prev.1 prev.2)
      ⟨fun i : Fin (n + 2) => if h : i.val < n + 1 then prev.1 ⟨i.val, h⟩ else pair,
        Classical.choose_spec (hextend n prev.1 prev.2)⟩
  let u : ℕ → G := fun n => ((seq n).1 (Fin.last n)).1
  let v : ℕ → G := fun n => ((seq n).1 (Fin.last n)).2
  have hcoh : ∀ m n : ℕ, (h : n ≤ m) → (seq m).1 ⟨n, by omega⟩ = (u n, v n) := by
    intro m
    induction m with
    | zero =>
      intro n h
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ m ih =>
      intro n h
      by_cases hlt : n ≤ m
      · have hstep : (seq (m + 1)).1 ⟨n, by omega⟩ = (seq m).1 ⟨n, by omega⟩ := by
          change (if h' : n < m + 1 then (seq m).1 ⟨n, h'⟩ else _) = _
          rw [dif_pos (by omega)]
        rw [hstep]
        exact ih n hlt
      · have hneq : n = m + 1 := by omega
        subst hneq
        rfl
  refine ⟨u, v, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨Δ, hΔ, x, y, p, q, a, hp, ha, hp1, hq, hfi⟩ := (seq (i + 1)).2 (i + 1)
    obtain ⟨hΔa, hΔb⟩ := hwit_bounds hp ha hp1 hq
    have h0 := hfi ⟨i, by omega⟩
    have h1 := hfi ⟨i + 1, by omega⟩
    rw [hcoh (i + 1) i (by omega)] at h0
    rw [hcoh (i + 1) (i + 1) (le_refl _)] at h1
    have hu0 : u i = p.getVert (a - i) := (Prod.mk.inj h0).1
    have hv0 : v i = p.getVert (a + i) := (Prod.mk.inj h0).2
    have hu1 : u (i + 1) = p.getVert (a - (i + 1)) := (Prod.mk.inj h1).1
    have hv1 : v (i + 1) = p.getVert (a + (i + 1)) := (Prod.mk.inj h1).2
    constructor
    · rw [hu0, hu1]
      have hsub : a - (i + 1) + 1 = a - i := by omega
      rw [← hsub]
      exact (SimpleGraph.Walk.adj_getVert_succ p (by omega)).symm
    · rw [hv0, hv1]
      exact SimpleGraph.Walk.adj_getVert_succ p (by omega)
  · intro i j
    let N := max i j
    obtain ⟨Δ, hΔ, x, y, p, q, a, hp, ha, hp1, hq, hfi⟩ := (seq N).2 N
    obtain ⟨hΔa, hΔb⟩ := hwit_bounds hp ha hp1 hq
    have hi := hfi ⟨i, by omega⟩
    have hj := hfi ⟨j, by omega⟩
    rw [hcoh N i (le_max_left _ _)] at hi
    rw [hcoh N j (le_max_right _ _)] at hj
    have hui : u i = p.getVert (a - i) := (Prod.mk.inj hi).1
    have hvj : v j = p.getVert (a + j) := (Prod.mk.inj hj).2
    rw [hui, hvj]
    have hle := walk_getVert_pair_dist_le S hS p (a - i) (a + j) (by omega) (by omega)
    have hd1 := (geodesic_getVert_dist S hS p hp (a - i) (by omega)).1
    have hd2 := (geodesic_getVert_dist S hS p hp (a + j) (by omega)).2
    have htri1 := dist_triangle S hS x (p.getVert (a - i)) (p.getVert (a + j))
    have htri2 := dist_triangle S hS x (p.getVert (a + j)) y
    omega
  · intro r
    obtain ⟨Δ, hΔ, x, y, p, q, a, hp, ha, hp1, hq, hfi⟩ := (seq (r + 1)).2 (r + 1)
    obtain ⟨hΔa, hΔb⟩ := hwit_bounds hp ha hp1 hq
    have hr := hfi ⟨r + 1, by omega⟩
    rw [hcoh (r + 1) (r + 1) (le_refl _)] at hr
    have hur : u (r + 1) = p.getVert (a - (r + 1)) := (Prod.mk.inj hr).1
    have hvr : v (r + 1) = p.getVert (a + (r + 1)) := (Prod.mk.inj hr).2
    obtain ⟨w1, hw1⟩ := exists_subwalk_getVert p 0 (a - (r + 1)) (Nat.zero_le _) (by omega)
    obtain ⟨w2, hw2⟩ := exists_subwalk_getVert p (a + (r + 1)) p.length (by omega) (le_refl _)
    have h0_eq : p.getVert 0 = x := SimpleGraph.Walk.getVert_zero p
    have hlen_eq : p.getVert p.length = y := SimpleGraph.Walk.getVert_length p
    let w1' : (cayleyGraph S).Walk (u (r + 1)) x := w1.reverse.copy hur.symm h0_eq
    let w2' : (cayleyGraph S).Walk y (v (r + 1)) := w2.reverse.copy hlen_eq hvr.symm
    refine ⟨(w1'.append q).append w2', fun z hz => ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with (hz1 | hz2) | hz3
    · have hz1' : z ∈ w1.support := by
        have hcp : w1'.support = w1.reverse.support := SimpleGraph.Walk.support_copy _ _ _
        rw [hcp, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
        exact hz1
      obtain ⟨k, _, hk_le, rfl⟩ := hw1 z hz1'
      have hd1 := (geodesic_getVert_dist S hS p hp k (by omega)).1
      have hda := (geodesic_getVert_dist S hS p hp a ha).1
      rw [hp1] at hda
      have htri := dist_triangle S hS x (p.getVert k) 1
      rw [SimpleGraph.dist_comm (u := p.getVert k) (v := 1)] at htri
      omega
    · have hgt := hq z hz2
      omega
    · have hz3' : z ∈ w2.support := by
        have hcp : w2'.support = w2.reverse.support := SimpleGraph.Walk.support_copy _ _ _
        rw [hcp, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz3
        exact hz3
      obtain ⟨k, hk_ge, hk_le, rfl⟩ := hw2 z hz3'
      have hd2 := (geodesic_getVert_dist S hS p hp k hk_le).2
      have hda := (geodesic_getVert_dist S hS p hp a ha).2
      rw [hp1] at hda
      have htri := dist_triangle S hS 1 (p.getVert k) y
      omega

/-- **5b helper**: No cut of size `< K` outside `B(1, L * K + 1)` separates `sphere(1, L * K + 2)`
    from the connected outer target `T(radM)` when `radM > L * K + 1`. -/
private lemma no_small_cut_between_shells [DecidableEq G]
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (R_rel : Finset (FreeGroup S)) (hR_ker : ∀ r ∈ R_rel, evalFree S r = 1)
    (hR_gen : (evalFree S).ker ≤ Subgroup.normalClosure (R_rel : Set (FreeGroup S)))
    (L : ℕ) (hL : ∀ r ∈ R_rel, r.toWord.length < L)
    (u v : ℕ → G) (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (huv_adj : ∀ i, (cayleyGraph S).Adj (u i) (u (i + 1)) ∧ (cayleyGraph S).Adj (v i) (v (i + 1)))
    (huv_dist : ∀ i j, (cayleyGraph S).dist (u i) (v j) = i + j)
    (huv_conn : ∀ r, ∃ w : (cayleyGraph S).Walk (u (r + 1)) (v (r + 1)),
      ∀ z ∈ w.support, r < (cayleyGraph S).dist 1 z)
    (K radM : ℕ) (hradM_gt : L * K + 1 < radM) :
    let R₀ := L * K + 1
    let Forb : Set G := {z | (cayleyGraph S).dist 1 z ≤ R₀}
    let Src : Set G := {z | (cayleyGraph S).dist 1 z = R₀ + 1}
    let Tgt : Set G := {z | (cayleyGraph S).dist 1 z = radM + 1 ∧
      ∃ w : (cayleyGraph S).Walk (u (radM + 1)) z, ∀ x ∈ w.support, radM < (cayleyGraph S).dist 1 x}
    ¬ ∃ F : Finset G, F.card < K ∧ (∀ x ∈ F, x ∉ Forb) ∧
      ∀ a ∈ Src, ∀ b ∈ Tgt, ∀ w : (cayleyGraph S).Walk a b, (∀ z ∈ w.support, z ∉ Forb) →
        ∃ z ∈ w.support, z ∈ F := by
  classical
  dsimp only
  rintro ⟨F, hFcard, hFavoid, hFsep⟩
  have hu_dist : ∀ i, (cayleyGraph S).dist 1 (u i) = i := by
    intro i; have := huv_dist i 0; rw [hv0, SimpleGraph.dist_comm] at this; simpa using this
  have hv_dist : ∀ j, (cayleyGraph S).dist 1 (v j) = j := by
    intro j; have := huv_dist 0 j; rw [hu0] at this; simpa using this
  let R₀ := L * K + 1
  let N₀ : ℕ := max (radM + 2) (F.sup ((cayleyGraph S).dist 1) + 1)
  have hF_le_N₀ : ∀ z ∈ F, (cayleyGraph S).dist 1 z < N₀ := fun z hz =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := (cayleyGraph S).dist 1) hz)) (le_max_right _ _)
  let A : Set G := {z | z ∉ F ∧ ∃ w : (cayleyGraph S).Walk (u (N₀ + 1)) z, ∀ x ∈ w.support, x ∉ F}
  have hA_disj : ∀ a ∈ A, a ∉ F := fun _ ha => ha.1
  have hA_conn : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∃ w : (cayleyGraph S).Walk a₁ a₂, ∀ z ∈ w.support, z ∈ A := by
    intro a₁ ⟨_, w₁, hw₁⟩ a₂ ⟨_, w₂, hw₂⟩
    refine ⟨w₁.reverse.append w₂, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hm | hm
    · refine ⟨hw₁ z hm, w₁.takeUntil z hm, fun x hx =>
        hw₁ x (SimpleGraph.Walk.support_takeUntil_subset_support w₁ hm hx)⟩
    · refine ⟨hw₂ z hm, w₂.takeUntil z hm, fun x hx =>
        hw₂ x (SimpleGraph.Walk.support_takeUntil_subset_support w₂ hm hx)⟩
  have hA_bdry : ∀ a ∈ A, ∀ z, (cayleyGraph S).Adj a z → z ∉ A → z ∈ F := by
    intro a ⟨_, wa, hwa⟩ z haz hzA
    by_contra hzF
    apply hzA
    refine ⟨hzF, wa.concat haz, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hwa x hx
    · exact hzF
  have huN_memA : u (N₀ + 1) ∈ A := by
    have hnotF : u (N₀ + 1) ∉ F := fun h => by have := hF_le_N₀ _ h; rw [hu_dist] at this; omega
    exact ⟨hnotF, .nil, fun x hx => by simp at hx; rwa [hx]⟩
  have hvN_memA : v (N₀ + 1) ∈ A := by
    obtain ⟨wuv, hwuv⟩ := huv_conn N₀
    have hnotF : ∀ x ∈ wuv.support, x ∉ F := fun x hx hF => by
      have h1 := hwuv x hx; have h2 := hF_le_N₀ x hF; omega
    exact ⟨hnotF _ (SimpleGraph.Walk.end_mem_support wuv), wuv, hnotF⟩
  have h1_notA : (1 : G) ∉ A := by
    intro ⟨_, w1, hw1⟩
    have hstart_gt : radM + 1 < (cayleyGraph S).dist 1 (u (N₀ + 1)) := by
      rw [hu_dist]; have : radM + 2 ≤ N₀ := le_max_left _ _; omega
    obtain ⟨k_tgt, hk_tgt_le, hk_tgt_dist, hk_tgt_gt⟩ :=
      walk_first_dist_le S hS w1 (radM + 1) hstart_gt (by simp)
    have hktgt_Tgt : (cayleyGraph S).dist 1 (w1.getVert k_tgt) = radM + 1 ∧
        ∃ w : (cayleyGraph S).Walk (u (radM + 1)) (w1.getVert k_tgt),
          ∀ x ∈ w.support, radM < (cayleyGraph S).dist 1 x := by
      refine ⟨hk_tgt_dist, ?_⟩
      obtain ⟨w_u, hw_u⟩ := exists_ray_walk u (fun i => (huv_adj i).1) (radM + 1) (N₀ + 1) (by
        have : radM + 2 ≤ N₀ := le_max_left _ _; omega)
      obtain ⟨w_pre, hw_pre⟩ := exists_subwalk_getVert w1 0 k_tgt (Nat.zero_le _) hk_tgt_le
      let w_pre' : (cayleyGraph S).Walk (u (N₀ + 1)) (w1.getVert k_tgt) :=
        w_pre.copy (SimpleGraph.Walk.getVert_zero w1) rfl
      refine ⟨w_u.append w_pre', fun x hx => ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff] at hx
      rcases hx with hm | hm
      · obtain ⟨i, hi1, _, rfl⟩ := hw_u x hm; rw [hu_dist]; omega
      · have hm' : x ∈ w_pre.support := by
          have hcp : w_pre'.support = w_pre.support := SimpleGraph.Walk.support_copy _ _ _
          rwa [← hcp]
        obtain ⟨i, _, hi_le, rfl⟩ := hw_pre x hm'
        by_cases hlt : i < k_tgt
        · have := hk_tgt_gt i hlt; omega
        · have heq : i = k_tgt := by omega
          rw [heq, hk_tgt_dist]; omega
    obtain ⟨w_rem, hw_rem⟩ := exists_subwalk_getVert w1 k_tgt w1.length hk_tgt_le (le_refl _)
    let w_rem' : (cayleyGraph S).Walk (w1.getVert k_tgt) 1 :=
      w_rem.copy rfl (SimpleGraph.Walk.getVert_length w1)
    have hR0_lt : R₀ + 1 < (cayleyGraph S).dist 1 (w1.getVert k_tgt) := by
      rw [hk_tgt_dist]; omega
    obtain ⟨k_src, hk_src_le, hk_src_dist, hk_src_gt⟩ :=
      walk_first_dist_le S hS w_rem' (R₀ + 1) hR0_lt (by simp)
    obtain ⟨w_mid, hw_mid⟩ := exists_subwalk_getVert w_rem' 0 k_src (Nat.zero_le _) hk_src_le
    let w_final : (cayleyGraph S).Walk (w_rem'.getVert k_src) (w1.getVert k_tgt) :=
      w_mid.reverse.copy rfl (SimpleGraph.Walk.getVert_zero w_rem')
    have hw_mid_props : ∀ z ∈ w_final.support, ¬ (cayleyGraph S).dist 1 z ≤ R₀ ∧ z ∉ F := by
      intro z hz
      have hz' : z ∈ w_mid.support := by
        have hcp : w_final.support = w_mid.reverse.support := SimpleGraph.Walk.support_copy _ _ _
        rw [hcp, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        exact hz
      obtain ⟨i, _, hi_le, rfl⟩ := hw_mid z hz'
      constructor
      · by_cases hlt : i < k_src
        · have := hk_src_gt i hlt; omega
        · have heq : i = k_src := by omega
          rw [heq, hk_src_dist]; omega
      · have hmem_rem : w_rem'.getVert i ∈ w_rem.support := by
          have h1 := SimpleGraph.Walk.getVert_mem_support w_rem' i
          have hcp : w_rem'.support = w_rem.support := SimpleGraph.Walk.support_copy _ _ _
          rwa [← hcp]
        obtain ⟨m, _, _, hm_eq⟩ := hw_rem _ hmem_rem
        rw [← hm_eq]
        exact hw1 _ (SimpleGraph.Walk.getVert_mem_support w1 m)
    obtain ⟨z, hz_supp, hz_F⟩ :=
      hFsep (w_rem'.getVert k_src) hk_src_dist (w1.getVert k_tgt) hktgt_Tgt w_final
        (fun z hz => (hw_mid_props z hz).1)
    exact (hw_mid_props z hz_supp).2 hz_F
  let FA : Set G := {z | z ∈ F ∧ ∃ a ∈ A, (cayleyGraph S).Adj z a}
  let B' : Set G :=
    {z | z ∉ A ∧ z ∉ FA ∧ ∃ w : (cayleyGraph S).Walk 1 z, ∀ x ∈ w.support, x ∉ A ∧ x ∉ FA}
  have h1_notF : (1 : G) ∉ F := fun h => hFavoid 1 h (by simp)
  have h1_notFA : (1 : G) ∉ FA := fun h => h1_notF h.1
  have hB_disjA : Disjoint B' A := Set.disjoint_left.mpr fun _ hB hA => hB.1 hA
  have hB_conn : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∃ w : (cayleyGraph S).Walk b₁ b₂, ∀ z ∈ w.support, z ∈ B' := by
    intro b₁ ⟨_, _, w₁, hw₁⟩ b₂ ⟨_, _, w₂, hw₂⟩
    refine ⟨w₁.reverse.append w₂, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hm | hm
    · exact ⟨(hw₁ z hm).1, (hw₁ z hm).2, w₁.takeUntil z hm, fun x hx =>
        hw₁ x (SimpleGraph.Walk.support_takeUntil_subset_support w₁ hm hx)⟩
    · exact ⟨(hw₂ z hm).1, (hw₂ z hm).2, w₂.takeUntil z hm, fun x hx =>
        hw₂ x (SimpleGraph.Walk.support_takeUntil_subset_support w₂ hm hx)⟩
  have hray_hit : ∀ (r : ℕ → G), r 0 = 1 → (∀ i, (cayleyGraph S).Adj (r i) (r (i + 1))) →
      r (N₀ + 1) ∈ A →
      ∃ m : ℕ, r m ∈ F ∧ (∃ a ∈ A, (cayleyGraph S).Adj (r m) a) ∧ (∃ b ∈ B', (cayleyGraph S).Adj (r m) b) := by
    intro r hr0 hradj hrN
    have hex : ∃ m, r m ∈ A ∨ r m ∈ FA := ⟨N₀ + 1, Or.inl hrN⟩
    let m := Nat.find hex
    have hm_spec : r m ∈ A ∨ r m ∈ FA := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, hr0] at hm_spec
      exact hm_spec.elim h1_notA h1_notFA
    have hprev_out : ∀ i < m, r i ∉ A ∧ r i ∉ FA := fun i hi => by
      have h := Nat.find_min hex hi
      exact ⟨fun hA => h (Or.inl hA), fun hFA => h (Or.inr hFA)⟩
    have hprev_B' : r (m - 1) ∈ B' := by
      obtain ⟨wr, hwr⟩ := exists_ray_walk r hradj 0 (m - 1) (Nat.zero_le _)
      let wr' : (cayleyGraph S).Walk 1 (r (m - 1)) := wr.copy hr0 rfl
      have hok := hprev_out (m - 1) (by omega)
      refine ⟨hok.1, hok.2, wr', fun x hx => ?_⟩
      have hx' : x ∈ wr.support := by
        have hcp : wr'.support = wr.support := SimpleGraph.Walk.support_copy _ _ _
        rwa [← hcp]
      obtain ⟨k, _, hk_le, rfl⟩ := hwr x hx'
      exact hprev_out k (by omega)
    have hm_FA : r m ∈ FA := by
      rcases hm_spec with hmA | hmFA
      · exfalso
        have hadj : (cayleyGraph S).Adj (r m) (r (m - 1)) := by
          have hsub : m - 1 + 1 = m := by omega
          rw [← hsub]; exact (hradj (m - 1)).symm
        have hprevF : r (m - 1) ∈ F := hA_bdry (r m) hmA (r (m - 1)) hadj (hprev_out (m - 1) (by omega)).1
        exact (hprev_out (m - 1) (by omega)).2 ⟨hprevF, r m, hmA, hadj.symm⟩
      · exact hmFA
    have hadj_prev : (cayleyGraph S).Adj (r m) (r (m - 1)) := by
      have hsub : m - 1 + 1 = m := by omega
      rw [← hsub]; exact (hradj (m - 1)).symm
    exact ⟨m, hm_FA.1, hm_FA.2, r (m - 1), hprev_B', hadj_prev⟩
  obtain ⟨m_u, hmu_F, hmu_A, hmu_B⟩ := hray_hit u hu0 (fun i => (huv_adj i).1) huN_memA
  obtain ⟨m_v, hmv_F, hmv_A, hmv_B⟩ := hray_hit v hv0 (fun i => (huv_adj i).2) hvN_memA
  have hdiam := coarse_cut_diameter S hS R_rel hR_ker hR_gen L hL F A B'
    hA_disj hA_conn hA_bdry hB_disjA hB_conn hmu_F hmv_F hmu_A hmv_A hmu_B hmv_B
  have hmu_gt : R₀ < m_u := by
    have h1 : ¬ (cayleyGraph S).dist 1 (u m_u) ≤ R₀ := hFavoid _ hmu_F
    rw [hu_dist] at h1; omega
  have hmv_gt : R₀ < m_v := by
    have h1 : ¬ (cayleyGraph S).dist 1 (v m_v) ≤ R₀ := hFavoid _ hmv_F
    rw [hv_dist] at h1; omega
  rw [huv_dist] at hdiam
  have hLF : L * F.card ≤ L * K := Nat.mul_le_mul_left L (le_of_lt hFcard)
  omega

/-- **5b + 5c (Main Case 2)**: If a finitely presented group's Cayley graph has no bottleneck constant,
    then its weak cop number is infinite (`¬ ∃ k, WeakWin (cayleyGraph S) k`). -/
theorem no_bottleneck_implies_no_weakWin [Group.IsFinitelyPresented G] [DecidableEq G]
    (hS : Subgroup.closure (S : Set G) = ⊤) (hnoB : ∀ Δ : ℕ, ¬ Bottleneck S Δ) :
    ¬ ∃ k : ℕ, WeakWin (cayleyGraph S) k := by
  classical
  rintro ⟨k, hk_pos, hweak⟩
  obtain ⟨copSpeed, reach, hcs_pos, hreach_pos, hwin_all⟩ := hweak 1
  obtain ⟨R_rel, hR_ker, hR_gen⟩ := exists_finite_relators S hS
  let L : ℕ := R_rel.sup (fun r => r.toWord.length) + 1
  have hL : ∀ r ∈ R_rel, r.toWord.length < L := fun r hr =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun r : FreeGroup S => r.toWord.length) hr)
  obtain ⟨u, v, hu0, hv0, huv_adj, huv_dist, huv_conn⟩ := exists_biinfinite_geodesic S hS hnoB
  have hu_dist : ∀ i, (cayleyGraph S).dist 1 (u i) = i := by
    intro i; have := huv_dist i 0; rw [hv0, SimpleGraph.dist_comm] at this; simpa using this
  let K : ℕ := k * ballCard S (copSpeed + reach) + 1
  let M : ℕ := k * ballCard S reach + 1
  let R₀ : ℕ := L * K + 1
  let C (r : ℕ) : Set G :=
    {z | r < (cayleyGraph S).dist 1 z ∧
      ∃ w : (cayleyGraph S).Walk (u (r + 1)) z, ∀ x ∈ w.support, r < (cayleyGraph S).dist 1 x}
  let T (r : ℕ) : Finset G := (sphere S 1 (r + 1)).filter (fun z => z ∈ C r)
  have hC_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ z ∈ C r₂, z ∈ C r₁ := by
    intro r₁ r₂ hle z ⟨hz_gt, w, hw⟩
    refine ⟨by omega, ?_⟩
    obtain ⟨w_u, hw_u⟩ := exists_ray_walk u (fun i => (huv_adj i).1) (r₁ + 1) (r₂ + 1) (by omega)
    refine ⟨w_u.append w, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hm | hm
    · obtain ⟨i, hi1, _, rfl⟩ := hw_u x hm
      rw [hu_dist]; omega
    · have := hw x hm; omega
  have hT_conn : ∀ (r : ℕ) (p q : G), p ∈ T r → q ∈ T r →
      ∃ w : (cayleyGraph S).Walk p q, ∀ x ∈ w.support, r < (cayleyGraph S).dist 1 x := by
    intro r p q hp hq
    obtain ⟨_, wp, hwp⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨_, wq, hwq⟩ := (Finset.mem_filter.mp hq).2
    refine ⟨wp.reverse.append wq, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    rcases hx with hm | hm
    · exact hwp x hm
    · exact hwq x hm
  let nextRad (r : ℕ) : ℕ :=
    max (r + 2) ((T r ×ˢ T r).sup fun pq =>
      if h : pq.1 ∈ T r ∧ pq.2 ∈ T r then
        (Classical.choose (hT_conn r pq.1 pq.2 h.1 h.2)).support.toFinset.sup ((cayleyGraph S).dist 1)
      else 0)
  have hnextRad_gt : ∀ r, r + 1 < nextRad r := fun r =>
    lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hnextRad_conn : ∀ r, ∀ p ∈ T r, ∀ q ∈ T r,
      ∃ w : (cayleyGraph S).Walk p q, ∀ x ∈ w.support,
        r < (cayleyGraph S).dist 1 x ∧ (cayleyGraph S).dist 1 x ≤ nextRad r := by
    intro r p hp q hq
    let hpair : p ∈ T r ∧ q ∈ T r := ⟨hp, hq⟩
    refine ⟨Classical.choose (hT_conn r p q hp hq), fun x hx => ⟨?_, ?_⟩⟩
    · exact Classical.choose_spec (hT_conn r p q hp hq) x hx
    · have hmem : (p, q) ∈ T r ×ˢ T r := Finset.mem_product.mpr ⟨hp, hq⟩
      have hsup1 : (cayleyGraph S).dist 1 x ≤
          (Classical.choose (hT_conn r p q hp hq)).support.toFinset.sup ((cayleyGraph S).dist 1) :=
        Finset.le_sup (f := (cayleyGraph S).dist 1) (List.mem_toFinset.mpr hx)
      have hsup2 : (Classical.choose (hT_conn r p q hp hq)).support.toFinset.sup ((cayleyGraph S).dist 1) ≤
          (T r ×ˢ T r).sup (fun pq =>
            if h : pq.1 ∈ T r ∧ pq.2 ∈ T r then
              (Classical.choose (hT_conn r pq.1 pq.2 h.1 h.2)).support.toFinset.sup ((cayleyGraph S).dist 1)
            else 0) := by
        have hle := Finset.le_sup (f := fun pq : G × G =>
          if h : pq.1 ∈ T r ∧ pq.2 ∈ T r then
            (Classical.choose (hT_conn r pq.1 pq.2 h.1 h.2)).support.toFinset.sup ((cayleyGraph S).dist 1)
          else 0) hmem
        simpa [dif_pos hpair] using hle
      exact le_trans (le_trans hsup1 hsup2) (le_max_right _ _)
  let rad : ℕ → ℕ := Nat.rec R₀ (fun _ prev => nextRad prev)
  have hrad_strict : ∀ i, rad i + 1 < rad (i + 1) := fun i => hnextRad_gt (rad i)
  have hrad_mono : ∀ {i₁ i₂}, i₁ ≤ i₂ → rad i₁ ≤ rad i₂ := by
    intro i₁ i₂ hle
    induction hle with
    | refl => exact le_refl _
    | @step m _ ih =>
      have h1 := hrad_strict m
      exact le_trans ih (le_of_lt (lt_trans (Nat.lt_succ_self _) h1))
  have hrad_lt : ∀ {i₁ i₂}, i₁ < i₂ → rad i₁ < rad i₂ := by
    intro i₁ i₂ hlt
    have h1 : rad (i₁ + 1) ≤ rad i₂ := hrad_mono (Nat.succ_le_of_lt hlt)
    have h2 := hrad_strict i₁
    omega
  let Forb : Set G := {z | (cayleyGraph S).dist 1 z ≤ R₀}
  let Src : Set G := {z | (cayleyGraph S).dist 1 z = R₀ + 1}
  let Tgt : Set G := (T (rad M) : Set G)
  have hDisjST : Disjoint Src Tgt := by
    rw [Set.disjoint_left]
    intro z hzS hzT
    have hz_sph : (cayleyGraph S).dist 1 z = rad M + 1 :=
      (mem_sphere_iff S hS 1 z (rad M + 1)).mp (Finset.mem_filter.mp hzT).1
    have hMpos : 0 < M := Nat.succ_pos _
    have hlt : R₀ < rad M := hrad_lt hMpos
    have : (cayleyGraph S).dist 1 z = R₀ + 1 := hzS
    omega
  have hno_cut : ¬ ∃ F : Finset G, F.card < K ∧ (∀ x ∈ F, x ∉ Forb) ∧
      ∀ a ∈ Src, ∀ b ∈ Tgt, ∀ w : (cayleyGraph S).Walk a b, (∀ z ∈ w.support, z ∉ Forb) →
        ∃ z ∈ w.support, z ∈ F := by
    have hMgt : R₀ < rad M := hrad_lt (Nat.succ_pos _)
    have hraw := no_small_cut_between_shells S hS R_rel hR_ker hR_gen L hL u v hu0 hv0 huv_adj huv_dist
      huv_conn K (rad M) hMgt
    rintro ⟨F, hFc, hFa, hFs⟩
    apply hraw
    refine ⟨F, hFc, hFa, fun a ha b ⟨hb1, hb2⟩ w hw => ?_⟩
    have hbT : b ∈ Tgt := by
      change b ∈ T (rad M)
      rw [Finset.mem_filter]
      exact ⟨(mem_sphere_iff S hS 1 b (rad M + 1)).mpr hb1, by omega, hb2⟩
    exact hFs a ha b hbT w hw
  have hP_nonempty : Nonempty (DisjointPaths (cayleyGraph S) Forb Src Tgt K) := by
    rcases menger_or_cut (cayleyGraph S) Forb Src Tgt hDisjST K with hP | hcut
    · exact hP
    · exact absurd hcut hno_cut
  obtain ⟨P⟩ := hP_nonempty
  have hP_hit_T : ∀ (j : Fin K) (i : Fin M),
      ∃ p ∈ T (rad i), ∃ w : (cayleyGraph S).Walk (P.src j) p,
        ∀ z ∈ w.support, z ∈ (P.walk j).support := by
    intro j i
    let len := (P.walk j).length
    let S_idx := (Finset.range (len + 1)).filter
      (fun r => (cayleyGraph S).dist 1 ((P.walk j).getVert r) ≤ rad i + 1)
    have h0_mem : 0 ∈ S_idx := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.succ_pos _, ?_⟩
      rw [SimpleGraph.Walk.getVert_zero]
      have hsrc : (cayleyGraph S).dist 1 (P.src j) = R₀ + 1 := P.src_mem j
      have h0le : R₀ ≤ rad i := hrad_mono (Nat.zero_le _)
      omega
    have hS_ne : S_idx.Nonempty := ⟨0, h0_mem⟩
    let k0 := S_idx.max' hS_ne
    have hk0_mem : k0 ∈ S_idx := Finset.max'_mem S_idx hS_ne
    have hk0_le : k0 ≤ len := by have := (Finset.mem_filter.mp hk0_mem).1; rw [Finset.mem_range] at this; omega
    have hk0_dist_le : (cayleyGraph S).dist 1 ((P.walk j).getVert k0) ≤ rad i + 1 :=
      (Finset.mem_filter.mp hk0_mem).2
    have hrad_i_lt_M : rad i < rad M := hrad_lt i.isLt
    have hk0_lt : k0 < len := by
      by_contra hge
      have heq : k0 = len := by omega
      rw [heq, SimpleGraph.Walk.getVert_length] at hk0_dist_le
      have htgt : (cayleyGraph S).dist 1 (P.tgt j) = rad M + 1 :=
        (mem_sphere_iff S hS 1 (P.tgt j) (rad M + 1)).mp (Finset.mem_filter.mp (P.tgt_mem j)).1
      omega
    have hgt_after : ∀ r, k0 < r → r ≤ len → rad i + 1 < (cayleyGraph S).dist 1 ((P.walk j).getVert r) := by
      intro r hr1 hr2
      by_contra hle; push Not at hle
      have hr_mem : r ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have hmax := Finset.le_max' S_idx r hr_mem
      omega
    have hk0_dist_eq : (cayleyGraph S).dist 1 ((P.walk j).getVert k0) = rad i + 1 := by
      have hadj := SimpleGraph.Walk.adj_getVert_succ (P.walk j) hk0_lt
      have hnext := hgt_after (k0 + 1) (Nat.lt_succ_self _) (by omega)
      have htri := dist_triangle S hS 1 ((P.walk j).getVert k0) ((P.walk j).getVert (k0 + 1))
      have h1 := dist_adj_le S _ _ hadj
      omega
    have hp_memT : (P.walk j).getVert k0 ∈ T (rad i) := by
      have hp_sph : (P.walk j).getVert k0 ∈ sphere S 1 (rad i + 1) :=
        (mem_sphere_iff S hS 1 ((P.walk j).getVert k0) (rad i + 1)).mpr hk0_dist_eq
      have hp_C : (P.walk j).getVert k0 ∈ C (rad i) := by
        refine ⟨by omega, ?_⟩
        have htgt_C : P.tgt j ∈ C (rad i) :=
          hC_mono (le_of_lt hrad_i_lt_M) (P.tgt j) (Finset.mem_filter.mp (P.tgt_mem j)).2
        obtain ⟨_, w_tgt, hw_tgt⟩ := htgt_C
        obtain ⟨w_suf, hw_suf⟩ := exists_subwalk_getVert (P.walk j) k0 len hk0_le (le_refl _)
        let w_suf' : (cayleyGraph S).Walk (P.tgt j) ((P.walk j).getVert k0) :=
          w_suf.reverse.copy (SimpleGraph.Walk.getVert_length (P.walk j)) rfl
        refine ⟨w_tgt.append w_suf', fun x hx => ?_⟩
        rw [SimpleGraph.Walk.mem_support_append_iff] at hx
        rcases hx with hm | hm
        · exact hw_tgt x hm
        · have hm' : x ∈ w_suf.support := by
            have hcp : w_suf'.support = w_suf.reverse.support := SimpleGraph.Walk.support_copy _ _ _
            rw [hcp, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
            exact hm
          obtain ⟨r, hr1, hr2, rfl⟩ := hw_suf x hm'
          by_cases hreq : r = k0
          · rw [hreq, hk0_dist_eq]; omega
          · have := hgt_after r (by omega) hr2; omega
      simp only [T, Finset.mem_filter]
      exact ⟨hp_sph, hp_C⟩
    obtain ⟨w_pre, hw_pre⟩ := exists_subwalk_getVert (P.walk j) 0 k0 (Nat.zero_le _) hk0_le
    let w_pre' : (cayleyGraph S).Walk (P.src j) ((P.walk j).getVert k0) :=
      w_pre.copy (SimpleGraph.Walk.getVert_zero (P.walk j)) rfl
    refine ⟨(P.walk j).getVert k0, hp_memT, w_pre', fun z hz => ?_⟩
    have hz' : z ∈ w_pre.support := by
      have hcp : w_pre'.support = w_pre.support := SimpleGraph.Walk.support_copy _ _ _
      rwa [← hcp]
    obtain ⟨r, _, _, rfl⟩ := hw_pre z hz'
    exact SimpleGraph.Walk.getVert_mem_support _ _
  let D_max : ℕ :=
    max (rad M + 1) (Finset.univ.sup fun j : Fin K => (P.walk j).support.toFinset.sup ((cayleyGraph S).dist 1))
  let robberSpeed : ℕ := ballCard S D_max
  let R : ℕ := R₀ + 1
  have hrs_pos : 0 < robberSpeed := ballCard_pos S hS D_max
  have hR_pos : 0 < R := Nat.succ_pos _
  obtain ⟨strat, hstrat⟩ := hwin_all robberSpeed R hrs_pos hR_pos
  have hex_safe_path : ∀ pos : Fin k → G, ∃ j : Fin K,
      ∀ (l : Fin k) (z : G), z ∈ (P.walk j).support → copSpeed + reach < (cayleyGraph S).dist (pos l) z := by
    intro pos
    let U : Finset G := Finset.univ.biUnion (fun l : Fin k => ball S (pos l) (copSpeed + reach))
    have hU_card : U.card ≤ k * ballCard S (copSpeed + reach) := by
      calc U.card ≤ ∑ l : Fin k, (ball S (pos l) (copSpeed + reach)).card := Finset.card_biUnion_le
        _ = ∑ _ : Fin k, ballCard S (copSpeed + reach) :=
          Finset.sum_congr rfl fun l _ => card_ball S hS (pos l) (copSpeed + reach)
        _ = k * ballCard S (copSpeed + reach) := by simp
    by_contra hall
    push Not at hall
    have hwitU : ∀ j : Fin K, ∃ z ∈ U, z ∈ (P.walk j).support := by
      intro j
      obtain ⟨l, z, hz_supp, hz_le⟩ := hall j
      exact ⟨z, Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, (mem_ball_iff S hS _ _ _).mpr hz_le⟩, hz_supp⟩
    let f : Fin K → G := fun j => Classical.choose (hwitU j)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      have h1 := (Classical.choose_spec (hwitU j₁)).2
      have h2 := (Classical.choose_spec (hwitU j₂)).2
      exact P.disjoint j₁ j₂ hne (f j₁) h1 (heq ▸ h2)
    have hsub : Finset.univ.image f ⊆ U := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, _, rfl⟩ := hz
      exact (Classical.choose_spec (hwitU j)).1
    have hK_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hK_le
    omega
  have hex_open_shell : ∀ pos : Fin k → G, ∃ i : Fin M,
      ∀ (l : Fin k) (z : G), rad i.val < (cayleyGraph S).dist 1 z →
        (cayleyGraph S).dist 1 z ≤ rad (i.val + 1) → reach < (cayleyGraph S).dist (pos l) z := by
    intro pos
    let U : Finset G := Finset.univ.biUnion (fun l : Fin k => ball S (pos l) reach)
    have hU_card : U.card ≤ k * ballCard S reach := by
      calc U.card ≤ ∑ l : Fin k, (ball S (pos l) reach).card := Finset.card_biUnion_le
        _ = ∑ _ : Fin k, ballCard S reach :=
          Finset.sum_congr rfl fun l _ => card_ball S hS (pos l) reach
        _ = k * ballCard S reach := by simp
    refine Classical.byContradiction fun hall => ?_
    push Not at hall
    have hwitU : ∀ i : Fin M, ∃ z ∈ U, rad i.val < (cayleyGraph S).dist 1 z ∧
        (cayleyGraph S).dist 1 z ≤ rad (i.val + 1) := by
      intro i
      obtain ⟨l, z, hz1, hz2, hz_le⟩ := hall i
      exact ⟨z, Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, (mem_ball_iff S hS _ _ _).mpr hz_le⟩, hz1, hz2⟩
    let f : Fin M → G := fun i => Classical.choose (hwitU i)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 : rad i₁.val < (cayleyGraph S).dist 1 (f i₁) ∧
          (cayleyGraph S).dist 1 (f i₁) ≤ rad (i₁.val + 1) := (Classical.choose_spec (hwitU i₁)).2
      have h2 : rad i₂.val < (cayleyGraph S).dist 1 (f i₂) ∧
          (cayleyGraph S).dist 1 (f i₂) ≤ rad (i₂.val + 1) := (Classical.choose_spec (hwitU i₂)).2
      rw [← heq] at h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : rad (i₁.val + 1) ≤ rad i₂.val := hrad_mono (Nat.succ_le_of_lt hlt)
        omega
      · have hle : rad (i₂.val + 1) ≤ rad i₁.val := hrad_mono (Nat.succ_le_of_lt hgt)
        omega
    have hsub : Finset.univ.image f ⊆ U := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      exact (Classical.choose_spec (hwitU i)).1
    have hM_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hM_le
    omega
  have hbuild_move : ∀ (j₁ j₂ : Fin K) (i : Fin M),
      ∃ m : Move (cayleyGraph S),
        m.departure = P.src j₁ ∧ m.arrival = P.src j₂ ∧ m.walk.length ≤ robberSpeed ∧
        ∀ z ∈ m.walk.support,
          z ∈ (P.walk j₁).support ∨ z ∈ (P.walk j₂).support ∨
            (rad i.val < (cayleyGraph S).dist 1 z ∧ (cayleyGraph S).dist 1 z ≤ rad (i.val + 1)) := by
    intro j₁ j₂ i
    obtain ⟨p₁, hp₁, w₁, hw₁⟩ := hP_hit_T j₁ i
    obtain ⟨p₂, hp₂, w₂, hw₂⟩ := hP_hit_T j₂ i
    obtain ⟨w_mid, hw_mid⟩ := hnextRad_conn (rad i.val) p₁ hp₁ p₂ hp₂
    let w_raw : (cayleyGraph S).Walk (P.src j₁) (P.src j₂) := (w₁.append w_mid).append w₂.reverse
    let w_byp := w_raw.bypass
    have hsupp_ok : ∀ z ∈ w_byp.support,
        z ∈ (P.walk j₁).support ∨ z ∈ (P.walk j₂).support ∨
          (rad i.val < (cayleyGraph S).dist 1 z ∧ (cayleyGraph S).dist 1 z ≤ rad (i.val + 1)) := by
      intro z hz
      have hraw := SimpleGraph.Walk.support_bypass_subset_support w_raw hz
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
        SimpleGraph.Walk.support_reverse, List.mem_reverse] at hraw
      rcases hraw with (h1 | h2) | h3
      · exact Or.inl (hw₁ z h1)
      · exact Or.inr (Or.inr (hw_mid z h2))
      · exact Or.inr (Or.inl (hw₂ z h3))
    have hlen_le : w_byp.length ≤ robberSpeed := by
      have hsub : w_byp.support.toFinset ⊆ ball S 1 D_max := by
        intro z hz
        rw [mem_ball_iff S hS]
        rcases hsupp_ok z (List.mem_toFinset.mp hz) with h1 | h2 | ⟨_, h3⟩
        · have hs1 : (cayleyGraph S).dist 1 z ≤
              (P.walk j₁).support.toFinset.sup ((cayleyGraph S).dist 1) :=
            Finset.le_sup (f := (cayleyGraph S).dist 1) (List.mem_toFinset.mpr h1)
          have hs2 : (P.walk j₁).support.toFinset.sup ((cayleyGraph S).dist 1) ≤
              Finset.univ.sup (fun j : Fin K => (P.walk j).support.toFinset.sup ((cayleyGraph S).dist 1)) :=
            Finset.le_sup (f := fun j : Fin K => (P.walk j).support.toFinset.sup ((cayleyGraph S).dist 1))
              (Finset.mem_univ j₁)
          exact le_trans (le_trans hs1 hs2) (le_max_right _ _)
        · have hs1 : (cayleyGraph S).dist 1 z ≤
              (P.walk j₂).support.toFinset.sup ((cayleyGraph S).dist 1) :=
            Finset.le_sup (f := (cayleyGraph S).dist 1) (List.mem_toFinset.mpr h2)
          have hs2 : (P.walk j₂).support.toFinset.sup ((cayleyGraph S).dist 1) ≤
              Finset.univ.sup (fun j : Fin K => (P.walk j).support.toFinset.sup ((cayleyGraph S).dist 1)) :=
            Finset.le_sup (f := fun j : Fin K => (P.walk j).support.toFinset.sup ((cayleyGraph S).dist 1))
              (Finset.mem_univ j₂)
          exact le_trans (le_trans hs1 hs2) (le_max_right _ _)
        · have hleM : rad (i.val + 1) ≤ rad M := hrad_mono (Nat.succ_le_of_lt i.isLt)
          exact le_trans (le_trans h3 hleM) (le_trans (Nat.le_succ _) (le_max_left _ _))
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup w_raw.bypass_isPath.support_nodup,
        SimpleGraph.Walk.length_support, card_ball S hS] at hcard
      change w_byp.length + 1 ≤ robberSpeed at hcard
      omega
    exact ⟨⟨P.src j₁, P.src j₂, w_byp⟩, rfl, rfl, hlen_le, hsupp_ok⟩
  let j0 : Fin K := Classical.choose (hex_safe_path strat.initial)
  have hj0_safe : ∀ (l : Fin k) (z : G), z ∈ (P.walk j0).support →
      copSpeed + reach < (cayleyGraph S).dist (strat.initial l) z :=
    Classical.choose_spec (hex_safe_path strat.initial)
  let start : G := P.src j0
  let stepMove (hist : List (Move (cayleyGraph S))) (jt : Fin K) :
      Move (cayleyGraph S) × Fin K :=
    let arr : Fin k → G := fun l => (strat.move start hist l).arrival
    let j_next : Fin K := Classical.choose (hex_safe_path arr)
    let i_open : Fin M := Classical.choose (hex_open_shell arr)
    (Classical.choose (hbuild_move jt j_next i_open), j_next)
  let play : ℕ → List (Move (cayleyGraph S)) × Fin K :=
    Nat.rec ([], j0) fun _ prev =>
      let res := stepMove prev.1 prev.2
      (prev.1 ++ [res.1], res.2)
  let robber : ℕ → Move (cayleyGraph S) := fun t => (stepMove (play t).1 (play t).2).1
  have hplay_hist : ∀ t : ℕ, (play t).1 = (List.range t).map robber := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton]
      change (play t).1 ++ [robber t] = _
      rw [ih]
  have hplay_pos : ∀ t : ℕ, position start robber t = P.src (play t).2 := by
    intro t
    induction t with
    | zero => rfl
    | succ t _ =>
      change (robber t).arrival = P.src (stepMove (play t).1 (play t).2).2
      dsimp only [robber, stepMove]
      exact (Classical.choose_spec (hbuild_move (play t).2 _ _)).2.1
  have hrob_legal : LegalMoves robberSpeed start robber := by
    intro t
    rw [hplay_pos t]
    dsimp only [robber, stepMove]
    have hsp := Classical.choose_spec (hbuild_move (play t).2
      (Classical.choose (hex_safe_path (fun l => (strat.move start (play t).1 l).arrival)))
      (Classical.choose (hex_open_shell (fun l => (strat.move start (play t).1 l).arrival))))
    exact ⟨hsp.1, hsp.2.2.1⟩
  obtain ⟨hcops_legal, hwin⟩ := hstrat start robber hrob_legal
  let cops : Fin k → ℕ → Move (cayleyGraph S) :=
    fun l t => strat.move start ((List.range t).map robber) l
  have hsafe_t : ∀ t : ℕ, ∀ (l : Fin k) (z : G), z ∈ (P.walk (play t).2).support →
      copSpeed + reach < (cayleyGraph S).dist (position (strat.initial l) (cops l) t) z := by
    intro t
    cases t with
    | zero => exact hj0_safe
    | succ t =>
      intro l z hz
      have hpos_eq : position (strat.initial l) (cops l) (t + 1) =
          (strat.move start (play t).1 l).arrival := by
        change (cops l t).arrival = _
        simp only [cops, hplay_hist t]
      rw [hpos_eq]
      exact Classical.choose_spec (hex_safe_path (fun l' => (strat.move start (play t).1 l').arrival)) l z hz
  rcases hwin with hcap | hdef
  · obtain ⟨t, l, ⟨x, hx_supp, hx_le⟩ | ⟨x, hx_supp, hx_le⟩⟩ := hcap
    · have hdist_cop : (cayleyGraph S).dist (position (strat.initial l) (cops l) t) x ≤ copSpeed := by
        have h13 : (cayleyGraph S).dist (cops l t).departure x ≤ copSpeed :=
          le_trans (dist_le_of_mem_support S (cops l t).walk hx_supp) (hcops_legal l t).2
        have h2 : (cops l t).departure = position (strat.initial l) (cops l) t := (hcops_legal l t).1
        rw [← h2]
        exact h13
      have hmem_pos : position start robber t ∈ (P.walk (play t).2).support := by
        rw [hplay_pos t]; exact SimpleGraph.Walk.start_mem_support _
      have hsafe := hsafe_t t l (position start robber t) hmem_pos
      have htri := dist_triangle S hS (position (strat.initial l) (cops l) t) x (position start robber t)
      omega
    · have harr_eq : (cops l t).arrival = (strat.move start (play t).1 l).arrival := by
        simp only [cops, hplay_hist t]
      let arr : Fin k → G := fun l' => (strat.move start (play t).1 l').arrival
      have hmem := (Classical.choose_spec (hbuild_move (play t).2
        (Classical.choose (hex_safe_path arr)) (Classical.choose (hex_open_shell arr)))).2.2.2 x hx_supp
      rw [harr_eq] at hx_le
      change (cayleyGraph S).dist (arr l) x ≤ reach at hx_le
      rcases hmem with h1 | h2 | ⟨h3a, h3b⟩
      · have hsafe := hsafe_t t l x h1
        have hstep : (cayleyGraph S).dist (position (strat.initial l) (cops l) t) (arr l) ≤ copSpeed := by
          have ha13 : (cayleyGraph S).dist (cops l t).departure (cops l t).arrival ≤ copSpeed :=
            le_trans (dist_le_of_mem_support S (cops l t).walk (SimpleGraph.Walk.end_mem_support _)) (hcops_legal l t).2
          have ha2 : (cops l t).departure = position (strat.initial l) (cops l) t := (hcops_legal l t).1
          rw [← ha2]
          change (cayleyGraph S).dist (cops l t).departure (strat.move start (play t).1 l).arrival ≤ copSpeed
          rw [← harr_eq]
          exact ha13
        have htri := dist_triangle S hS (position (strat.initial l) (cops l) t) (arr l) x
        omega
      · have hsafe := Classical.choose_spec (hex_safe_path arr) l x h2
        omega
      · have hopen := Classical.choose_spec (hex_open_shell arr) l x h3a h3b
        omega
  · obtain ⟨T0, hT0⟩ := hdef
    have hdep_supp : (robber T0).departure ∈ (robber T0).walk.support :=
      SimpleGraph.Walk.start_mem_support _
    have hgt := hT0 T0 (le_refl T0) (robber T0).departure hdep_supp
    have hdep_eq : (robber T0).departure = P.src (play T0).2 := by
      rw [(hrob_legal T0).1, hplay_pos T0]
    rw [hdep_eq] at hgt
    have hdist_src : (cayleyGraph S).dist 1 (P.src (play T0).2) = R₀ + 1 := P.src_mem (play T0).2
    omega

end NoBottleneck

end OMA.WeakCopDichotomy

/-! ### Section 6: Main Theorem -/

theorem OMA.solution : OMA.R_arxiv_2502_04540_R1.H1 := by
  intro G _ _ S hS
  classical
  by_cases hB : ∃ Δ : ℕ, OMA.WeakCopDichotomy.Bottleneck S Δ
  · obtain ⟨Δ, hΔ⟩ := hB
    exact Or.inl (OMA.WeakCopDichotomy.bottleneck_implies_weakWin_one S hS hΔ)
  · push Not at hB
    exact Or.inr (OMA.WeakCopDichotomy.no_bottleneck_implies_no_weakWin S hS hB)
