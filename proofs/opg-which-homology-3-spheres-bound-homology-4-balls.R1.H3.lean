-- Credit: @longvvy
import OMAReductions.R_opg_which_homology_3_spheres_bound_homology_4_balls_R1

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Metric Set Topology

namespace H3Proof

/-! ## Section 1: Standard simplices and concrete singular chains over `[CommRing R]` -/

abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

noncomputable def faceFun {n : ℕ} (i : Fin (n + 2)) : Δ n → Δ (n + 1) :=
  stdSimplex.map (Fin.succAbove i)

noncomputable def faceMap {n : ℕ} (i : Fin (n + 2)) : C(Δ n, Δ (n + 1)) :=
  ⟨faceFun i, stdSimplex.continuous_map _⟩

lemma succAbove_succAbove_le {n : ℕ} {i j : Fin (n + 2)} (h : i.val ≤ j.val) (t : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove t) = i.castSucc.succAbove (j.succAbove t) := by
  ext
  have hi := i.isLt
  have hj := j.isLt
  have ht := t.isLt
  by_cases h1 : t.castSucc < i
  · have h1v : t.val < i.val := h1
    have h2 : t.castSucc < j := by show t.val < j.val; omega
    have h3 : t.castSucc.castSucc < j.succ := by show t.val < j.val + 1; omega
    have h4 : t.castSucc.castSucc < i.castSucc := by show t.val < i.val; omega
    simp [Fin.succAbove, h1, h2, h3, h4]
  · have h1v : i.val ≤ t.val := not_lt.mp h1
    by_cases h2 : t.castSucc < j
    · have h2v : t.val < j.val := h2
      have h3 : t.succ.castSucc < j.succ := by show t.val + 1 < j.val + 1; omega
      have h4 : ¬ t.castSucc.castSucc < i.castSucc := by show ¬ t.val < i.val; omega
      simp [Fin.succAbove, h1, h2, h4]
    · have h2v : j.val ≤ t.val := not_lt.mp h2
      have h3 : ¬ t.succ.castSucc < j.succ := by show ¬ t.val + 1 < j.val + 1; omega
      have h4 : ¬ t.succ.castSucc < i.castSucc := by show ¬ t.val + 1 < i.val; omega
      have h5 : ¬ t.castSucc.succ < i.castSucc := by show ¬ t.val + 1 < i.val; omega
      simp [Fin.succAbove, h1, h2, h5]

lemma mem_support_mapDomain_of_inj {α β R : Type*} [Semiring R] {f : α → β}
    {x : α →₀ R} {b : β} (hb : b ∈ (Finsupp.mapDomain f x).support) :
    ∃ a ∈ x.support, f a = b := by
  classical
  have := Finsupp.mapDomain_support hb
  simpa only [Finset.mem_image] using this

lemma faceMap_comp_faceMap {n : ℕ} {i j : Fin (n + 2)} (h : i.val ≤ j.val) :
    (faceMap (n := n + 1) j.succ).comp (faceMap (n := n) i) =
    (faceMap (n := n + 1) i.castSucc).comp (faceMap (n := n) j) := by
  ext s k
  change stdSimplex.map (Fin.succAbove j.succ) (stdSimplex.map (Fin.succAbove i) s) k =
         stdSimplex.map (Fin.succAbove i.castSucc) (stdSimplex.map (Fin.succAbove j) s) k
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun φ => (stdSimplex.map φ s) k) (funext (succAbove_succAbove_le h))

lemma faceMap_apply_eq_sum {n : ℕ} (i : Fin (n + 2)) (s : Δ n) (j : Fin (n + 2)) :
    faceMap i s j = ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) => i.succAbove u = j), s u := by
  change FunOnFinite.linearMap ℝ ℝ (Fin.succAbove i) s j = _
  simp [FunOnFinite.linearMap_apply_apply]

abbrev SC (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) := C(Δ n, X) →₀ R

noncomputable def sFace {X : Type} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : C(Δ (n + 1), X)) : C(Δ n, X) :=
  σ.comp (faceMap i)

lemma sFace_sFace {X : Type} [TopologicalSpace X] {n : ℕ} (σ : C(Δ (n + 2), X))
    {i j : Fin (n + 2)} (h : i.val ≤ j.val) :
    sFace i (sFace j.succ σ) = sFace j (sFace i.castSucc σ) := by
  ext s
  change σ ((faceMap j.succ).comp (faceMap i) s) = σ ((faceMap i.castSucc).comp (faceMap j) s)
  rw [faceMap_comp_faceMap h]

noncomputable def bdry (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ) :
    SC R X (n + 1) →ₗ[R] SC R X n :=
  Finsupp.linearCombination R fun σ =>
    ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (sFace i σ) (1 : R)

@[simp]
lemma bdry_single (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : C(Δ (n + 1), X)) :
    bdry R n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (sFace i σ) (1 : R) := by
  simp [bdry]

lemma sum_pair_split {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin (n + 3) → Fin (n + 2) → M) :
    ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f j i =
    ∑ p : Fin (n + 2) × Fin (n + 2),
      if p.1.val ≤ p.2.val then f p.2.succ p.1 + f p.1.castSucc p.2 else 0 := by
  rw [show (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f j i) =
      (∑ p : Fin (n + 3) × Fin (n + 2), f p.1 p.2) from
        (Fintype.sum_prod_type (fun p : Fin (n + 3) × Fin (n + 2) => f p.1 p.2)).symm]
  let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => p.2.val < p.1.val)
  let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
  have hpart : (∑ p : Fin (n + 3) × Fin (n + 2), f p.1 p.2) =
      ∑ p ∈ S₁, f p.1 p.2 + ∑ p ∈ S₂, f p.1 p.2 := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega)]
    congr 1; ext p; simp [lt_or_ge]
  rw [hpart]
  have h1 : ∑ p ∈ S₁, f p.1 p.2 =
      ∑ p : Fin (n + 2) × Fin (n + 2), if p.1.val ≤ p.2.val then f p.2.succ p.1 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => (p.2, p.1.pred (by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        intro h; rw [h] at hp; simp at hp))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.val_pred]; omega
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by simpa using congrArg Fin.succ heq.2) heq.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2.succ, q.1), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
      · ext <;> simp
    · intro p _; simp
  have h2 : ∑ p ∈ S₂, f p.1 p.2 =
      ∑ p : Fin (n + 2) × Fin (n + 2), if p.1.val ≤ p.2.val then f p.1.castSucc p.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => (p.1.castPred (by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        intro h; rw [h] at hp; simp at hp; omega), p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.coe_castPred]; exact hp
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by simpa using congrArg Fin.castSucc heq.1) heq.2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.1.castSucc, q.2), ?_, ?_⟩
      · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]; exact hq
      · ext <;> simp
    · intro p _; simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

lemma bdry_bdry (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SC R X (n + 2)) :
    bdry R n (bdry R (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ (1 : R) by simp, map_smul, map_smul]
    suffices bdry R n (bdry R (n + 1) (Finsupp.single σ 1)) = 0 by
      simpa [this] using congrArg (c • ·) this
    simp only [bdry_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [sum_pair_split]
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hle
    · rw [sFace_sFace σ hle, Fin.val_succ, Fin.val_castSucc, ← add_smul]
      have hsign : (-1 : R) ^ (p.2.val + 1) * (-1 : R) ^ p.1.val +
          (-1 : R) ^ p.1.val * (-1 : R) ^ p.2.val = 0 := by ring
      rw [hsign, zero_smul]
    · rfl

noncomputable def pushSC (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) : SC R X n →ₗ[R] SC R Y n :=
  Finsupp.lmapDomain R R (fun σ => f.comp σ)

@[simp]
lemma pushSC_single (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : C(Δ n, X)) (c : R) :
    pushSC R f n (Finsupp.single σ c) = Finsupp.single (f.comp σ) c := by
  simp [pushSC]

@[simp]
lemma pushSC_id (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ) (x : SC R X n) :
    pushSC R (ContinuousMap.id X) n x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c => simp

lemma pushSC_comp (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : SC R X n) :
    pushSC R g n (pushSC R f n x) = pushSC R (g.comp f) n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c => simp [ContinuousMap.comp_assoc]

lemma bdry_pushSC (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : SC R X (n + 1)) :
    bdry R n (pushSC R f (n + 1) x) = pushSC R f n (bdry R n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ (1 : R) by simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [pushSC_single, bdry_single, map_sum, map_smul]
    rfl

lemma pushSC_injective (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (pushSC R f n) :=
  Finsupp.mapDomain_injective fun σ₁ σ₂ h => by
    ext s; exact hf (DFunLike.congr_fun h s)

noncomputable def aug (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] :
    SC R X 0 →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => (1 : R)

@[simp]
lemma aug_single (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (σ : C(Δ 0, X)) :
    aug R (Finsupp.single σ 1) = 1 := by
  simp [aug]

@[simp]
lemma aug_pushSC (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : SC R X 0) :
    aug R (pushSC R f 0 x) = aug R x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul]
    simp only [pushSC_single, aug_single, map_smul, smul_eq_mul, mul_one]

lemma aug_bdry (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (x : SC R X 1) :
    aug R (bdry R 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul]
    simp [Fin.sum_univ_two]

/-! ## Section 1b: Elementary `ℕ`-graded chain complexes and homology over `R` -/

structure ChCpx (R : Type) [CommRing R] where
  X : ℕ → Type
  [addComm : ∀ q, AddCommGroup (X q)]
  [mod : ∀ q, Module R (X q)]
  d : ∀ q, X (q + 1) →ₗ[R] X q
  d_comp_d : ∀ q x, d q (d (q + 1) x) = 0

namespace ChCpx

variable {R : Type} [CommRing R]

instance instAddCommGroupChCpx (C : ChCpx R) (q : ℕ) : AddCommGroup (C.X q) := C.addComm q
instance instModuleChCpx (C : ChCpx R) (q : ℕ) : Module R (C.X q) := C.mod q

def cycles (C : ChCpx R) : ∀ q, Submodule R (C.X q)
  | 0 => ⊤
  | q + 1 => LinearMap.ker (C.d q)

def bdries (C : ChCpx R) (q : ℕ) : Submodule R (C.X q) :=
  LinearMap.range (C.d q)

lemma bdries_le_cycles (C : ChCpx R) (q : ℕ) : C.bdries q ≤ C.cycles q := by
  cases q with
  | zero => exact le_top
  | succ q =>
    rintro _ ⟨x, rfl⟩
    exact C.d_comp_d q x

abbrev Hom (C : ChCpx R) (q : ℕ) : Type :=
  (C.cycles q) ⧸ (C.bdries q).comap (C.cycles q).subtype

def mkHom (C : ChCpx R) {q : ℕ} (z : C.X q) (hz : z ∈ C.cycles q) : C.Hom q :=
  Submodule.Quotient.mk ⟨z, hz⟩

lemma mkHom_eq_zero_iff (C : ChCpx R) {q : ℕ} (z : C.X q) (hz : z ∈ C.cycles q) :
    C.mkHom z hz = 0 ↔ z ∈ C.bdries q := by
  exact Submodule.Quotient.mk_eq_zero ((C.bdries q).comap (C.cycles q).subtype)

lemma mkHom_surj (C : ChCpx R) (q : ℕ) :
    ∀ α : C.Hom q, ∃ (z : C.X q) (hz : z ∈ C.cycles q), C.mkHom z hz = α := by
  intro α
  induction α using Submodule.Quotient.induction_on with
  | H z => exact ⟨z.1, z.2, rfl⟩

lemma mkHom_eq_iff (C : ChCpx R) {q : ℕ} {z₁ z₂ : C.X q}
    (hz₁ : z₁ ∈ C.cycles q) (hz₂ : z₂ ∈ C.cycles q) :
    C.mkHom z₁ hz₁ = C.mkHom z₂ hz₂ ↔ z₁ - z₂ ∈ C.bdries q := by
  rw [← sub_eq_zero]
  have : C.mkHom z₁ hz₁ - C.mkHom z₂ hz₂ = C.mkHom (z₁ - z₂) (Submodule.sub_mem _ hz₁ hz₂) := rfl
  rw [this, mkHom_eq_zero_iff]

lemma mkHom_add (C : ChCpx R) {q : ℕ} {z₁ z₂ : C.X q}
    (hz₁ : z₁ ∈ C.cycles q) (hz₂ : z₂ ∈ C.cycles q) :
    C.mkHom (z₁ + z₂) (Submodule.add_mem _ hz₁ hz₂) = C.mkHom z₁ hz₁ + C.mkHom z₂ hz₂ := rfl

lemma mkHom_sub (C : ChCpx R) {q : ℕ} {z₁ z₂ : C.X q}
    (hz₁ : z₁ ∈ C.cycles q) (hz₂ : z₂ ∈ C.cycles q) :
    C.mkHom (z₁ - z₂) (Submodule.sub_mem _ hz₁ hz₂) = C.mkHom z₁ hz₁ - C.mkHom z₂ hz₂ := rfl

structure Map (C D : ChCpx R) where
  f : ∀ q, C.X q →ₗ[R] D.X q
  comm : ∀ q x, D.d q (f (q + 1) x) = f q (C.d q x)

namespace Map

lemma ext {C D : ChCpx R} {φ ψ : Map C D} (h : ∀ q x, φ.f q x = ψ.f q x) : φ = ψ := by
  cases φ with | mk f1 c1 =>
  cases ψ with | mk f2 c2 =>
  have hf : f1 = f2 := funext fun q => LinearMap.ext (h q)
  subst hf; rfl

def id (C : ChCpx R) : Map C C := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

def comp {C D E : ChCpx R} (g : Map D E) (f : Map C D) : Map C E :=
  ⟨fun q => (g.f q).comp (f.f q), fun q x => by simp [g.comm, f.comm]⟩

lemma maps_cycles {C D : ChCpx R} (φ : Map C D) {q : ℕ} {z : C.X q} (hz : z ∈ C.cycles q) :
    φ.f q z ∈ D.cycles q := by
  cases q with
  | zero => trivial
  | succ q =>
    change D.d q (φ.f (q + 1) z) = 0
    rw [φ.comm, show C.d q z = 0 from hz, map_zero]

lemma maps_bdries {C D : ChCpx R} (φ : Map C D) {q : ℕ} {z : C.X q} (hz : z ∈ C.bdries q) :
    φ.f q z ∈ D.bdries q := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨φ.f (q + 1) w, φ.comm q w⟩

def hom {C D : ChCpx R} (φ : Map C D) (q : ℕ) : C.Hom q →ₗ[R] D.Hom q :=
  Submodule.mapQ ((C.bdries q).comap (C.cycles q).subtype)
    ((D.bdries q).comap (D.cycles q).subtype)
    ((φ.f q).restrict fun _ hz => φ.maps_cycles hz)
    (fun _ hx => φ.maps_bdries hx)

@[simp]
lemma hom_mk {C D : ChCpx R} (φ : Map C D) {q : ℕ} (z : C.X q) (hz : z ∈ C.cycles q) :
    φ.hom q (C.mkHom z hz) = D.mkHom (φ.f q z) (φ.maps_cycles hz) := rfl

lemma hom_id (C : ChCpx R) (q : ℕ) : (Map.id C).hom q = LinearMap.id := by
  apply LinearMap.ext; intro α; obtain ⟨z, hz, rfl⟩ := C.mkHom_surj q α; rfl

lemma hom_comp {C D E : ChCpx R} (g : Map D E) (f : Map C D) (q : ℕ) :
    (g.comp f).hom q = (g.hom q).comp (f.hom q) := by
  apply LinearMap.ext; intro α; obtain ⟨z, hz, rfl⟩ := C.mkHom_surj q α; rfl

def IsQuasiIso {C D : ChCpx R} (φ : Map C D) : Prop :=
  ∀ q, Function.Bijective (φ.hom q)

lemma IsQuasiIso.id (C : ChCpx R) : (Map.id C).IsQuasiIso := by
  intro q; rw [hom_id]; exact Function.bijective_id

lemma IsQuasiIso.comp {C D E : ChCpx R} {g : Map D E} {f : Map C D}
    (hg : g.IsQuasiIso) (hf : f.IsQuasiIso) : (g.comp f).IsQuasiIso := by
  intro q; rw [hom_comp]; exact (hg q).comp (hf q)

lemma IsQuasiIso.of_comp_left {C D E : ChCpx R} {g : Map D E} {f : Map C D}
    (hgf : (g.comp f).IsQuasiIso) (hg : g.IsQuasiIso) : f.IsQuasiIso := by
  intro q
  have h := hgf q
  rw [hom_comp] at h
  exact (Function.Bijective.of_comp_iff' (hg q) _).mp h

lemma IsQuasiIso.of_comp_right {C D E : ChCpx R} {g : Map D E} {f : Map C D}
    (hgf : (g.comp f).IsQuasiIso) (hf : f.IsQuasiIso) : g.IsQuasiIso := by
  intro q
  have h := hgf q
  rw [hom_comp] at h
  exact (Function.Bijective.of_comp_iff _ (hf q)).mp h

/-- Chain homotopy between `φ` and `ψ`: `d h + h d = φ - ψ`. -/
structure Homotopy {C D : ChCpx R} (φ ψ : Map C D) where
  h : ∀ q, C.X q →ₗ[R] D.X (q + 1)
  eq_zero : ∀ x, D.d 0 (h 0 x) = φ.f 0 x - ψ.f 0 x
  eq_succ : ∀ q x, D.d (q + 1) (h (q + 1) x) + h q (C.d q x) = φ.f (q + 1) x - ψ.f (q + 1) x

lemma hom_eq_of_homotopy {C D : ChCpx R} {φ ψ : Map C D} (H : Homotopy φ ψ) (q : ℕ) :
    φ.hom q = ψ.hom q := by
  apply LinearMap.ext; intro α
  obtain ⟨z, hz, rfl⟩ := C.mkHom_surj q α
  rw [hom_mk, hom_mk, mkHom_eq_iff]
  cases q with
  | zero => exact ⟨H.h 0 z, H.eq_zero z⟩
  | succ q =>
    refine ⟨H.h (q + 1) z, ?_⟩
    have := H.eq_succ q z
    rw [show C.d q z = 0 from hz, map_zero, add_zero] at this
    exact this

lemma isQuasiIso_of_homotopyEquiv {C D : ChCpx R} (φ : Map C D) (ψ : Map D C)
    (h1 : Homotopy (ψ.comp φ) (Map.id C)) (h2 : Homotopy (φ.comp ψ) (Map.id D)) :
    φ.IsQuasiIso := by
  intro q
  have hc1 : (ψ.hom q).comp (φ.hom q) = LinearMap.id := by
    rw [← hom_comp, hom_eq_of_homotopy h1, hom_id]
  have hc2 : (φ.hom q).comp (ψ.hom q) = LinearMap.id := by
    rw [← hom_comp, hom_eq_of_homotopy h2, hom_id]
  exact ⟨Function.HasLeftInverse.injective ⟨ψ.hom q, fun x => by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hc1 x⟩,
    Function.HasRightInverse.surjective ⟨ψ.hom q, fun x => by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hc2 x⟩⟩

end Map

/-- Quotient of a chain complex by a subcomplex (image of an injective chain map). -/
abbrev Quot (C A : ChCpx R) (i : Map A C) : ChCpx R where
  X q := C.X q ⧸ LinearMap.range (i.f q)
  d q := Submodule.mapQ (LinearMap.range (i.f (q + 1))) (LinearMap.range (i.f q)) (C.d q)
    (by rintro _ ⟨a, rfl⟩; exact ⟨A.d q a, (i.comm q a).symm⟩)
  d_comp_d q x := by
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      change Submodule.Quotient.mk (C.d q (C.d (q + 1) c)) = 0
      rw [C.d_comp_d]; rfl

def mkQuot {C A : ChCpx R} (i : Map A C) : Map C (Quot C A i) where
  f q := Submodule.mkQ (LinearMap.range (i.f q))
  comm _ _ := rfl

lemma quot_d_mk {C A : ChCpx R} (i : Map A C) (q : ℕ) (c : C.X (q + 1)) :
    (Quot C A i).d q ((mkQuot i).f (q + 1) c) = (mkQuot i).f q (C.d q c) := rfl

lemma quot_mk_eq_zero_iff {C A : ChCpx R} (i : Map A C) (q : ℕ) (c : C.X q) :
    (mkQuot i).f q c = 0 ↔ c ∈ LinearMap.range (i.f q) :=
  Submodule.Quotient.mk_eq_zero _

lemma quot_mk_surj {C A : ChCpx R} (i : Map A C) (q : ℕ) (x : (Quot C A i).X q) :
    ∃ c : C.X q, (mkQuot i).f q c = x :=
  Submodule.Quotient.mk_surjective _ x

/-- Induced map on quotients from a strictly commutative square of chain maps. -/
def quotMap {A B C D : ChCpx R} {i : Map A B} {j : Map C D}
    (f : Map A C) (g : Map B D) (hcomm : ∀ q a, g.f q (i.f q a) = j.f q (f.f q a)) :
    Map (Quot B A i) (Quot D C j) where
  f q := Submodule.mapQ (LinearMap.range (i.f q)) (LinearMap.range (j.f q)) (g.f q)
    (by rintro _ ⟨a, rfl⟩; exact ⟨f.f q a, (hcomm q a).symm⟩)
  comm q x := by
    obtain ⟨b, rfl⟩ := quot_mk_surj i (q + 1) x
    change (mkQuot j).f q (D.d q (g.f (q + 1) b)) = (mkQuot j).f q (g.f q (B.d q b))
    rw [g.comm]

lemma lift_bdry_mem_range {A C : ChCpx R} (i : Map A C) (q : ℕ)
    (x : (Quot C A i).cycles (q + 1)) (c : C.X (q + 1)) (hc : (mkQuot i).f (q + 1) c = x.1) :
    C.d q c ∈ LinearMap.range (i.f q) := by
  have hx : (Quot C A i).d q x.1 = 0 := x.2
  rw [← hc, quot_d_mk, quot_mk_eq_zero_iff] at hx
  exact hx

lemma a_cycle_of_lift {A C : ChCpx R} (i : Map A C) (hi : ∀ q, Function.Injective (i.f q))
    {q : ℕ} (c : C.X (q + 1)) (a : A.X q) (ha : i.f q a = C.d q c) : a ∈ A.cycles q := by
  cases q with
  | zero => trivial
  | succ q' =>
    change A.d q' a = 0
    apply hi q'
    rw [map_zero, ← i.comm, ha, C.d_comp_d]

/-- Connecting homomorphism `δ : H_{q+1}(C / A) →ₗ[R] H_q(A)` for an injective chain map `i : A → C`. -/
noncomputable def delta {A C : ChCpx R} (i : Map A C) (hi : ∀ q, Function.Injective (i.f q))
    (q : ℕ) : (Quot C A i).Hom (q + 1) →ₗ[R] A.Hom q :=
  let liftVal (x : (Quot C A i).cycles (q + 1)) : A.X q :=
    Classical.choose (lift_bdry_mem_range i q x
      (Classical.choose (quot_mk_surj i (q + 1) x.1))
      (Classical.choose_spec (quot_mk_surj i (q + 1) x.1)))
  have hliftVal : ∀ x : (Quot C A i).cycles (q + 1),
      i.f q (liftVal x) = C.d q (Classical.choose (quot_mk_surj i (q + 1) x.1)) :=
    fun x => Classical.choose_spec (lift_bdry_mem_range i q x
      (Classical.choose (quot_mk_surj i (q + 1) x.1))
      (Classical.choose_spec (quot_mk_surj i (q + 1) x.1)))
  have hlift_spec : ∀ (x : (Quot C A i).cycles (q + 1)) (c : C.X (q + 1)) (a : A.X q)
      (hc : (mkQuot i).f (q + 1) c = x.1) (ha : i.f q a = C.d q c),
      A.mkHom (liftVal x) (a_cycle_of_lift i hi _ _ (hliftVal x)) =
      A.mkHom a (a_cycle_of_lift i hi c a ha) := by
    intro x c a hc ha
    set c₀ := Classical.choose (quot_mk_surj i (q + 1) x.1)
    have hc₀ : (mkQuot i).f (q + 1) c₀ = x.1 := Classical.choose_spec (quot_mk_surj i (q + 1) x.1)
    have hdiff : c₀ - c ∈ LinearMap.range (i.f (q + 1)) :=
      (quot_mk_eq_zero_iff i (q + 1) (c₀ - c)).mp (by rw [map_sub, hc₀, hc, sub_self])
    obtain ⟨b, hb⟩ := hdiff
    rw [mkHom_eq_iff]
    exact ⟨b, hi q (by rw [map_sub, hliftVal x, ha, ← map_sub, ← hb, i.comm])⟩
  let f : (Quot C A i).cycles (q + 1) →ₗ[R] A.Hom q :=
    { toFun := fun x => A.mkHom (liftVal x) (a_cycle_of_lift i hi _ _ (hliftVal x))
      map_add' := fun x y => by
        obtain ⟨cx, hcx⟩ := quot_mk_surj i (q + 1) x.1
        obtain ⟨cy, hcy⟩ := quot_mk_surj i (q + 1) y.1
        obtain ⟨ax, hax⟩ := lift_bdry_mem_range i q x cx hcx
        obtain ⟨ay, hay⟩ := lift_bdry_mem_range i q y cy hcy
        rw [hlift_spec x cx ax hcx hax, hlift_spec y cy ay hcy hay,
            hlift_spec (x + y) (cx + cy) (ax + ay)
              (by rw [map_add, hcx, hcy]; rfl) (by rw [map_add, map_add, hax, hay])]
        rfl
      map_smul' := fun r x => by
        obtain ⟨cx, hcx⟩ := quot_mk_surj i (q + 1) x.1
        obtain ⟨ax, hax⟩ := lift_bdry_mem_range i q x cx hcx
        rw [hlift_spec x cx ax hcx hax,
            hlift_spec (r • x) (r • cx) (r • ax)
              (by rw [map_smul, hcx]; rfl) (by rw [map_smul, map_smul, hax])]
        rfl }
  Submodule.liftQ _ f (by
    rintro ⟨x, hx⟩ hbdry
    obtain ⟨w, hw⟩ := hbdry
    obtain ⟨c, hc⟩ := quot_mk_surj i (q + 2) w
    have hcx : (mkQuot i).f (q + 1) (C.d (q + 1) c) = x := by
      rw [← quot_d_mk, hc, hw]; rfl
    change A.mkHom (liftVal ⟨x, hx⟩) (a_cycle_of_lift i hi _ _ (hliftVal ⟨x, hx⟩)) = 0
    rw [hlift_spec ⟨x, hx⟩ (C.d (q + 1) c) 0 hcx (by rw [map_zero, C.d_comp_d])]
    rfl)

lemma delta_mk {A C : ChCpx R} (i : Map A C) (hi : ∀ q, Function.Injective (i.f q))
    (q : ℕ) (c : C.X (q + 1)) (a : A.X q) (ha : i.f q a = C.d q c) :
    let hcyc : (mkQuot i).f (q + 1) c ∈ (Quot C A i).cycles (q + 1) := by
      change (Quot C A i).d q ((mkQuot i).f (q + 1) c) = 0
      rw [quot_d_mk, quot_mk_eq_zero_iff]; exact ⟨a, ha⟩
    delta i hi q ((Quot C A i).mkHom ((mkQuot i).f (q + 1) c) hcyc) =
      A.mkHom a (a_cycle_of_lift i hi c a ha) := by
  intro hcyc
  set c₀ := Classical.choose (quot_mk_surj i (q + 1) ((mkQuot i).f (q + 1) c))
  have hc₀ : (mkQuot i).f (q + 1) c₀ = (mkQuot i).f (q + 1) c :=
    Classical.choose_spec (quot_mk_surj i (q + 1) ((mkQuot i).f (q + 1) c))
  have ha₀ : i.f q (Classical.choose (lift_bdry_mem_range i q ⟨(mkQuot i).f (q + 1) c, hcyc⟩ c₀ hc₀)) =
      C.d q c₀ :=
    Classical.choose_spec (lift_bdry_mem_range i q ⟨(mkQuot i).f (q + 1) c, hcyc⟩ c₀ hc₀)
  have hdiff : c₀ - c ∈ LinearMap.range (i.f (q + 1)) :=
    (quot_mk_eq_zero_iff i (q + 1) (c₀ - c)).mp (by rw [map_sub, hc₀, sub_self])
  obtain ⟨b, hb⟩ := hdiff
  unfold delta
  refine (mkHom_eq_iff A _ _).mpr ⟨b, hi q ?_⟩
  rw [map_sub, ha₀, ha, ← map_sub, ← hb, i.comm]

/-- Naturality of `delta` with respect to a strictly commutative square. -/
lemma delta_natural {A B C D : ChCpx R} {i : Map A B} {j : Map C D}
    (hi : ∀ q, Function.Injective (i.f q)) (hj : ∀ q, Function.Injective (j.f q))
    (f : Map A C) (g : Map B D) (hcomm : ∀ q a, g.f q (i.f q a) = j.f q (f.f q a))
    (q : ℕ) (α : (Quot B A i).Hom (q + 1)) :
    f.hom q (delta i hi q α) = delta j hj q ((quotMap f g hcomm).hom (q + 1) α) := by
  obtain ⟨x, hx, rfl⟩ := (Quot B A i).mkHom_surj (q + 1) α
  obtain ⟨b, hb⟩ := quot_mk_surj i (q + 1) x
  obtain ⟨a, ha⟩ := lift_bdry_mem_range i q ⟨x, hx⟩ b hb
  subst hb
  rw [delta_mk i hi q b a ha, Map.hom_mk, Map.hom_mk]
  have hgd : j.f q (f.f q a) = D.d q (g.f (q + 1) b) := by rw [← hcomm, ha, g.comm]
  exact (delta_mk j hj q (g.f (q + 1) b) (f.f q a) hgd).symm

/-- Exactness of the pair long exact sequence. -/
lemma exact_pair_A {A C : ChCpx R} (i : Map A C) (hi : ∀ q, Function.Injective (i.f q)) (q : ℕ) :
    Function.Exact (delta i hi q) (i.hom q) := by
  intro α
  obtain ⟨a, ha, rfl⟩ := A.mkHom_surj q α
  constructor
  · intro h0
    rw [Map.hom_mk, mkHom_eq_zero_iff] at h0
    obtain ⟨c, hc⟩ := h0
    have hcyc : (mkQuot i).f (q + 1) c ∈ (Quot C A i).cycles (q + 1) := by
      change (Quot C A i).d q ((mkQuot i).f (q + 1) c) = 0
      rw [quot_d_mk, quot_mk_eq_zero_iff]; exact ⟨a, hc.symm⟩
    exact ⟨(Quot C A i).mkHom ((mkQuot i).f (q + 1) c) hcyc, delta_mk i hi q c a hc.symm⟩
  · rintro ⟨β, hβ⟩
    rw [← hβ]
    obtain ⟨x, hx, rfl⟩ := (Quot C A i).mkHom_surj (q + 1) β
    obtain ⟨c, hc⟩ := quot_mk_surj i (q + 1) x
    obtain ⟨a', ha'⟩ := lift_bdry_mem_range i q ⟨x, hx⟩ c hc
    subst hc
    rw [delta_mk i hi q c a' ha', Map.hom_mk, mkHom_eq_zero_iff]
    exact ⟨c, ha'.symm⟩

lemma exact_pair_C {A C : ChCpx R} (i : Map A C) (hi : ∀ q, Function.Injective (i.f q)) (q : ℕ) :
    Function.Exact (i.hom q) ((mkQuot i).hom q) := by
  intro α
  obtain ⟨c, hc, rfl⟩ := C.mkHom_surj q α
  constructor
  · intro h0
    rw [Map.hom_mk, mkHom_eq_zero_iff] at h0
    obtain ⟨w, hw⟩ := h0
    obtain ⟨c', hc'⟩ := quot_mk_surj i (q + 1) w
    have hdiff : c - C.d q c' ∈ LinearMap.range (i.f q) :=
      (quot_mk_eq_zero_iff i q (c - C.d q c')).mp (by
        rw [map_sub, ← quot_d_mk, hc', hw, sub_self])
    obtain ⟨a, ha⟩ := hdiff
    have hacyc : a ∈ A.cycles q := by
      cases q with
      | zero => trivial
      | succ q' =>
        change A.d q' a = 0
        apply hi q'
        rw [map_zero, ← i.comm, ha, map_sub, show C.d q' c = 0 from hc, C.d_comp_d, sub_self]
    refine ⟨A.mkHom a hacyc, ?_⟩
    rw [Map.hom_mk, mkHom_eq_iff]
    exact ⟨-c', by rw [map_neg, ha]; abel⟩
  · rintro ⟨β, hβ⟩
    rw [← hβ]
    obtain ⟨a, ha, rfl⟩ := A.mkHom_surj q β
    rw [Map.hom_mk, Map.hom_mk, mkHom_eq_zero_iff]
    exact ⟨0, by rw [map_zero]; symm; exact (quot_mk_eq_zero_iff i q _).mpr ⟨a, rfl⟩⟩

lemma exact_pair_Q {A C : ChCpx R} (i : Map A C) (hi : ∀ q, Function.Injective (i.f q)) (q : ℕ) :
    Function.Exact ((mkQuot i).hom (q + 1)) (delta i hi q) := by
  intro α
  obtain ⟨x, hx, rfl⟩ := (Quot C A i).mkHom_surj (q + 1) α
  obtain ⟨c, hc⟩ := quot_mk_surj i (q + 1) x
  obtain ⟨a, ha⟩ := lift_bdry_mem_range i q ⟨x, hx⟩ c hc
  subst hc
  constructor
  · intro h0
    rw [delta_mk i hi q c a ha, mkHom_eq_zero_iff] at h0
    obtain ⟨b, hb⟩ := h0
    have hcyc : c - i.f (q + 1) b ∈ C.cycles (q + 1) := by
      change C.d q (c - i.f (q + 1) b) = 0
      rw [map_sub, i.comm, hb, ha, sub_self]
    refine ⟨C.mkHom (c - i.f (q + 1) b) hcyc, ?_⟩
    rw [Map.hom_mk, mkHom_eq_iff]
    refine ⟨0, ?_⟩
    rw [map_zero, map_sub, (quot_mk_eq_zero_iff i (q + 1) _).mpr ⟨b, rfl⟩, sub_zero, sub_self]
  · rintro ⟨β, hβ⟩
    obtain ⟨c', hc', rfl⟩ := C.mkHom_surj (q + 1) β
    rw [Map.hom_mk] at hβ
    have hzero : delta i hi q ((Quot C A i).mkHom ((mkQuot i).f (q + 1) c) hx) =
        delta i hi q ((Quot C A i).mkHom ((mkQuot i).f (q + 1) c') ((mkQuot i).maps_cycles hc')) :=
      congrArg (delta i hi q) hβ.symm
    rw [hzero, delta_mk i hi q c' 0 (by rw [map_zero, show C.d q c' = 0 from hc'])]
    rfl

lemma mkQuot_hom_zero_surj {A C : ChCpx R} (i : Map A C) :
    Function.Surjective ((mkQuot i).hom 0) := by
  intro α
  obtain ⟨x, _, rfl⟩ := (Quot C A i).mkHom_surj 0 α
  obtain ⟨c, rfl⟩ := quot_mk_surj i 0 x
  exact ⟨C.mkHom c trivial, rfl⟩

/-- Five lemma. -/
lemma five_lemma {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄] [Module R A₅]
    [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄] [Module R B₅]
    {f₁ : A₁ →ₗ[R] A₂} {f₂ : A₂ →ₗ[R] A₃} {f₃ : A₃ →ₗ[R] A₄} {f₄ : A₄ →ₗ[R] A₅}
    {g₁ : B₁ →ₗ[R] B₂} {g₂ : B₂ →ₗ[R] B₃} {g₃ : B₃ →ₗ[R] B₄} {g₄ : B₄ →ₗ[R] B₅}
    {p₁ : A₁ →ₗ[R] B₁} {p₂ : A₂ →ₗ[R] B₂} {p₃ : A₃ →ₗ[R] B₃} {p₄ : A₄ →ₗ[R] B₄} {p₅ : A₅ →ₗ[R] B₅}
    (hf₂ : Function.Exact f₁ f₂) (hf₃ : Function.Exact f₂ f₃) (hf₄ : Function.Exact f₃ f₄)
    (hg₁ : Function.Exact g₁ g₂) (hg₂ : Function.Exact g₂ g₃) (hg₃ : Function.Exact g₃ g₄)
    (hc₁ : ∀ x, p₂ (f₁ x) = g₁ (p₁ x))
    (hc₂ : ∀ x, p₃ (f₂ x) = g₂ (p₂ x))
    (hc₃ : ∀ x, p₄ (f₃ x) = g₃ (p₃ x))
    (hc₄ : ∀ x, p₅ (f₄ x) = g₄ (p₄ x))
    (hp₁ : Function.Surjective p₁)
    (hp₂ : Function.Bijective p₂)
    (hp₄ : Function.Bijective p₄)
    (hp₅ : Function.Injective p₅) :
    Function.Bijective p₃ := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a₃ ha₃
    have ha₄ : f₃ a₃ = 0 := hp₄.1 (by rw [hc₃, ha₃, map_zero, map_zero])
    obtain ⟨a₂, rfl⟩ := (hf₃ _).mp ha₄
    have hb₂ : g₂ (p₂ a₂) = 0 := by rw [← hc₂, ha₃]
    obtain ⟨b₁, hb₁⟩ := (hg₁ _).mp hb₂
    obtain ⟨a₁, rfl⟩ := hp₁ b₁
    have : f₁ a₁ = a₂ := hp₂.1 (by rw [hc₁, hb₁])
    rw [← this]
    exact (hf₂ _).mpr ⟨a₁, rfl⟩
  · intro b₃
    obtain ⟨a₄, ha₄⟩ := hp₄.2 (g₃ b₃)
    have ha₅ : f₄ a₄ = 0 := hp₅ (by rw [hc₄, ha₄, (hg₃ _).mpr ⟨b₃, rfl⟩, map_zero])
    obtain ⟨a₃, rfl⟩ := (hf₄ _).mp ha₅
    have hb₃ : g₃ (b₃ - p₃ a₃) = 0 := by rw [map_sub, ← hc₃, ha₄, sub_self]
    obtain ⟨b₂, hb₂⟩ := (hg₂ _).mp hb₃
    obtain ⟨a₂, rfl⟩ := hp₂.2 b₂
    refine ⟨a₃ + f₂ a₂, ?_⟩
    rw [map_add, hc₂, hb₂]; abel

lemma quotMap_isQuasiIso {A B C D : ChCpx R} {i : Map A B} {j : Map C D}
    (hi : ∀ q, Function.Injective (i.f q)) (hj : ∀ q, Function.Injective (j.f q))
    (f : Map A C) (g : Map B D) (hcomm : ∀ q a, g.f q (i.f q a) = j.f q (f.f q a))
    (hf : f.IsQuasiIso) (hg : g.IsQuasiIso) :
    (quotMap f g hcomm).IsQuasiIso := by
  intro q
  cases q with
  | zero =>
    exact five_lemma (A₄ := PUnit) (A₅ := PUnit) (B₄ := PUnit) (B₅ := PUnit)
      (f₃ := 0) (f₄ := 0) (g₃ := 0) (g₄ := 0) (p₄ := LinearMap.id) (p₅ := LinearMap.id)
      (exact_pair_C i hi 0)
      (fun x => ⟨fun _ => mkQuot_hom_zero_surj i x, fun _ => rfl⟩)
      (fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩)
      (exact_pair_C j hj 0)
      (fun x => ⟨fun _ => mkQuot_hom_zero_surj j x, fun _ => rfl⟩)
      (fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩)
      (fun x => by obtain ⟨a, ha, rfl⟩ := A.mkHom_surj 0 x; simp [hcomm])
      (fun x => by obtain ⟨b, hb, rfl⟩ := B.mkHom_surj 0 x; rfl)
      (fun _ => rfl) (fun _ => rfl)
      (hf 0).2 (hg 0) Function.bijective_id Function.injective_id
  | succ q =>
    exact five_lemma
      (f₁ := i.hom (q + 1)) (f₂ := (mkQuot i).hom (q + 1)) (f₃ := delta i hi q) (f₄ := i.hom q)
      (g₁ := j.hom (q + 1)) (g₂ := (mkQuot j).hom (q + 1)) (g₃ := delta j hj q) (g₄ := j.hom q)
      (p₁ := f.hom (q + 1)) (p₂ := g.hom (q + 1)) (p₃ := (quotMap f g hcomm).hom (q + 1))
      (p₄ := f.hom q) (p₅ := g.hom q)
      (exact_pair_C i hi (q + 1)) (exact_pair_Q i hi q) (exact_pair_A i hi q)
      (exact_pair_C j hj (q + 1)) (exact_pair_Q j hj q) (exact_pair_A j hj q)
      (fun x => by obtain ⟨a, ha, rfl⟩ := A.mkHom_surj (q + 1) x; simp [hcomm])
      (fun x => by obtain ⟨b, hb, rfl⟩ := B.mkHom_surj (q + 1) x; rfl)
      (fun x => delta_natural hi hj f g hcomm q x)
      (fun x => by obtain ⟨a, ha, rfl⟩ := A.mkHom_surj q x; simp [hcomm])
      (hf (q + 1)).2 (hg (q + 1)) (hf q) (hg q).1

lemma middle_isQuasiIso {A B C D : ChCpx R} {i : Map A B} {j : Map C D}
    (hi : ∀ q, Function.Injective (i.f q)) (hj : ∀ q, Function.Injective (j.f q))
    (f : Map A C) (g : Map B D) (hcomm : ∀ q a, g.f q (i.f q a) = j.f q (f.f q a))
    (hf : f.IsQuasiIso) (hq : (quotMap f g hcomm).IsQuasiIso) :
    g.IsQuasiIso := by
  intro q
  cases q with
  | zero =>
    exact five_lemma (A₅ := PUnit) (B₅ := PUnit)
      (f₁ := delta i hi 0) (f₂ := i.hom 0) (f₃ := (mkQuot i).hom 0) (f₄ := 0)
      (g₁ := delta j hj 0) (g₂ := j.hom 0) (g₃ := (mkQuot j).hom 0) (g₄ := 0)
      (p₁ := (quotMap f g hcomm).hom 1) (p₂ := f.hom 0) (p₃ := g.hom 0)
      (p₄ := (quotMap f g hcomm).hom 0) (p₅ := LinearMap.id)
      (exact_pair_A i hi 0)
      (exact_pair_C i hi 0)
      (fun x => ⟨fun _ => mkQuot_hom_zero_surj i x, fun _ => rfl⟩)
      (exact_pair_A j hj 0)
      (exact_pair_C j hj 0)
      (fun x => ⟨fun _ => mkQuot_hom_zero_surj j x, fun _ => rfl⟩)
      (fun x => delta_natural hi hj f g hcomm 0 x)
      (fun x => by obtain ⟨a, ha, rfl⟩ := A.mkHom_surj 0 x; simp [hcomm])
      (fun x => by obtain ⟨b, hb, rfl⟩ := B.mkHom_surj 0 x; rfl)
      (fun _ => rfl)
      (hq 1).2 (hf 0) (hq 0) Function.injective_id
  | succ q =>
    cases q with
    | zero =>
      exact five_lemma
        (f₁ := delta i hi 1) (f₂ := i.hom 1) (f₃ := (mkQuot i).hom 1) (f₄ := delta i hi 0)
        (g₁ := delta j hj 1) (g₂ := j.hom 1) (g₃ := (mkQuot j).hom 1) (g₄ := delta j hj 0)
        (p₁ := (quotMap f g hcomm).hom 2) (p₂ := f.hom 1) (p₃ := g.hom 1)
        (p₄ := (quotMap f g hcomm).hom 1) (p₅ := f.hom 0)
        (exact_pair_A i hi 1) (exact_pair_C i hi 1) (exact_pair_Q i hi 0)
        (exact_pair_A j hj 1) (exact_pair_C j hj 1) (exact_pair_Q j hj 0)
        (fun x => delta_natural hi hj f g hcomm 1 x)
        (fun x => by obtain ⟨a, ha, rfl⟩ := A.mkHom_surj 1 x; simp [hcomm])
        (fun x => by obtain ⟨b, hb, rfl⟩ := B.mkHom_surj 1 x; rfl)
        (fun x => delta_natural hi hj f g hcomm 0 x)
        (hq 2).2 (hf 1) (hq 1) (hf 0).1
    | succ q' =>
      exact five_lemma
        (f₁ := delta i hi (q' + 2)) (f₂ := i.hom (q' + 2)) (f₃ := (mkQuot i).hom (q' + 2))
        (f₄ := delta i hi (q' + 1))
        (g₁ := delta j hj (q' + 2)) (g₂ := j.hom (q' + 2)) (g₃ := (mkQuot j).hom (q' + 2))
        (g₄ := delta j hj (q' + 1))
        (p₁ := (quotMap f g hcomm).hom (q' + 3)) (p₂ := f.hom (q' + 2)) (p₃ := g.hom (q' + 2))
        (p₄ := (quotMap f g hcomm).hom (q' + 2)) (p₅ := f.hom (q' + 1))
        (exact_pair_A i hi (q' + 2)) (exact_pair_C i hi (q' + 2)) (exact_pair_Q i hi (q' + 1))
        (exact_pair_A j hj (q' + 2)) (exact_pair_C j hj (q' + 2)) (exact_pair_Q j hj (q' + 1))
        (fun x => delta_natural hi hj f g hcomm (q' + 2) x)
        (fun x => by obtain ⟨a, ha, rfl⟩ := A.mkHom_surj (q' + 2) x; simp [hcomm])
        (fun x => by obtain ⟨b, hb, rfl⟩ := B.mkHom_surj (q' + 2) x; rfl)
        (fun x => delta_natural hi hj f g hcomm (q' + 1) x)
        (hq (q' + 3)).2 (hf (q' + 2)) (hq (q' + 2)) (hf (q' + 1)).1

end ChCpx

/-! ## Section 1c: Concrete singular chain complex functor -/

noncomputable abbrev SCpx (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] : ChCpx R where
  X n := SC R X n
  d n := bdry R n
  d_comp_d n x := bdry_bdry R n x

noncomputable def pushMap (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : ChCpx.Map (SCpx R X) (SCpx R Y) where
  f n := pushSC R f n
  comm n x := bdry_pushSC R f n x

lemma pushMap_id (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :
    pushMap R (ContinuousMap.id X) = ChCpx.Map.id (SCpx R X) :=
  ChCpx.Map.ext fun n x => pushSC_id R n x

lemma pushMap_comp (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    (pushMap R g).comp (pushMap R f) = pushMap R (g.comp f) :=
  ChCpx.Map.ext fun n x => pushSC_comp R f g n x

/-! ## Section 2: Bridge to Mathlib's `singularHomologyFunctor` over `[CommRing R]` -/

section Bridge
open scoped Simplicial

lemma toSSetObjEquiv_δ {X : Type} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
    sFace i (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌) σ) := by
  ext s; rfl

noncomputable def toSCMap (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).X n ⟶
      ModuleCat.of R (SC R X n) :=
  Sigma.desc fun σ =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (SC R X n)
      (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1))

noncomputable def fromSCMap (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.of R (SC R X n) ⟶
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).X n :=
  ModuleCat.ofHom (Finsupp.linearCombination R fun τ =>
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1)

lemma fromSC_comp_toSC (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    fromSCMap R X n ≫ toSCMap R X n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro τ
  apply LinearMap.ext_ring
  have h1 : (fromSCMap R X n).hom (Finsupp.single τ 1) =
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R)
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1 := by
    let g : C(Δ n, X) → ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).X n :=
      fun τ => ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R)
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1
    change Finsupp.linearCombination R g (Finsupp.single τ 1) = g τ
    rw [Finsupp.linearCombination_single]
    exact (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).X n).isModule.one_smul (g τ)
  change (toSCMap R X n).hom ((fromSCMap R X n).hom (Finsupp.single τ 1)) = Finsupp.single τ 1
  rw [h1]
  have h2 : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ) ≫ toSCMap R X n =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (SC R X n) (Finsupp.single τ 1)) := by
    change Limits.Sigma.ι _ _ ≫ Limits.Sigma.desc _ = _
    rw [Limits.Sigma.ι_desc]
    simp only [Equiv.apply_symm_apply]
  have h3 := congrArg (fun f => f.hom 1) h2
  simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using h3

lemma toSC_comp_fromSC (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    toSCMap R X n ≫ fromSCMap R X n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h1 : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R) σ ≫
      toSCMap R X n =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (SC R X n)
        (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1)) :=
    Limits.Sigma.ι_desc _ σ
  have h2 := congrArg (fun f => f.hom 1) h1
  have h2' : (toSCMap R X n).hom
      (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R) σ).hom 1) =
    Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1 := by
      simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using h2
  change (fromSCMap R X n).hom ((toSCMap R X n).hom
      (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R) σ).hom 1)) =
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R) σ).hom 1
  rw [h2']
  let g : C(Δ n, X) → ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).X n :=
    fun τ => ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm τ)).hom 1
  change Finsupp.linearCombination R g
      (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌) σ) 1) = _
  rw [Finsupp.linearCombination_single]
  refine ((((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).X n).isModule.one_smul _).trans ?_
  simp [g]

lemma d_comp_toSC (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).d (n + 1) n ≫
      toSCMap R X n =
    toSCMap R X (n + 1) ≫ ModuleCat.ofHom (bdry R n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have hι : ∀ (k : ℕ) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R) τ ≫
        toSCMap R X k =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (SC R X k)
        (Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋k⦌) τ) 1)) := by
    intro k τ; exact Limits.Sigma.ι_desc _ τ
  have hd : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R) σ ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).d (n + 1) n ≫
        toSCMap R X n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        ModuleCat.ofHom (LinearMap.toSpanSingleton R (SC R X n)
          (Finsupp.single (sFace i (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌) σ)) 1)) := by
    rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, hι n, toSSetObjEquiv_δ]
  have hr : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R) σ ≫
      toSCMap R X (n + 1) ≫ ModuleCat.ofHom (bdry R n) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (SC R X n)
        (∑ i : Fin (n + 2), (-1 : R) ^ i.val •
          Finsupp.single (sFace i (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌) σ)) 1)) := by
    rw [← Category.assoc, hι (n + 1)]
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    simp
  rw [hd, hr]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply, one_smul, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((-1 : ℤ) ^ i.val) = (((-1 : ℤ) ^ i.val) : ℤ) from rfl, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

lemma fromSC_comp_d (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    fromSCMap R X (n + 1) ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).d (n + 1) n =
    ModuleCat.ofHom (bdry R n) ≫ fromSCMap R X n := by
  have h := congrArg (fun f => fromSCMap R X (n + 1) ≫ f ≫ fromSCMap R X n) (d_comp_toSC R X n)
  rw [Category.assoc, Category.assoc, toSC_comp_fromSC, Category.comp_id,
    ← Category.assoc (fromSCMap R X (n + 1)), fromSC_comp_toSC, Category.id_comp] at h
  exact h

/-- Explicit `R`-linear isomorphism between Mathlib's `singularHomologyFunctor`
and the homology of our concrete `SCpx R X`. -/
noncomputable def singularHomologyEquiv (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    (q : ℕ) :
    OMA.S_opg_which_homology_3_spheres_bound_homology_4_balls.homology R (TopCat.of X) q ≃ₗ[R]
      (SCpx R X).Hom q := by
  let C := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)
  let mkSC (q : ℕ) : ShortComplex (ModuleCat R) :=
    match q with
    | 0 => ShortComplex.mk (ModuleCat.ofHom (bdry R (X := X) 0))
        (0 : ModuleCat.of R (SC R X 0) ⟶ ModuleCat.of R (SC R X 0)) (by simp)
    | q' + 1 => ShortComplex.mk (ModuleCat.ofHom (bdry R (X := X) (q' + 1)))
        (ModuleCat.ofHom (bdry R (X := X) q'))
        (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact bdry_bdry R q' x)
  have hscIso : ∀ q, C.sc' (q + 1) q (q - 1) ≅ mkSC q := by
    intro q
    let isoSC (k : ℕ) : C.X k ≅ ModuleCat.of R (SC R X k) :=
      { hom := toSCMap R X k
        inv := fromSCMap R X k
        hom_inv_id := toSC_comp_fromSC R X k
        inv_hom_id := fromSC_comp_toSC R X k }
    cases q with
    | zero =>
      refine ShortComplex.isoMk (isoSC 1) (isoSC 0) (isoSC 0) ?_ ?_
      · exact (d_comp_toSC R X 0).symm
      · change toSCMap R X 0 ≫ 0 = C.d 0 0 ≫ toSCMap R X 0
        have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
        rw [hd0, Limits.zero_comp, Limits.comp_zero]
    | succ q' =>
      refine ShortComplex.isoMk (isoSC (q' + 2)) (isoSC (q' + 1)) (isoSC q') ?_ ?_
      · exact (d_comp_toSC R X (q' + 1)).symm
      · exact (d_comp_toSC R X q').symm
  let e1 : C.homology q ≅ (mkSC q).homology := by
    cases q with
    | zero =>
      exact C.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫ ShortComplex.homologyMapIso (hscIso 0)
    | succ q' =>
      exact C.homologyIsoSc' (q' + 2) (q' + 1) q' (by simp) (by simp) ≪≫
        ShortComplex.homologyMapIso (hscIso (q' + 1))
  let e2 : ((mkSC q).homology : Type) ≃ₗ[R]
      ↥(LinearMap.ker (mkSC q).g.hom) ⧸ LinearMap.range (mkSC q).moduleCatToCycles :=
    (mkSC q).moduleCatHomologyIso.toLinearEquiv
  let e3 : (↥(LinearMap.ker (mkSC q).g.hom) ⧸ LinearMap.range (mkSC q).moduleCatToCycles) ≃ₗ[R]
      (SCpx R X).Hom q := by
    cases q with
    | zero =>
      refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by
        change LinearMap.ker (0 : SC R X 0 →ₗ[R] SC R X 0) = ⊤; simp)) ?_
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨⟨w, _⟩, ⟨x, hx⟩, hEq⟩
        exact ⟨x, (congrArg Subtype.val hx).trans (congrArg Subtype.val hEq)⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨z, by simp [mkSC]⟩, ⟨x, Subtype.ext hx⟩, rfl⟩
    | succ q' =>
      refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ rfl) ?_
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨⟨w, _⟩, ⟨x, hx⟩, hEq⟩
        exact ⟨x, (congrArg Subtype.val hx).trans (congrArg Subtype.val hEq)⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨z, hz⟩, ⟨x, Subtype.ext hx⟩, rfl⟩
  exact e1.toLinearEquiv.trans (e2.trans e3)

end Bridge

/-! ## Section 3: Affine chains, barycentric subdivision, `S_ρ`, and excision -/

abbrev AffSimp (k n : ℕ) := Fin (n + 1) → Δ k
abbrev AffChain (R : Type) [CommRing R] (k n : ℕ) := AffSimp k n →₀ R

def affFace {k n : ℕ} (i : Fin (n + 2)) (v : AffSimp k (n + 1)) : AffSimp k n :=
  v ∘ Fin.succAbove i

lemma affFace_affFace {k n : ℕ} (v : AffSimp k (n + 2)) {i j : Fin (n + 2)}
    (h : i.val ≤ j.val) :
    affFace i (affFace j.succ v) = affFace j (affFace i.castSucc v) := by
  funext t
  change v (j.succ.succAbove (i.succAbove t)) = v (i.castSucc.succAbove (j.succAbove t))
  rw [succAbove_succAbove_le h t]

noncomputable def affBdry (R : Type) [CommRing R] {k : ℕ} (n : ℕ) :
    AffChain R k (n + 1) →ₗ[R] AffChain R k n :=
  Finsupp.linearCombination R fun v =>
    ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (affFace i v) (1 : R)

@[simp]
lemma affBdry_single (R : Type) [CommRing R] {k : ℕ} (n : ℕ) (v : AffSimp k (n + 1)) :
    affBdry R n (Finsupp.single v 1) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (affFace i v) (1 : R) := by
  simp [affBdry]

lemma affBdry_affBdry (R : Type) [CommRing R] {k : ℕ} (n : ℕ) (α : AffChain R k (n + 2)) :
    affBdry R n (affBdry R (n + 1) α) = 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul]
    suffices affBdry R n (affBdry R (n + 1) (Finsupp.single v 1)) = 0 by
      simpa [this] using congrArg (c • ·) this
    simp only [affBdry_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [sum_pair_split]
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hle
    · rw [affFace_affFace v hle, Fin.val_succ, Fin.val_castSucc, ← add_smul]
      have hsign : (-1 : R) ^ (p.2.val + 1) * (-1 : R) ^ p.1.val +
          (-1 : R) ^ p.1.val * (-1 : R) ^ p.2.val = 0 := by ring
      rw [hsign, zero_smul]
    · rfl

noncomputable def affAug (R : Type) [CommRing R] {k : ℕ} : AffChain R k 0 →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => (1 : R)

@[simp]
lemma affAug_single (R : Type) [CommRing R] {k : ℕ} (v : AffSimp k 0) :
    affAug R (Finsupp.single v 1) = 1 := by
  simp [affAug]

lemma affAug_affBdry (R : Type) [CommRing R] {k : ℕ} (α : AffChain R k 1) :
    affAug R (affBdry R 0 α) = 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul]
    simp [Fin.sum_univ_two]

noncomputable def affCone (R : Type) [CommRing R] {k : ℕ} (b : Δ k) (n : ℕ) :
    AffChain R k n →ₗ[R] AffChain R k (n + 1) :=
  Finsupp.lmapDomain R R (fun v : AffSimp k n => Fin.cons b v)

@[simp]
lemma affCone_single (R : Type) [CommRing R] {k : ℕ} (b : Δ k) (n : ℕ) (v : AffSimp k n) :
    affCone R b n (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
  simp [affCone]

lemma affCone_eq_mapDomain (R : Type) [CommRing R] {k : ℕ} (b : Δ k) (n : ℕ) (α : AffChain R k n) :
    affCone R b n α = Finsupp.mapDomain (fun v : AffSimp k n => Fin.cons b v) α := rfl

lemma affFace_zero_cons {k n : ℕ} (b : Δ k) (v : AffSimp k n) :
    affFace 0 (Fin.cons b v) = v := by
  ext i; simp [affFace]

lemma affFace_succ_cons {k n : ℕ} (b : Δ k) (v : AffSimp k (n + 1)) (i : Fin (n + 2)) :
    affFace i.succ (Fin.cons b v) = Fin.cons b (affFace i v) := by
  ext j
  cases j using Fin.cases with
  | zero => simp [affFace]
  | succ t => simp [affFace, Fin.succ_succAbove_succ]

lemma affCone_bdry_zero (R : Type) [CommRing R] {k : ℕ} (b : Δ k) (α : AffChain R k 0) :
    affBdry R 0 (affCone R b 0 α) = α - affAug R α • Finsupp.single (fun _ => b) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, add_smul]; abel
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    have hbase : affBdry R 0 (affCone R b 0 (Finsupp.single v 1)) =
        Finsupp.single v 1 - Finsupp.single (fun _ => b) 1 := by
      rw [affCone_single, affBdry_single, Fin.sum_univ_two, affFace_zero_cons]
      have h1 : affFace 1 (Fin.cons b v) = (fun _ : Fin 1 => b) := by
        funext i; simp [affFace, Fin.eq_zero i]
      rw [h1]; simp [sub_eq_add_neg]
    rw [hbase, affAug_single, smul_eq_mul, mul_one, smul_sub]

lemma affCone_bdry_succ (R : Type) [CommRing R] {k : ℕ} (b : Δ k) (n : ℕ)
    (α : AffChain R k (n + 1)) :
    affBdry R (n + 1) (affCone R b (n + 1) α) = α - affCone R b n (affBdry R n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]; abel
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    have hbase : affBdry R (n + 1) (affCone R b (n + 1) (Finsupp.single v 1)) =
        Finsupp.single v 1 - affCone R b n (affBdry R n (Finsupp.single v 1)) := by
      simp only [affCone_single, affBdry_single, map_sum, map_smul]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, affFace_zero_cons, Fin.val_succ, pow_succ,
        mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, affFace_succ_cons]
      abel
    rw [hbase, smul_sub, ← map_smul]

noncomputable def bary {k n : ℕ} (v : AffSimp k n) : Δ k :=
  ⟨fun c => (∑ i : Fin (n + 1), v i c) / (n + 1 : ℝ),
    ⟨fun c => div_nonneg (Finset.sum_nonneg fun i _ => (v i).2.1 c) (by positivity), by
      rw [← Finset.sum_div, Finset.sum_comm]
      have : ∑ i : Fin (n + 1), ∑ c : Fin (k + 1), v i c = (n + 1 : ℝ) := by
        simp [stdSimplex.sum_eq_one]
      rw [this, div_self (by positivity)]⟩⟩

noncomputable def realizeAffFun {k n : ℕ} (v : AffSimp k n) (s : Δ n) : Δ k :=
  ⟨fun c => ∑ i : Fin (n + 1), s i * v i c,
    ⟨fun c => Finset.sum_nonneg fun i _ => mul_nonneg (s.2.1 i) ((v i).2.1 c), by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
      exact s.2.2⟩⟩

noncomputable def realizeAff {k n : ℕ} (v : AffSimp k n) : C(Δ n, Δ k) :=
  ⟨realizeAffFun v, by
    refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

lemma realizeAff_vertex {k n : ℕ} (v : AffSimp k n) (i : Fin (n + 1)) :
    realizeAff v (stdSimplex.vertex i) = v i := by
  ext c
  change ∑ j : Fin (n + 1), (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j * v j c = v i c
  simp [Pi.single_apply]

lemma realizeAff_comp_faceMap {k n : ℕ} (v : AffSimp k (n + 1)) (i : Fin (n + 2)) :
    (realizeAff v).comp (faceMap i) = realizeAff (affFace i v) := by
  ext s c
  change ∑ j : Fin (n + 2), faceMap i s j * v j c =
         ∑ t : Fin (n + 1), s t * v (i.succAbove t) c
  rw [Fin.sum_univ_succAbove _ i]
  have hzero : faceMap i s i = 0 := by rw [faceMap_apply_eq_sum]; simp [Fin.succAbove_ne]
  rw [hzero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1; rw [faceMap_apply_eq_sum]
  have : (Finset.univ.filter fun u : Fin (n + 1) => i.succAbove u = i.succAbove t) = {t} := by
    ext u; simp [Fin.succAbove_right_injective.eq_iff]
  rw [this, Finset.sum_singleton]

lemma realizeAff_comp_map {k₁ k₂ n : ℕ} (w : AffSimp k₁ k₂) (v : AffSimp k₂ n) :
    (realizeAff w).comp (realizeAff v) = realizeAff (fun i => realizeAff w (v i)) := by
  ext s c
  change ∑ j : Fin (k₂ + 1), (∑ i : Fin (n + 1), s i * v i j) * w j c =
         ∑ i : Fin (n + 1), s i * (∑ j : Fin (k₂ + 1), v i j * w j c)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

noncomputable def evalAff (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {k n : ℕ}
    (σ : C(Δ k, X)) : AffChain R k n →ₗ[R] SC R X n :=
  Finsupp.linearCombination R fun v => Finsupp.single (σ.comp (realizeAff v)) (1 : R)

@[simp]
lemma evalAff_single (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {k n : ℕ}
    (σ : C(Δ k, X)) (v : AffSimp k n) :
    evalAff R σ (Finsupp.single v 1) = Finsupp.single (σ.comp (realizeAff v)) 1 := by
  simp [evalAff]

lemma bdry_evalAff (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {k n : ℕ}
    (σ : C(Δ k, X)) (α : AffChain R k (n + 1)) :
    bdry R n (evalAff R σ α) = evalAff R σ (affBdry R n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [evalAff_single, bdry_single, affBdry_single, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : R) ^ i.val • ·) ?_
    have hc : sFace i (σ.comp (realizeAff v)) = σ.comp (realizeAff (affFace i v)) := by
      apply ContinuousMap.ext; intro s
      change σ ((realizeAff v).comp (faceMap i) s) = σ (realizeAff (affFace i v) s)
      rw [realizeAff_comp_faceMap]
    rw [hc]

noncomputable def mapAff (R : Type) [CommRing R] {k m n : ℕ} (w : AffSimp k m) :
    AffChain R m n →ₗ[R] AffChain R k n :=
  Finsupp.lmapDomain R R (fun v i => realizeAff w (v i))

@[simp]
lemma mapAff_single (R : Type) [CommRing R] {k m n : ℕ} (w : AffSimp k m) (v : AffSimp m n) (c : R) :
    mapAff R w (Finsupp.single v c) = Finsupp.single (fun i => realizeAff w (v i)) c := by
  simp [mapAff]

lemma evalAff_mapAff (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {k m n : ℕ}
    (σ : C(Δ k, X)) (w : AffSimp k m) (α : AffChain R m n) :
    evalAff R σ (mapAff R w α) = evalAff R (σ.comp (realizeAff w)) α := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    simp only [mapAff_single, evalAff_single]
    have hc : σ.comp (realizeAff (fun i => realizeAff w (v i))) =
        (σ.comp (realizeAff w)).comp (realizeAff v) := by
      apply ContinuousMap.ext; intro s
      change σ (realizeAff (fun i => realizeAff w (v i)) s) =
             σ ((realizeAff w).comp (realizeAff v) s)
      rw [realizeAff_comp_map]
    rw [hc]

lemma realizeAff_bary {k m n : ℕ} (w : AffSimp k m) (v : AffSimp m n) :
    realizeAff w (bary v) = bary (fun i => realizeAff w (v i)) := by
  ext c
  change ∑ j : Fin (m + 1), ((∑ i : Fin (n + 1), v i j) / (n + 1 : ℝ)) * w j c =
         (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), v i j * w j c) / (n + 1 : ℝ)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1; exact Finset.sum_comm

lemma mapAff_affCone (R : Type) [CommRing R] {k m n : ℕ} (w : AffSimp k m) (b : Δ m)
    (α : AffChain R m n) :
    mapAff R w (affCone R b n α) = affCone R (realizeAff w b) n (mapAff R w α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    simp only [affCone_single, mapAff_single]
    have hv : (fun i => realizeAff w (Fin.cons (α := fun _ => Δ m) b v i)) =
        Fin.cons (realizeAff w b) (fun i => realizeAff w (v i)) := by
      funext i; cases i using Fin.cases <;> simp
    rw [hv, map_smul, affCone_single]

lemma mapAff_affBdry (R : Type) [CommRing R] {k m n : ℕ} (w : AffSimp k m)
    (α : AffChain R m (n + 1)) :
    mapAff R w (affBdry R n α) = affBdry R n (mapAff R w α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
    simp only [affBdry_single, mapAff_single, map_sum, map_smul]
    rfl

noncomputable def affS (R : Type) [CommRing R] {k : ℕ} :
    ∀ n : ℕ, AffChain R k n →ₗ[R] AffChain R k n
  | 0 => LinearMap.id
  | n + 1 =>
    Finsupp.linearCombination R fun v =>
      affCone R (bary v) n (affS R n (affBdry R n (Finsupp.single v 1)))

@[simp]
lemma affS_zero (R : Type) [CommRing R] {k : ℕ} (α : AffChain R k 0) : affS R 0 α = α := rfl

lemma affS_succ_single (R : Type) [CommRing R] {k : ℕ} (n : ℕ) (v : AffSimp k (n + 1)) :
    affS R (n + 1) (Finsupp.single v 1) =
      affCone R (bary v) n (affS R n (affBdry R n (Finsupp.single v 1))) := by
  simp [affS]

lemma affBdry_affS (R : Type) [CommRing R] {k : ℕ} :
    ∀ (n : ℕ) (α : AffChain R k (n + 1)),
      affBdry R n (affS R (n + 1) α) = affS R n (affBdry R n α)
  | 0, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      congr 1
      rw [affS_succ_single, affCone_bdry_zero, affS_zero, affAug_affBdry]; simp
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      rw [affS_succ_single, affCone_bdry_succ, affBdry_affS R n, affBdry_affBdry]; simp

lemma mapAff_affS (R : Type) [CommRing R] {k m : ℕ} (w : AffSimp k m) :
    ∀ (n : ℕ) (α : AffChain R m n), mapAff R w (affS R n α) = affS R n (mapAff R w α)
  | 0, _ => rfl
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      rw [affS_succ_single, mapAff_affCone, mapAff_affS R w n, mapAff_affBdry, mapAff_single,
        realizeAff_bary, map_smul, affS_succ_single]

noncomputable def affT (R : Type) [CommRing R] {k : ℕ} :
    ∀ n : ℕ, AffChain R k n →ₗ[R] AffChain R k (n + 1)
  | 0 => 0
  | n + 1 =>
    Finsupp.linearCombination R fun v =>
      affCone R (bary v) (n + 1)
        (Finsupp.single v 1 - affS R (n + 1) (Finsupp.single v 1) -
          affT R n (affBdry R n (Finsupp.single v 1)))

@[simp]
lemma affT_zero (R : Type) [CommRing R] {k : ℕ} (α : AffChain R k 0) : affT R 0 α = 0 := rfl

lemma affT_succ_single (R : Type) [CommRing R] {k : ℕ} (n : ℕ) (v : AffSimp k (n + 1)) :
    affT R (n + 1) (Finsupp.single v 1) =
      affCone R (bary v) (n + 1)
        (Finsupp.single v 1 - affS R (n + 1) (Finsupp.single v 1) -
          affT R n (affBdry R n (Finsupp.single v 1))) := by
  simp [affT]

lemma affT_homotopy_succ (R : Type) [CommRing R] {k : ℕ} :
    ∀ (n : ℕ) (α : AffChain R k (n + 1)),
      affBdry R (n + 1) (affT R (n + 1) α) + affT R n (affBdry R n α) = α - affS R (n + 1) α
  | 0, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add]
      calc _ = (affBdry R 1 (affT R 1 f) + affT R 0 (affBdry R 0 f)) +
               (affBdry R 1 (affT R 1 g) + affT R 0 (affBdry R 0 g)) := by abel
        _ = (f - affS R 1 f) + (g - affS R 1 g) := by rw [hf, hg]
        _ = _ := by abel
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp,
        map_smul, map_smul, map_smul, map_smul, map_smul]
      simp only [affT_zero, affT_succ_single, affCone_bdry_succ, affBdry_affS,
        affS_zero, map_sub, map_zero, smul_zero, add_zero]
      rw [← smul_sub]; congr 1; abel
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add]
      calc _ = (affBdry R (n + 2) (affT R (n + 2) f) + affT R (n + 1) (affBdry R (n + 1) f)) +
               (affBdry R (n + 2) (affT R (n + 2) g) + affT R (n + 1) (affBdry R (n + 1) g)) := by abel
        _ = (f - affS R (n + 2) f) + (g - affS R (n + 2) g) := by rw [hf, hg]
        _ = _ := by abel
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      have hcycle : affBdry R (n + 1)
          (Finsupp.single v 1 - affS R (n + 2) (Finsupp.single v 1) -
            affT R (n + 1) (affBdry R (n + 1) (Finsupp.single v 1))) = 0 := by
        simp only [map_sub, affBdry_affS]
        have ih := affT_homotopy_succ R n (affBdry R (n + 1) (Finsupp.single v 1))
        rw [affBdry_affBdry, map_zero, add_zero] at ih
        rw [ih, sub_self]
      have hbdry := affCone_bdry_succ R (bary v) (n + 1)
        (Finsupp.single v 1 - affS R (n + 2) (Finsupp.single v 1) -
          affT R (n + 1) (affBdry R (n + 1) (Finsupp.single v 1)))
      rw [hcycle, map_zero, sub_zero] at hbdry
      simp only [affT_succ_single, hbdry, map_smul]
      rw [← smul_add, ← smul_sub]; congr 1; abel

lemma mapAff_affT (R : Type) [CommRing R] {k m : ℕ} (w : AffSimp k m) :
    ∀ (n : ℕ) (α : AffChain R m n), mapAff R w (affT R n α) = affT R n (mapAff R w α)
  | 0, _ => by simp
  | n + 1, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v c =>
      rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, map_smul, map_smul]
      rw [affT_succ_single, mapAff_affCone,
        map_sub, map_sub, map_sub, mapAff_single, mapAff_affS R w (n + 1), mapAff_affT R w n,
        mapAff_affBdry, mapAff_single, realizeAff_bary, map_smul, affT_succ_single, ← map_sub]

def idAff (n : ℕ) : AffSimp n n := stdSimplex.vertex

lemma realizeAff_idAff (n : ℕ) : realizeAff (idAff n) = ContinuousMap.id (Δ n) := by
  ext s c
  change ∑ i : Fin (n + 1), s i * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) c = s c
  simp [Pi.single_apply]

noncomputable def subdiv (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ) :
    SC R X n →ₗ[R] SC R X n :=
  Finsupp.linearCombination R fun σ => evalAff R σ (affS R n (Finsupp.single (idAff n) 1))

noncomputable def subdivH (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ) :
    SC R X n →ₗ[R] SC R X (n + 1) :=
  Finsupp.linearCombination R fun σ => evalAff R σ (affT R n (Finsupp.single (idAff n) 1))

@[simp]
lemma subdiv_single (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : C(Δ n, X)) :
    subdiv R n (Finsupp.single σ 1) = evalAff R σ (affS R n (Finsupp.single (idAff n) 1)) := by
  simp [subdiv]

@[simp]
lemma subdivH_single (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : C(Δ n, X)) :
    subdivH R n (Finsupp.single σ 1) = evalAff R σ (affT R n (Finsupp.single (idAff n) 1)) := by
  simp [subdivH]

lemma subdiv_evalAff (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {k n : ℕ}
    (σ : C(Δ k, X)) (α : AffChain R k n) :
    subdiv R n (evalAff R σ α) = evalAff R σ (affS R n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [evalAff_single, subdiv_single, ← evalAff_mapAff, mapAff_affS, mapAff_single]
    rw [show (fun i => realizeAff v (idAff n i)) = v from funext fun i => realizeAff_vertex v i]

lemma subdivH_evalAff (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {k n : ℕ}
    (σ : C(Δ k, X)) (α : AffChain R k n) :
    subdivH R n (evalAff R σ α) = evalAff R σ (affT R n α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [evalAff_single, subdivH_single, ← evalAff_mapAff, mapAff_affT, mapAff_single]
    rw [show (fun i => realizeAff v (idAff n i)) = v from funext fun i => realizeAff_vertex v i]

lemma bdry_subdiv (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SC R X (n + 1)) :
    bdry R n (subdiv R (n + 1) x) = subdiv R n (bdry R n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hσ : Finsupp.single σ (1 : R) = evalAff R σ (Finsupp.single (idAff (n + 1)) 1) := by
      simp [realizeAff_idAff]
    rw [hσ, subdiv_evalAff, bdry_evalAff, affBdry_affS, bdry_evalAff, subdiv_evalAff]

lemma subdivH_homotopy_succ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SC R X (n + 1)) :
    bdry R (n + 1) (subdivH R (n + 1) x) + subdivH R n (bdry R n x) = x - subdiv R (n + 1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    calc _ = (bdry R (n + 1) (subdivH R (n + 1) f) + subdivH R n (bdry R n f)) +
             (bdry R (n + 1) (subdivH R (n + 1) g) + subdivH R n (bdry R n g)) := by abel
      _ = (f - subdiv R (n + 1) f) + (g - subdiv R (n + 1) g) := by rw [hf, hg]
      _ = _ := by abel
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    have hσ : Finsupp.single σ (1 : R) = evalAff R σ (Finsupp.single (idAff (n + 1)) 1) := by
      simp [realizeAff_idAff]
    rw [hσ, subdivH_evalAff, bdry_evalAff, bdry_evalAff, subdivH_evalAff, subdiv_evalAff,
      ← map_add, affT_homotopy_succ, map_sub]

lemma subdiv_iter_evalAff (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {k n : ℕ}
    (σ : C(Δ k, X)) (m : ℕ) (α : AffChain R k n) :
    (subdiv R n)^[m] (evalAff R σ α) = evalAff R σ ((affS R n)^[m] α) := by
  induction m generalizing α with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply, subdiv_evalAff, ih]

/-! ## Section 3b: Diameter shrinking, Lebesgue number, `S_ρ`, and excision -/

def HasDiamLE {k n : ℕ} (r : ℝ) (v : AffSimp k n) : Prop :=
  ∀ i j : Fin (n + 1), dist (v i) (v j) ≤ r

lemma dist_stdSimplex_iff {k : ℕ} (x y : Δ k) {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ c : Fin (k + 1), |x c - y c| ≤ r := by
  change dist (x : Fin (k + 1) → ℝ) y ≤ r ↔ _
  rw [dist_pi_le_iff hr]; simp [Real.dist_eq]

lemma hasDiamLE_realizeAff {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) {v : AffSimp k n} (hv : HasDiamLE r v)
    (s t : Δ n) : dist (realizeAff v s) (realizeAff v t) ≤ r := by
  rw [dist_stdSimplex_iff _ _ hr]
  intro c
  have h1 : realizeAff v s c = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * v i c := by
    change ∑ i : Fin (n + 1), s i * v i c = _
    refine Finset.sum_congr rfl fun i _ => ?_
    calc s i * v i c = s i * (∑ j : Fin (n + 1), t j) * v i c := by rw [stdSimplex.sum_eq_one t, mul_one]
      _ = ∑ j : Fin (n + 1), s i * t j * v i c := by rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : realizeAff v t c = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * v j c := by
    rw [Finset.sum_comm]
    change ∑ j : Fin (n + 1), t j * v j c = _
    refine Finset.sum_congr rfl fun j _ => ?_
    calc t j * v j c = (∑ i : Fin (n + 1), s i) * t j * v j c := by rw [stdSimplex.sum_eq_one s, one_mul]
      _ = ∑ i : Fin (n + 1), s i * t j * v j c := by rw [Finset.sum_mul, Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (n + 1), (∑ j : Fin (n + 1), s i * t j * v i c -
          ∑ j : Fin (n + 1), s i * t j * v j c)|
      ≤ ∑ i : Fin (n + 1), |∑ j : Fin (n + 1), s i * t j * (v i c - v j c)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ => congrArg abs ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * r := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ s i * t j from mul_nonneg (s.2.1 i) (t.2.1 j))]
        exact mul_le_mul_of_nonneg_left ((dist_stdSimplex_iff _ _ hr).mp (hv i j) c)
          (mul_nonneg (s.2.1 i) (t.2.1 j))
    _ = r := by
        calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), s i * t j * r
            = ∑ i : Fin (n + 1), s i * ((∑ j : Fin (n + 1), t j) * r) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ i : Fin (n + 1), s i) * r := by rw [stdSimplex.sum_eq_one t, one_mul, Finset.sum_mul]
          _ = r := by rw [stdSimplex.sum_eq_one s, one_mul]

lemma dist_bary_vertex_le {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) {v : AffSimp k n} (hv : HasDiamLE r v)
    (i : Fin (n + 1)) : dist (bary v) (v i) ≤ ((n : ℝ) / (n + 1 : ℝ)) * r := by
  rw [dist_stdSimplex_iff _ _ (by positivity)]
  intro c
  have heq : bary v c - v i c = (∑ j : Fin (n + 1), (v j c - v i c)) / (n + 1 : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
    rfl
  rw [heq, abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
  calc |∑ j : Fin (n + 1), (v j c - v i c)| / (n + 1 : ℝ)
      ≤ (∑ j : Fin (n + 1), |v j c - v i c|) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((n : ℝ) * r) / (n + 1 : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [sub_self, abs_zero, zero_add]
        calc ∑ j ∈ Finset.univ.erase i, |v j c - v i c|
            ≤ ∑ _j ∈ Finset.univ.erase i, r :=
              Finset.sum_le_sum fun j _ => (dist_stdSimplex_iff _ _ hr).mp (hv j i) c
          _ = (n : ℝ) * r := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              simp
    _ = ((n : ℝ) / (n + 1 : ℝ)) * r := by ring

lemma affS_support_subset_range (R : Type) [CommRing R] {k : ℕ} :
    ∀ (n : ℕ) (v : AffSimp k n) (w : AffSimp k n),
      w ∈ (affS R n (Finsupp.single v 1)).support →
      ∀ j : Fin (n + 1), ∃ s : Δ n, realizeAff v s = w j
  | 0, v, w, hw, j => by
    rw [affS_zero] at hw
    have heq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst heq; exact ⟨stdSimplex.vertex j, realizeAff_vertex w j⟩
  | n + 1, v, w, hw, j => by
    rw [affS_succ_single, affBdry_single, map_sum, map_sum] at hw
    have ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    rw [map_smul, map_smul] at hwi
    have hwi' := Finsupp.support_smul hwi
    rw [affCone_eq_mapDomain] at hwi'
    obtain ⟨w', hw', rfl⟩ := mem_support_mapDomain_of_inj hwi'
    cases j using Fin.cases with
    | zero =>
      refine ⟨stdSimplex.barycenter, ?_⟩
      ext c; rw [Fin.cons_zero]
      change ∑ j : Fin (n + 2), (stdSimplex.barycenter : Δ (n + 1)) j * v j c =
             (∑ j : Fin (n + 2), v j c) / ((n + 1 : ℕ) + 1 : ℝ)
      have hb : ∀ j : Fin (n + 2), (stdSimplex.barycenter : Δ (n + 1)) j = ((n + 1 : ℕ) + 1 : ℝ)⁻¹ := by
        intro j
        change (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 2))).val j = _
        rw [stdSimplex.barycenter_apply, Fintype.card_fin]; push_cast; ring
      simp_rw [hb, ← Finset.mul_sum, div_eq_inv_mul]
    | succ t =>
      obtain ⟨s, hs⟩ := affS_support_subset_range R n (affFace i v) w' hw' t
      refine ⟨faceMap i s, ?_⟩
      change (realizeAff v).comp (faceMap i) s = w' t
      rw [realizeAff_comp_faceMap, hs]

lemma affS_diam_le (R : Type) [CommRing R] {k : ℕ} :
    ∀ (n : ℕ) {r : ℝ} (_hr : 0 ≤ r) (v : AffSimp k n) (_hv : HasDiamLE r v)
      (w : AffSimp k n), w ∈ (affS R n (Finsupp.single v 1)).support →
      HasDiamLE (((n : ℝ) / (n + 1 : ℝ)) * r) w
  | 0, r, _, v, _, w, hw => by
    rw [affS_zero] at hw
    intro i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  | n + 1, r, hr, v, hv, w, hw => by
    rw [affS_succ_single, affBdry_single, map_sum, map_sum] at hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    rw [map_smul, map_smul] at hwi
    have hwi' := Finsupp.support_smul hwi
    rw [affCone_eq_mapDomain] at hwi'
    obtain ⟨w', hw', rfl⟩ := mem_support_mapDomain_of_inj hwi'
    have hface : HasDiamLE r (affFace i v) := fun a b => hv (i.succAbove a) (i.succAbove b)
    have hih := affS_diam_le R n hr (affFace i v) hface w' hw'
    have hfrac : (n : ℝ) / (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    have hbv : ∀ j : Fin (n + 1), dist (bary v) (w' j) ≤ (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * r := by
      intro j
      obtain ⟨s, hs⟩ := affS_support_subset_range R n (affFace i v) w' hw' j
      rw [← hs, dist_stdSimplex_iff _ _ (by positivity)]
      intro c
      have heq : bary v c - realizeAff (affFace i v) s c =
          ∑ t : Fin (n + 1), s t * (bary v c - affFace i v t c) := by
        change bary v c - ∑ t : Fin (n + 1), s t * affFace i v t c = _
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one s, one_mul]
      rw [heq]
      calc |∑ t : Fin (n + 1), s t * (bary v c - affFace i v t c)|
          ≤ ∑ t : Fin (n + 1), |s t * (bary v c - affFace i v t c)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin (n + 1), s t * ((((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * r) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (show 0 ≤ s t from s.2.1 t)]
            exact mul_le_mul_of_nonneg_left
              ((dist_stdSimplex_iff _ _ (by positivity)).mp (dist_bary_vertex_le hr hv (i.succAbove t)) c)
              (s.2.1 t)
        _ = (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) * r := by
            rw [← Finset.sum_mul, stdSimplex.sum_eq_one s, one_mul]
    intro a b
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with | zero => simp; positivity | succ t => exact hbv t
    | succ s => cases b using Fin.cases with
      | zero => rw [dist_comm]; exact hbv s
      | succ t => exact (hih s t).trans (mul_le_mul_of_nonneg_right hfrac hr)

lemma affS_iter_diam_le (R : Type) [CommRing R] {k n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (v : AffSimp k n) (hv : HasDiamLE r v) (w : AffSimp k n)
    (hw : w ∈ ((affS R n)^[m] (Finsupp.single v 1)).support) :
    HasDiamLE (((n : ℝ) / (n + 1 : ℝ)) ^ m * r) w := by
  induction m generalizing w with
  | zero =>
    rw [Function.iterate_zero_apply] at hw
    have heq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst heq; simpa using hv
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hw
    have hexpand : affS R n ((affS R n)^[m] (Finsupp.single v 1)) =
        ∑ u ∈ ((affS R n)^[m] (Finsupp.single v 1)).support,
          ((affS R n)^[m] (Finsupp.single v 1) u) • affS R n (Finsupp.single u 1) := by
      conv_lhs => rw [← Finsupp.sum_single ((affS R n)^[m] (Finsupp.single v 1))]
      simp only [Finsupp.sum, map_sum]
      congr 1; ext u
      rw [show Finsupp.single u ((affS R n)^[m] (Finsupp.single v 1) u) =
          ((affS R n)^[m] (Finsupp.single v 1) u) • Finsupp.single u 1 by simp, map_smul]
    rw [hexpand] at hw
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    simpa only [pow_succ', mul_assoc] using
      affS_diam_le R n (by positivity) u (ih u hu) w (Finsupp.support_smul hwu)

lemma exists_small_affS_diam (R : Type) [CommRing R] {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ w ∈ ((affS R n)^[m] (Finsupp.single (idAff n) 1)).support,
      ∀ s t : Δ n, dist (realizeAff w s) (realizeAff w t) < δ := by
  have hlt : ((n : ℝ) / (n + 1 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hlt
  refine ⟨m, fun w hw s t => ?_⟩
  have hid : HasDiamLE 1 (idAff n) := fun i j => by
    rw [dist_stdSimplex_iff _ _ zero_le_one]
    intro c; simp only [idAff, stdSimplex.vertex_coe, Pi.single_apply]; split_ifs <;> norm_num
  have hdw := affS_iter_diam_le R m zero_le_one (idAff n) hid w hw
  rw [mul_one] at hdw
  exact (hasDiamLE_realizeAff (by positivity) hdw s t).trans_lt hm

def IsSmall {X : Type} [TopologicalSpace X] (U V : Set X) {n : ℕ} (σ : C(Δ n, X)) : Prop :=
  range σ ⊆ U ∨ range σ ⊆ V

def IsSmallChain (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) (x : SC R X n) : Prop :=
  ∀ σ ∈ x.support, IsSmall U V σ

lemma isSmall_comp {X : Type} [TopologicalSpace X] {U V : Set X} {m n : ℕ} {σ : C(Δ m, X)}
    (h : IsSmall U V σ) (f : C(Δ n, Δ m)) : IsSmall U V (σ.comp f) :=
  h.imp (fun hU _ ⟨s, hs⟩ => hU ⟨f s, hs⟩) (fun hV _ ⟨s, hs⟩ => hV ⟨f s, hs⟩)

lemma isSmallChain_zero (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : IsSmallChain R U V n 0 := by intro σ hσ; simp at hσ

lemma isSmallChain_add {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {x y : SC R X n} (hx : IsSmallChain R U V n x) (hy : IsSmallChain R U V n y) :
    IsSmallChain R U V n (x + y) := by
  classical
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact hx σ h
  · exact hy σ h

lemma isSmallChain_smul {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} (c : R) {x : SC R X n} (hx : IsSmallChain R U V n x) :
    IsSmallChain R U V n (c • x) :=
  fun σ hσ => hx σ (Finsupp.support_smul hσ)

lemma isSmallChain_sum {R : Type} [CommRing R] {X ι : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} (s : Finset ι) (f : ι → SC R X n) (hf : ∀ i ∈ s, IsSmallChain R U V n (f i)) :
    IsSmallChain R U V n (∑ i ∈ s, f i) := by
  classical
  intro σ hσ
  obtain ⟨i, hi, hσi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hσ)
  exact hf i hi σ hσi

lemma isSmallChain_bdry {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {x : SC R X (n + 1)} (hx : IsSmallChain R U V (n + 1) x) :
    IsSmallChain R U V n (bdry R n x) := by
  rw [show bdry R n x = bdry R n (Finsupp.sum x Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun σ hσ => ?_
  rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul, bdry_single]
  refine isSmallChain_smul _ (isSmallChain_sum _ _ fun i _ => isSmallChain_smul _ fun τ hτ => ?_)
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hτ) ▸ isSmall_comp (hx σ hσ) (faceMap i)

lemma isSmallChain_evalAff {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {k n : ℕ} {σ : C(Δ k, X)} (hσ : IsSmall U V σ) (α : AffChain R k n) :
    IsSmallChain R U V n (evalAff R σ α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [isSmallChain_zero]
  | add f g hf hg => rw [map_add]; exact isSmallChain_add hf hg
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v 1 by simp, map_smul, evalAff_single]
    exact isSmallChain_smul c fun τ hτ =>
      Finset.mem_singleton.mp (Finsupp.support_single_subset hτ) ▸ isSmall_comp hσ (realizeAff v)

lemma isSmallChain_subdiv {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {x : SC R X n} (hx : IsSmallChain R U V n x) :
    IsSmallChain R U V n (subdiv R n x) := by
  rw [show subdiv R n x = subdiv R n (Finsupp.sum x Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun σ hσ => ?_
  rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul, subdiv_single]
  exact isSmallChain_smul _ (isSmallChain_evalAff (hx σ hσ) _)

lemma isSmallChain_subdiv_iter {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} (m : ℕ) {x : SC R X n} (hx : IsSmallChain R U V n x) :
    IsSmallChain R U V n ((subdiv R n)^[m] x) := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact isSmallChain_subdiv ih

lemma isSmallChain_subdivH {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {x : SC R X n} (hx : IsSmallChain R U V n x) :
    IsSmallChain R U V (n + 1) (subdivH R n x) := by
  rw [show subdivH R n x = subdivH R n (Finsupp.sum x Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun σ hσ => ?_
  rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul, subdivH_single]
  exact isSmallChain_smul _ (isSmallChain_evalAff (hx σ hσ) _)

lemma exists_small_subdiv (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) {n : ℕ} (σ : C(Δ n, X)) :
    ∃ m : ℕ, IsSmallChain R U V n ((subdiv R n)^[m] (Finsupp.single σ 1)) := by
  have hc : ∀ s : Δ n, ∃ i : Bool, s ∈ if i then σ ⁻¹' U else σ ⁻¹' V := fun s =>
    (hcov ▸ mem_univ (σ s)).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  have hopen : ∀ i : Bool, IsOpen (if i then σ ⁻¹' U else σ ⁻¹' V) := fun i => by
    cases i; exact hV.preimage σ.continuous; exact hU.preimage σ.continuous
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen
    (fun s _ => mem_iUnion.mpr (hc s))
  obtain ⟨m, hm⟩ := exists_small_affS_diam R (n := n) hδ
  refine ⟨m, ?_⟩
  rw [show Finsupp.single σ (1 : R) = evalAff R σ (Finsupp.single (idAff n) 1) by
    simp [realizeAff_idAff], subdiv_iter_evalAff]
  set α := (affS R n)^[m] (Finsupp.single (idAff n) 1)
  rw [show evalAff R σ α = evalAff R σ (Finsupp.sum α Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun w hw => ?_
  rw [show Finsupp.single w (α w) = (α w) • Finsupp.single w 1 by simp, map_smul, evalAff_single]
  refine isSmallChain_smul _ fun τ hτ => ?_
  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
  subst heq
  let s₀ : Δ n := stdSimplex.vertex 0
  obtain ⟨i, hi⟩ := hleb (realizeAff w s₀) (mem_univ _)
  have hsub : range (realizeAff w) ⊆ Metric.ball (realizeAff w s₀) δ := by
    rintro _ ⟨t, rfl⟩; exact hm w hw t s₀
  cases i
  · exact Or.inr fun _ ⟨t, ht⟩ => ht ▸ hi (hsub ⟨t, rfl⟩)
  · exact Or.inl fun _ ⟨t, ht⟩ => ht ▸ hi (hsub ⟨t, rfl⟩)

def IsSmallWithFaces (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (U V : Set X) :
    ∀ {n : ℕ}, C(Δ n, X) → ℕ → Prop
  | 0, _, _ => True
  | n + 1, σ, m =>
    IsSmallChain R U V (n + 1) ((subdiv R (n + 1))^[m] (Finsupp.single σ 1)) ∧
    ∀ i : Fin (n + 2), IsSmallWithFaces R U V (sFace i σ) m

lemma isSmallWithFaces_mono {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} :
    ∀ {n : ℕ} {σ : C(Δ n, X)} {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      IsSmallWithFaces R U V σ m₁ → IsSmallWithFaces R U V σ m₂
  | 0, _, _, _, _, _ => trivial
  | n + 1, _, m₁, m₂, hle, ⟨hs, hf⟩ => by
    refine ⟨?_, fun i => isSmallWithFaces_mono hle (hf i)⟩
    rw [show m₂ = (m₂ - m₁) + m₁ by omega, Function.iterate_add_apply]
    exact isSmallChain_subdiv_iter (m₂ - m₁) hs

lemma isSmallWithFaces_of_isSmall {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} :
    ∀ {n : ℕ} {σ : C(Δ n, X)}, IsSmall U V σ → IsSmallWithFaces R U V σ 0
  | 0, _, _ => trivial
  | n + 1, _, hσ =>
    ⟨by
      simp only [Function.iterate_zero_apply]
      exact fun τ hτ => Finset.mem_singleton.mp (Finsupp.support_single_subset hτ) ▸ hσ,
     fun i => isSmallWithFaces_of_isSmall (isSmall_comp hσ (faceMap i))⟩

lemma exists_isSmallWithFaces (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) :
    ∀ {n : ℕ} (σ : C(Δ n, X)), ∃ m : ℕ, IsSmallWithFaces R U V σ m
  | 0, _ => ⟨0, trivial⟩
  | n + 1, σ => by
    obtain ⟨m₀, hm₀⟩ := exists_small_subdiv R hU hV hcov σ
    choose mf hmf using fun i : Fin (n + 2) => exists_isSmallWithFaces R hU hV hcov (sFace i σ)
    let M := max m₀ (Finset.univ.sup mf)
    refine ⟨M, ?_, fun i => isSmallWithFaces_mono ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) (hmf i)⟩
    rw [show M = (M - m₀) + m₀ by omega, Function.iterate_add_apply]
    exact isSmallChain_subdiv_iter (M - m₀) hm₀

noncomputable def rhoMin (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) {n : ℕ}
    (σ : C(Δ n, X)) : ℕ := by
  classical exact Nat.find (exists_isSmallWithFaces R hU hV hcov σ)

lemma rhoMin_spec (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) {n : ℕ}
    (σ : C(Δ n, X)) : IsSmallWithFaces R U V σ (rhoMin R hU hV hcov σ) := by
  classical exact Nat.find_spec (exists_isSmallWithFaces R hU hV hcov σ)

lemma rhoMin_zero_of_isSmall (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) {n : ℕ}
    {σ : C(Δ n, X)} (hσ : IsSmall U V σ) : rhoMin R hU hV hcov σ = 0 := by
  classical exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (isSmallWithFaces_of_isSmall hσ))

lemma rhoMin_zero_deg (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ)
    (σ : C(Δ 0, X)) : rhoMin R hU hV hcov σ = 0 := by
  classical exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (show IsSmallWithFaces R U V σ 0 from trivial))

lemma rhoMin_face_le (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) {n : ℕ}
    (σ : C(Δ (n + 1), X)) (i : Fin (n + 2)) :
    rhoMin R hU hV hcov (sFace i σ) ≤ rhoMin R hU hV hcov σ := by
  classical exact Nat.find_min' _ ((rhoMin_spec R hU hV hcov σ).2 i)

noncomputable def DOp (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (m n : ℕ) :
    SC R X n →ₗ[R] SC R X (n + 1) :=
  ∑ j ∈ Finset.range m, (subdivH R n).comp ((subdiv R n) ^ j)

@[simp]
lemma DOp_zero (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ) :
    DOp R (X := X) 0 n = 0 := by simp [DOp]

lemma subdiv_pow_apply (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n j : ℕ)
    (x : SC R X n) : ((subdiv R n) ^ j) x = (subdiv R n)^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']

lemma DOp_apply (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (m n : ℕ)
    (x : SC R X n) : DOp R m n x = ∑ j ∈ Finset.range m, subdivH R n ((subdiv R n)^[j] x) := by
  simp [DOp, LinearMap.sum_apply, subdiv_pow_apply]

lemma DOp_succ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (m n : ℕ)
    (x : SC R X n) : DOp R (m + 1) n x = DOp R m n x + subdivH R n ((subdiv R n)^[m] x) := by
  simp [DOp_apply, Finset.sum_range_succ]

lemma bdry_subdiv_iter (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (m n : ℕ)
    (x : SC R X (n + 1)) :
    bdry R n ((subdiv R (n + 1))^[m] x) = (subdiv R n)^[m] (bdry R n x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', bdry_subdiv, ih, Function.iterate_succ_apply']

lemma bdry_DOp_succ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (m n : ℕ)
    (x : SC R X (n + 1)) :
    bdry R (n + 1) (DOp R m (n + 1) x) + DOp R m n (bdry R n x) = x - (subdiv R (n + 1))^[m] x := by
  induction m with
  | zero => simp [DOp_zero]
  | succ m ih =>
    rw [DOp_succ, DOp_succ, map_add]
    have hstep := subdivH_homotopy_succ R n ((subdiv R (n + 1))^[m] x)
    rw [bdry_subdiv_iter] at hstep
    calc _ = (bdry R (n + 1) (DOp R m (n + 1) x) + DOp R m n (bdry R n x)) +
             (bdry R (n + 1) (subdivH R (n + 1) ((subdiv R (n + 1))^[m] x)) +
               subdivH R n ((subdiv R n)^[m] (bdry R n x))) := by abel
      _ = (x - (subdiv R (n + 1))^[m] x) +
             ((subdiv R (n + 1))^[m] x - subdiv R (n + 1) ((subdiv R (n + 1))^[m] x)) := by rw [ih, hstep]
      _ = x - (subdiv R (n + 1))^[m + 1] x := by rw [Function.iterate_succ_apply']; abel

lemma DOp_sub_small {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {x : SC R X n}
    (hx : IsSmallChain R U V n ((subdiv R n)^[m₁] x)) :
    IsSmallChain R U V (n + 1) (DOp R m₂ n x - DOp R m₁ n x) := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; simp [isSmallChain_zero]
  | succ m₂ ih =>
    by_cases h : m₁ = m₂ + 1
    · subst h; simp [isSmallChain_zero]
    · have heq : DOp R (m₂ + 1) n x - DOp R m₁ n x =
          (DOp R m₂ n x - DOp R m₁ n x) + subdivH R n ((subdiv R n)^[m₂] x) := by
        rw [DOp_succ]; abel
      rw [heq]
      refine isSmallChain_add (ih (by omega)) (isSmallChain_subdivH ?_)
      rw [show m₂ = (m₂ - m₁) + m₁ by omega, Function.iterate_add_apply]
      exact isSmallChain_subdiv_iter (m₂ - m₁) hx

noncomputable def Drho (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ) :
    SC R X n →ₗ[R] SC R X (n + 1) :=
  Finsupp.linearCombination R fun σ =>
    DOp R (rhoMin R hU hV hcov σ) n (Finsupp.single σ 1)

@[simp]
lemma Drho_single (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ)
    (σ : C(Δ n, X)) :
    Drho R hU hV hcov n (Finsupp.single σ 1) =
      DOp R (rhoMin R hU hV hcov σ) n (Finsupp.single σ 1) := by simp [Drho]

lemma Drho_zero_eq_zero (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (x : SC R X 0) :
    Drho R hU hV hcov 0 x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, Drho_single,
      rhoMin_zero_deg, DOp_zero]; simp

lemma Drho_isSmallChain_of_isSmall (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ)
    {x : SC R X n} (hx : IsSmallChain R U V n x) :
    Drho R hU hV hcov n x = 0 := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul,
    Drho_single, rhoMin_zero_of_isSmall R hU hV hcov (hx σ hσ), DOp_zero]; simp

noncomputable def Srho (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) :
    ∀ n : ℕ, SC R X n →ₗ[R] SC R X n
  | 0 => LinearMap.id
  | n + 1 => LinearMap.id - (bdry R (n + 1)).comp (Drho R hU hV hcov (n + 1)) -
      (Drho R hU hV hcov n).comp (bdry R n)

lemma bdry_Srho (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ)
    (x : SC R X (n + 1)) :
    bdry R n (Srho R hU hV hcov (n + 1) x) = Srho R hU hV hcov n (bdry R n x) := by
  cases n with
  | zero => simp [Srho, bdry_bdry, Drho_zero_eq_zero]
  | succ n => simp [Srho, map_sub, bdry_bdry]

lemma Srho_of_isSmallChain (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ)
    {x : SC R X n} (hx : IsSmallChain R U V n x) :
    Srho R hU hV hcov n x = x := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [Srho, Drho_isSmallChain_of_isSmall R hU hV hcov (n + 1) hx,
      Drho_isSmallChain_of_isSmall R hU hV hcov n (isSmallChain_bdry hx)]

lemma Srho_isSmallChain (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ)
    (x : SC R X n) :
    IsSmallChain R U V n (Srho R hU hV hcov n x) := by
  cases n with
  | zero =>
    intro σ _
    rcases (hcov ▸ mem_univ (σ (stdSimplex.vertex 0))) with h | h
    · exact Or.inl fun _ ⟨s, hs⟩ => by rwa [← hs, show s = stdSimplex.vertex 0 from Subsingleton.elim _ _]
    · exact Or.inr fun _ ⟨s, hs⟩ => by rwa [← hs, show s = stdSimplex.vertex 0 from Subsingleton.elim _ _]
  | succ n =>
    rw [show Srho R hU hV hcov (n + 1) x =
      Srho R hU hV hcov (n + 1) (Finsupp.sum x Finsupp.single) by rw [Finsupp.sum_single]]
    rw [Finsupp.sum, map_sum]
    refine isSmallChain_sum _ _ fun σ _ => ?_
    rw [show Finsupp.single σ (x σ) = (x σ) • Finsupp.single σ 1 by simp, map_smul]
    refine isSmallChain_smul _ ?_
    let m := rhoMin R hU hV hcov σ
    have hspec := rhoMin_spec R hU hV hcov σ
    have heq : Srho R hU hV hcov (n + 1) (Finsupp.single σ 1) =
        (subdiv R (n + 1))^[m] (Finsupp.single σ 1) +
        (DOp R m n (bdry R n (Finsupp.single σ 1)) - Drho R hU hV hcov n (bdry R n (Finsupp.single σ 1))) := by
      simp only [Srho, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, Drho_single]
      have htel := bdry_DOp_succ R m n (Finsupp.single σ 1)
      have : Finsupp.single σ 1 - bdry R (n + 1) (DOp R m (n + 1) (Finsupp.single σ 1)) =
          (subdiv R (n + 1))^[m] (Finsupp.single σ 1) + DOp R m n (bdry R n (Finsupp.single σ 1)) := by
        calc _ = (bdry R (n + 1) (DOp R m (n + 1) (Finsupp.single σ 1)) +
                  DOp R m n (bdry R n (Finsupp.single σ 1)) +
                  (subdiv R (n + 1))^[m] (Finsupp.single σ 1)) -
                  bdry R (n + 1) (DOp R m (n + 1) (Finsupp.single σ 1)) := by rw [htel]; abel
          _ = _ := by abel
      calc _ = (Finsupp.single σ 1 - bdry R (n + 1) (DOp R m (n + 1) (Finsupp.single σ 1))) -
                Drho R hU hV hcov n (bdry R n (Finsupp.single σ 1)) := rfl
        _ = _ := by rw [this]; abel
    rw [heq]
    refine isSmallChain_add hspec.1 ?_
    rw [bdry_single, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine isSmallChain_sum _ _ fun i _ => ?_
    rw [map_smul, map_smul, ← smul_sub, Drho_single]
    refine isSmallChain_smul _ ?_
    cases n with
    | zero =>
      have hτ : IsSmall U V (sFace i σ) := by
        rcases (hcov ▸ mem_univ (sFace i σ (stdSimplex.vertex 0))) with h | h
        · exact Or.inl fun _ ⟨s, hs⟩ => by rwa [← hs, show s = stdSimplex.vertex 0 from Subsingleton.elim _ _]
        · exact Or.inr fun _ ⟨s, hs⟩ => by rwa [← hs, show s = stdSimplex.vertex 0 from Subsingleton.elim _ _]
      have hsub := DOp_sub_small (R := R) (Nat.zero_le m) (x := Finsupp.single (sFace i σ) 1)
        (fun ρ hρ => Finset.mem_singleton.mp (Finsupp.support_single_subset hρ) ▸ hτ)
      rw [DOp_zero, LinearMap.zero_apply, sub_zero] at hsub
      simpa [rhoMin_zero_deg R hU hV hcov (sFace i σ), DOp_zero] using hsub
    | succ n' =>
      exact DOp_sub_small (rhoMin_face_le R hU hV hcov σ i) (rhoMin_spec R hU hV hcov (sFace i σ)).1

/-- The submodule of `{U, V}`-small singular `n`-chains. -/
def SCsmallSub (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Submodule R (SC R X n) where
  carrier := {x | IsSmallChain R U V n x}
  add_mem' hx hy := isSmallChain_add hx hy
  zero_mem' := isSmallChain_zero R U V n
  smul_mem' c _ hx := isSmallChain_smul c hx

/-- The `{U, V}`-small singular chain complex. -/
noncomputable def SCsmall (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (U V : Set X) : ChCpx R where
  X n := ↥(SCsmallSub R U V n)
  d n := (bdry R n).restrict fun _ hx => isSmallChain_bdry hx
  d_comp_d n x := Subtype.ext (bdry_bdry R n x.1)

noncomputable def incSmall (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (U V : Set X) : ChCpx.Map (SCsmall R U V) (SCpx R X) where
  f n := (SCsmallSub R U V n).subtype
  comm _ _ := rfl

lemma incSmall_isQuasiIso (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) :
    (incSmall R U V).IsQuasiIso := by
  let ψ : ChCpx.Map (SCpx R X) (SCsmall R U V) :=
    { f := fun n => (Srho R hU hV hcov n).codRestrict (SCsmallSub R U V n)
        (Srho_isSmallChain R hU hV hcov n)
      comm := fun n x => Subtype.ext (bdry_Srho R hU hV hcov n x) }
  refine ChCpx.Map.isQuasiIso_of_homotopyEquiv (incSmall R U V) ψ ?_ ?_
  · refine ⟨fun _ => 0, fun x => Subtype.ext ?_, fun n x => Subtype.ext ?_⟩
    · change (0 : SC R X 0) = Srho R hU hV hcov 0 x.1 - x.1; simp [Srho]
    · simp only [LinearMap.zero_apply, map_zero, add_zero]
      change (0 : SC R X (n + 1)) = Srho R hU hV hcov (n + 1) x.1 - x.1
      rw [Srho_of_isSmallChain R hU hV hcov (n + 1) x.2, sub_self]
  · refine ⟨fun n => -Drho R hU hV hcov n, fun x => ?_, fun n x => ?_⟩
    · change bdry R 0 (-Drho R hU hV hcov 0 x) = Srho R hU hV hcov 0 x - x
      rw [map_neg, Drho_zero_eq_zero]; simp [Srho]
    · change bdry R (n + 1) (-Drho R hU hV hcov (n + 1) x) + (-Drho R hU hV hcov n (bdry R n x)) =
        Srho R hU hV hcov (n + 1) x - x
      rw [map_neg]; simp only [Srho, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      abel

noncomputable def incU {X : Type} [TopologicalSpace X] (U : Set X) : C(↥U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma isSmallChain_pushU (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) (a : SC R ↥U n) : IsSmallChain R U V n (pushSC R (incU U) n a) := by
  rw [show pushSC R (incU U) n a = pushSC R (incU U) n (Finsupp.sum a Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun σ _ => ?_
  rw [show Finsupp.single σ (a σ) = (a σ) • Finsupp.single σ 1 by simp, map_smul, pushSC_single]
  exact isSmallChain_smul _ fun τ hτ =>
    Finset.mem_singleton.mp (Finsupp.support_single_subset hτ) ▸ Or.inl fun _ ⟨s, hs⟩ => hs ▸ (σ s).2

lemma isSmallChain_pushV (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) (b : SC R ↥V n) : IsSmallChain R U V n (pushSC R (incU V) n b) := by
  rw [show pushSC R (incU V) n b = pushSC R (incU V) n (Finsupp.sum b Finsupp.single) by rw [Finsupp.sum_single]]
  rw [Finsupp.sum, map_sum]
  refine isSmallChain_sum _ _ fun σ _ => ?_
  rw [show Finsupp.single σ (b σ) = (b σ) • Finsupp.single σ 1 by simp, map_smul, pushSC_single]
  exact isSmallChain_smul _ fun τ hτ =>
    Finset.mem_singleton.mp (Finsupp.support_single_subset hτ) ▸ Or.inr fun _ ⟨s, hs⟩ => hs ▸ (σ s).2

lemma split_smallChain {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {z : SC R X n} (hz : IsSmallChain R U V n z) :
    ∃ (a : SC R ↥U n) (b : SC R ↥V n),
      pushSC R (incU U) n a + pushSC R (incU V) n b = z := by
  classical
  have hlift : ∀ (S : Set X) (σ : C(Δ n, X)), range σ ⊆ S →
      ∃ τ : C(Δ n, ↥S), (incU S).comp τ = σ :=
    fun S σ hσ => ⟨⟨fun s => ⟨σ s, hσ ⟨s, rfl⟩⟩, σ.continuous.subtype_mk _⟩, rfl⟩
  let AU : Finset C(Δ n, X) := z.support.filter (fun σ => range σ ⊆ U)
  let AV : Finset C(Δ n, X) := z.support.filter (fun σ => ¬ range σ ⊆ U)
  choose τU hτU using fun σ (hσ : σ ∈ AU) => hlift U σ (Finset.mem_filter.mp hσ).2
  choose τV hτV using fun σ (hσ : σ ∈ AV) =>
    hlift V σ ((hz σ (Finset.mem_filter.mp hσ).1).resolve_left (Finset.mem_filter.mp hσ).2)
  refine ⟨∑ σ : AU, Finsupp.single (τU σ.1 σ.2) (z σ.1),
          ∑ σ : AV, Finsupp.single (τV σ.1 σ.2) (z σ.1), ?_⟩
  simp only [map_sum, pushSC_single, hτU, hτV]
  rw [Finset.sum_coe_sort AU (fun σ => Finsupp.single σ (z σ)),
      Finset.sum_coe_sort AV (fun σ => Finsupp.single σ (z σ)),
      ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  have hunion : AU ∪ AV = z.support := by
    ext σ; simp only [AU, AV, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => by by_cases hu : range σ ⊆ U; exact Or.inl ⟨h, hu⟩; exact Or.inr ⟨h, hu⟩⟩
  rw [hunion]; exact Finsupp.sum_single z

lemma pullback_inter {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {a : SC R ↥U n} {b : SC R ↥V n}
    (heq : pushSC R (incU U) n a = pushSC R (incU V) n b) :
    ∃ u : SC R ↥(U ∩ V) n,
      pushSC R ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ n u = a := by
  let incUV : C(↥(U ∩ V), ↥U) :=
    ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
  have hmemV : ∀ σ ∈ a.support, range ((incU U).comp σ) ⊆ V := by
    intro σ hσ
    have h1 : (incU U).comp σ ∈ (pushSC R (incU U) n a).support := by
      have : (pushSC R (incU U) n a) ((incU U).comp σ) = a σ := by
        simpa [pushSC] using Finsupp.mapDomain_apply
          (fun σ₁ σ₂ h => by apply ContinuousMap.ext; intro s; exact Subtype.ext (DFunLike.congr_fun h s)) a σ
      exact Finsupp.mem_support_iff.mpr (this ▸ Finsupp.mem_support_iff.mp hσ)
    rw [heq] at h1
    obtain ⟨τ, _, hcomp⟩ := mem_support_mapDomain_of_inj h1
    rintro _ ⟨s, rfl⟩
    exact (DFunLike.congr_fun hcomp s : (τ s).val = (σ s).val) ▸ (τ s).2
  choose w hw using fun σ : a.support =>
    show ∃ w : C(Δ n, ↥(U ∩ V)), incUV.comp w = σ.1 from
      ⟨⟨fun s => ⟨(σ.1 s).val, ⟨(σ.1 s).2, hmemV σ.1 σ.2 ⟨s, rfl⟩⟩⟩,
        (continuous_subtype_val.comp σ.1.continuous).subtype_mk _⟩, rfl⟩
  refine ⟨∑ σ : a.support, Finsupp.single (w σ) (a σ.1), ?_⟩
  simp only [map_sum, pushSC_single]
  change ∑ x : a.support, Finsupp.single (incUV.comp (w x)) (a x.1) = a
  rw [Finset.sum_congr rfl fun x _ => by rw [hw x]]
  exact (Finset.sum_coe_sort a.support (fun σ => Finsupp.single σ (a σ))).trans (Finsupp.sum_single a)

/-- Excision isomorphism: for any open cover `{U, V}` of `X`, the inclusion
`SC(V) / SC(U ∩ V) → SC(X) / SC(U)` is a quasi-isomorphism. -/
lemma excision_isQuasiIso (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) :
    let iUV : C(↥(U ∩ V), ↥V) := ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩
    let iVU : C(↥(U ∩ V), ↥U) := ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
    (ChCpx.quotMap (i := pushMap R iUV) (j := pushMap R (incU U))
      (pushMap R iVU) (pushMap R (incU V)) (fun q a => by
        change pushSC R (incU V) q (pushSC R iUV q a) = pushSC R (incU U) q (pushSC R iVU q a)
        rw [pushSC_comp, pushSC_comp]; rfl)).IsQuasiIso := by
  intro iUV iVU
  let iUs : ChCpx.Map (SCpx R ↥U) (SCsmall R U V) :=
    { f := fun n =>
        { toFun := fun a => ⟨pushSC R (incU U) n a, isSmallChain_pushU R U V n a⟩
          map_add' := fun a b => Subtype.ext (map_add _ a b)
          map_smul' := fun r a => Subtype.ext (map_smul _ r a) }
      comm := fun n a => Subtype.ext (bdry_pushSC R (incU U) n a) }
  let iVs : ChCpx.Map (SCpx R ↥V) (SCsmall R U V) :=
    { f := fun n =>
        { toFun := fun b => ⟨pushSC R (incU V) n b, isSmallChain_pushV R U V n b⟩
          map_add' := fun a b => Subtype.ext (map_add _ a b)
          map_smul' := fun r a => Subtype.ext (map_smul _ r a) }
      comm := fun n b => Subtype.ext (bdry_pushSC R (incU V) n b) }
  have h1 : ∀ q a, iVs.f q ((pushMap R iUV).f q a) = iUs.f q ((pushMap R iVU).f q a) :=
    fun q a => Subtype.ext (by
      change pushSC R (incU V) q (pushSC R iUV q a) = pushSC R (incU U) q (pushSC R iVU q a)
      rw [pushSC_comp, pushSC_comp]; rfl)
  let q1 := ChCpx.quotMap (i := pushMap R iUV) (j := iUs) (pushMap R iVU) iVs h1
  let q2 := ChCpx.quotMap (i := iUs) (j := pushMap R (incU U)) (ChCpx.Map.id _) (incSmall R U V)
    (fun _ _ => rfl)
  -- `q1` is a strict degreewise bijection!
  have hq1_bij : ∀ n, Function.Bijective (q1.f n) := fun n => by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Submodule.Quotient.induction_on with
      | H b =>
        have hmem : iVs.f n b ∈ LinearMap.range (iUs.f n) := (Submodule.Quotient.mk_eq_zero _).mp hx
        obtain ⟨a, ha⟩ := hmem
        have heq : pushSC R (incU V) n b = pushSC R (incU U) n a := (congrArg Subtype.val ha).symm
        obtain ⟨u, hu⟩ := pullback_inter (U := V) (V := U) heq
        let swap : C(↥(V ∩ U), ↥(U ∩ V)) :=
          ⟨fun p => ⟨p.1, ⟨p.2.2, p.2.1⟩⟩, continuous_subtype_val.subtype_mk _⟩
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨pushSC R swap n u, ?_⟩
        change pushSC R iUV n (pushSC R swap n u) = b
        rw [pushSC_comp]
        exact hu
    · intro y
      induction y using Submodule.Quotient.induction_on with
      | H z =>
        obtain ⟨a, b, hab⟩ := split_smallChain z.2
        refine ⟨Submodule.Quotient.mk b, ?_⟩
        change Submodule.Quotient.mk (iVs.f n b) = Submodule.Quotient.mk z
        rw [← sub_eq_zero]
        change Submodule.Quotient.mk (iVs.f n b - z) = 0
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨-a, ?_⟩
        apply Subtype.ext
        change pushSC R (incU U) n (-a) = pushSC R (incU V) n b - z.1
        rw [map_neg, ← hab]; abel
  have hq1_qi : q1.IsQuasiIso := by
    let eQ (n : ℕ) := LinearEquiv.ofBijective (q1.f n) (hq1_bij n)
    let q1inv : ChCpx.Map (ChCpx.Quot (SCsmall R U V) (SCpx R ↥U) iUs)
        (ChCpx.Quot (SCpx R ↥V) (SCpx R ↥(U ∩ V)) (pushMap R iUV)) :=
      { f := fun n => (eQ n).symm.toLinearMap
        comm := fun n y => (hq1_bij n).1 (by
          change q1.f n (((SCpx R ↥V).Quot (SCpx R ↥(U ∩ V)) (pushMap R iUV)).d n ((eQ (n + 1)).symm y)) =
            q1.f n ((eQ n).symm (((SCsmall R U V).Quot (SCpx R ↥U) iUs).d n y))
          have hR : q1.f n ((eQ n).symm (((SCsmall R U V).Quot (SCpx R ↥U) iUs).d n y)) =
              ((SCsmall R U V).Quot (SCpx R ↥U) iUs).d n y := (eQ n).apply_symm_apply _
          have hL : q1.f (n + 1) ((eQ (n + 1)).symm y) = y := (eQ (n + 1)).apply_symm_apply y
          rw [hR, ← q1.comm, hL]) }
    refine ChCpx.Map.isQuasiIso_of_homotopyEquiv q1 q1inv
      ⟨fun _ => 0,
        fun x => by
          simp only [LinearMap.zero_apply, map_zero]
          change 0 = (eQ 0).symm (q1.f 0 x) - x
          rw [show (eQ 0).symm (q1.f 0 x) = x from (eQ 0).symm_apply_apply x, sub_self],
        fun n x => by
          simp only [LinearMap.zero_apply, map_zero, add_zero]
          change 0 = (eQ (n + 1)).symm (q1.f (n + 1) x) - x
          rw [show (eQ (n + 1)).symm (q1.f (n + 1) x) = x from (eQ (n + 1)).symm_apply_apply x, sub_self]⟩
      ⟨fun _ => 0,
        fun y => by
          simp only [LinearMap.zero_apply, map_zero]
          change 0 = q1.f 0 ((eQ 0).symm y) - y
          rw [show q1.f 0 ((eQ 0).symm y) = y from (eQ 0).apply_symm_apply y, sub_self],
        fun n y => by
          simp only [LinearMap.zero_apply, map_zero, add_zero]
          change 0 = q1.f (n + 1) ((eQ (n + 1)).symm y) - y
          rw [show q1.f (n + 1) ((eQ (n + 1)).symm y) = y from (eQ (n + 1)).apply_symm_apply y, sub_self]⟩
  have hq2_qi : q2.IsQuasiIso :=
    ChCpx.quotMap_isQuasiIso (i := iUs) (j := pushMap R (incU U))
      (fun q a₁ a₂ h => pushSC_injective R (incU U) Subtype.val_injective q (congrArg Subtype.val h))
      (fun q => pushSC_injective R (incU U) Subtype.val_injective q)
      (ChCpx.Map.id (SCpx R ↥U)) (incSmall R U V) (fun _ _ => rfl)
      (ChCpx.Map.IsQuasiIso.id (SCpx R ↥U)) (incSmall_isQuasiIso R hU hV hcov)
  have heq : q2.comp q1 =
      ChCpx.quotMap (i := pushMap R iUV) (j := pushMap R (incU U))
        (pushMap R iVU) (pushMap R (incU V)) (fun q a => by
          change pushSC R (incU V) q (pushSC R iUV q a) = pushSC R (incU U) q (pushSC R iVU q a)
          rw [pushSC_comp, pushSC_comp]; rfl) :=
    ChCpx.Map.ext fun n x => by
      obtain ⟨b, rfl⟩ := ChCpx.quot_mk_surj (pushMap R iUV) n x
      rfl
  rw [← heq]
  exact hq2_qi.comp hq1_qi

/-! ## Section 3c: Prism homotopy operator, homotopy invariance, and contractibility -/

abbrev I := unitInterval

def uIdx {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  ⟨if k.val ≤ j.val then k.val else k.val - 1, by split_ifs <;> omega⟩

noncomputable def prismMap {n : ℕ} (j : Fin (n + 1)) : C(Δ (n + 1), I × Δ n) :=
  ⟨fun s =>
    (⟨∑ k : Fin (n + 2), if j.val < k.val then s k else 0,
      ⟨Finset.sum_nonneg fun k _ => by split_ifs; exact s.2.1 k; exact le_rfl,
       (Finset.sum_le_sum fun k _ => by split_ifs; exact le_rfl; exact s.2.1 k).trans_eq s.2.2⟩⟩,
     ⟨fun r => ∑ k : Fin (n + 2), if uIdx j k = r then s k else 0,
      ⟨fun r => Finset.sum_nonneg fun k _ => by split_ifs; exact s.2.1 k; exact le_rfl, by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_ite_eq]
        simp [Finset.mem_univ]⟩⟩),
   Continuous.prodMk
     (Continuous.subtype_mk (continuous_finsetSum _ fun k _ => by
       by_cases h : j.val < k.val
       · simp only [h, ↓reduceIte]; exact (continuous_apply k).comp continuous_subtype_val
       · simp only [h, ↓reduceIte]; exact continuous_const) _)
     (Continuous.subtype_mk (continuous_pi fun r => continuous_finsetSum _ fun k _ => by
       by_cases h : uIdx j k = r
       · simp only [h, ↓reduceIte]; exact (continuous_apply k).comp continuous_subtype_val
       · simp only [h, ↓reduceIte]; exact continuous_const) _)⟩

lemma prismMap_comp_faceMap_eq_sum {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2)) (s : Δ n) :
    (prismMap j (faceMap i s)).1.val =
      ∑ k : Fin (n + 1), (if j.val < (i.succAbove k).val then s k else 0) ∧
    ∀ r : Fin (n + 1), (prismMap j (faceMap i s)).2 r =
      ∑ k : Fin (n + 1), (if uIdx j (i.succAbove k) = r then s k else 0) := by
  have hsum : ∀ (P : Fin (n + 2) → ℝ),
      ∑ m : Fin (n + 2), P m * faceMap i s m = ∑ k : Fin (n + 1), P (i.succAbove k) * s k := by
    intro P
    rw [Fin.sum_univ_succAbove _ i]
    have hzero : faceMap i s i = 0 := by rw [faceMap_apply_eq_sum]; simp [Fin.succAbove_ne]
    rw [hzero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; rw [faceMap_apply_eq_sum]
    have : (Finset.univ.filter fun u : Fin (n + 1) => i.succAbove u = i.succAbove k) = {k} := by
      ext u; simp [Fin.succAbove_right_injective.eq_iff]
    rw [this, Finset.sum_singleton]
  constructor
  · change ∑ m : Fin (n + 2), (if j.val < m.val then faceMap i s m else 0) = _
    have := hsum (fun m => if j.val < m.val then 1 else 0)
    simpa [ite_mul] using this
  · intro r
    change ∑ m : Fin (n + 2), (if uIdx j m = r then faceMap i s m else 0) = _
    have := hsum (fun m => if uIdx j m = r then 1 else 0)
    simpa [ite_mul] using this

lemma prismMap_zero_face_zero {n : ℕ} (s : Δ n) :
    prismMap (0 : Fin (n + 1)) (faceMap 0 s) = ((1 : I), s) := by
  have ⟨h1, h2⟩ := prismMap_comp_faceMap_eq_sum (0 : Fin (n + 1)) 0 s
  apply Prod.ext
  · apply Subtype.ext; rw [h1]
    simp only [Fin.val_zero, Fin.succAbove_zero, Fin.val_succ, Nat.succ_pos, ↓reduceIte]
    exact s.2.2
  · ext r; rw [h2 r]
    have : ∀ k : Fin (n + 1), uIdx (0 : Fin (n + 1)) (Fin.succAbove 0 k) = k := by
      intro k; ext; simp [uIdx]
    simp_rw [this, Finset.sum_ite_eq']; simp

lemma prismMap_last_face_last {n : ℕ} (s : Δ n) :
    prismMap (Fin.last n) (faceMap (Fin.last (n + 1)) s) = ((0 : I), s) := by
  have ⟨h1, h2⟩ := prismMap_comp_faceMap_eq_sum (Fin.last n) (Fin.last (n + 1)) s
  apply Prod.ext
  · apply Subtype.ext; rw [h1]
    have : ∀ k : Fin (n + 1), ¬ ((Fin.last n).val < ((Fin.last (n + 1)).succAbove k).val) := by
      intro k; simp [Fin.succAbove_last]; omega
    simp only [this, ↓reduceIte, Finset.sum_const_zero]; rfl
  · ext r; rw [h2 r]
    have : ∀ k : Fin (n + 1), uIdx (Fin.last n) ((Fin.last (n + 1)).succAbove k) = k := by
      intro k; ext; simp [uIdx, Fin.succAbove_last]; omega
    simp_rw [this, Finset.sum_ite_eq']; simp

lemma prismMap_diag {n : ℕ} (j : Fin (n + 1)) (s : Δ (n + 1)) :
    prismMap j.castSucc (faceMap j.succ.castSucc s) =
    prismMap j.succ (faceMap j.succ.castSucc s) := by
  have ⟨ha1, ha2⟩ := prismMap_comp_faceMap_eq_sum j.castSucc j.succ.castSucc s
  have ⟨hb1, hb2⟩ := prismMap_comp_faceMap_eq_sum j.succ j.succ.castSucc s
  apply Prod.ext
  · apply Subtype.ext; rw [ha1, hb1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : j.castSucc.val < (j.succ.castSucc.succAbove k).val ↔
        j.succ.val < (j.succ.castSucc.succAbove k).val := by
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    exact if_congr hiff rfl rfl
  · ext r; rw [ha2 r, hb2 r]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : uIdx j.castSucc (j.succ.castSucc.succAbove k) =
        uIdx j.succ (j.succ.castSucc.succAbove k) := by
      ext
      simp only [uIdx, Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    exact if_congr (by rw [heq]) rfl rfl

lemma prismMap_face_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : i.val ≤ j.val)
    (s : Δ (n + 1)) :
    prismMap j.succ (faceMap i.castSucc s) =
      ((prismMap j s).1, faceMap i (prismMap j s).2) := by
  have ⟨ha1, ha2⟩ := prismMap_comp_faceMap_eq_sum j.succ i.castSucc s
  apply Prod.ext
  · apply Subtype.ext; rw [ha1]
    change ∑ k : Fin (n + 2), (if j.succ.val < (i.castSucc.succAbove k).val then s k else 0) =
           ∑ k : Fin (n + 2), (if j.val < k.val then s k else 0)
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : j.succ.val < (i.castSucc.succAbove k).val ↔ j.val < k.val := by
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    exact if_congr hiff rfl rfl
  · ext r; rw [ha2 r, faceMap_apply_eq_sum]
    change ∑ k : Fin (n + 2), (if uIdx j.succ (i.castSucc.succAbove k) = r then s k else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) => i.succAbove u = r),
        ∑ k : Fin (n + 2), (if uIdx j k = u then s k else 0)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : uIdx j.succ (i.castSucc.succAbove k) = i.succAbove (uIdx j k) := by
      have hsu : ∀ {m} (a : Fin (m + 1)) (b : Fin m),
          (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
        intro m a b; unfold Fin.succAbove
        by_cases hlt : b.castSucc < a
        · rw [if_pos hlt, if_pos (by simpa [Fin.lt_def] using hlt)]; rfl
        · rw [if_neg hlt, if_neg (by simpa [Fin.lt_def] using hlt)]; rfl
      ext
      simp only [uIdx, hsu, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    rw [heq]
    by_cases hm : i.succAbove (uIdx j k) = r
    · simp only [hm, ↓reduceIte]
      have huniq : Finset.univ.filter (fun u : Fin (n + 1) => i.succAbove u = r) = {uIdx j k} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hu => Fin.succAbove_right_injective (hu.trans hm.symm), fun hu => hu ▸ hm⟩
      rw [huniq, Finset.sum_singleton]; simp
    · simp only [hm, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun u hu => ?_
      have hne : uIdx j k ≠ u := fun h' => hm (h' ▸ (Finset.mem_filter.mp hu).2)
      simp [hne]

lemma prismMap_face_gt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.val < i.val)
    (s : Δ (n + 1)) :
    prismMap j.castSucc (faceMap i.succ s) =
      ((prismMap j s).1, faceMap i (prismMap j s).2) := by
  have ⟨ha1, ha2⟩ := prismMap_comp_faceMap_eq_sum j.castSucc i.succ s
  apply Prod.ext
  · apply Subtype.ext; rw [ha1]
    change ∑ k : Fin (n + 2), (if j.castSucc.val < (i.succ.succAbove k).val then s k else 0) =
           ∑ k : Fin (n + 2), (if j.val < k.val then s k else 0)
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : j.castSucc.val < (i.succ.succAbove k).val ↔ j.val < k.val := by
      simp only [Fin.succAbove]
      by_cases hlt : k.castSucc < i.succ
      · rw [if_pos hlt]; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢
      · rw [if_neg hlt]; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
    exact if_congr hiff rfl rfl
  · ext r; rw [ha2 r, faceMap_apply_eq_sum]
    change ∑ k : Fin (n + 2), (if uIdx j.castSucc (i.succ.succAbove k) = r then s k else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) => i.succAbove u = r),
        ∑ k : Fin (n + 2), (if uIdx j k = u then s k else 0)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : uIdx j.castSucc (i.succ.succAbove k) = i.succAbove (uIdx j k) := by
      have hsu : ∀ {m} (a : Fin (m + 1)) (b : Fin m),
          (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
        intro m a b; unfold Fin.succAbove
        by_cases hlt : b.castSucc < a
        · rw [if_pos hlt, if_pos (by simpa [Fin.lt_def] using hlt)]; rfl
        · rw [if_neg hlt, if_neg (by simpa [Fin.lt_def] using hlt)]; rfl
      ext
      simp only [uIdx, hsu, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    rw [heq]
    by_cases hm : i.succAbove (uIdx j k) = r
    · simp only [hm, ↓reduceIte]
      have huniq : Finset.univ.filter (fun u : Fin (n + 1) => i.succAbove u = r) = {uIdx j k} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hu => Fin.succAbove_right_injective (hu.trans hm.symm), fun hu => hu ▸ hm⟩
      rw [huniq, Finset.sum_singleton]; simp
    · simp only [hm, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun u hu => ?_
      have hne : uIdx j k ≠ u := fun h' => hm (h' ▸ (Finset.mem_filter.mp hu).2)
      simp [hne]

noncomputable def prismSimp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {n : ℕ} (σ : C(Δ n, X)) (j : Fin (n + 1)) : C(Δ (n + 1), Y) :=
  H.comp ((ContinuousMap.prodMap (ContinuousMap.id I) σ).comp (prismMap j))

noncomputable def prism (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (H : C(I × X, Y)) (n : ℕ) : SC R X n →ₗ[R] SC R Y (n + 1) :=
  Finsupp.linearCombination R fun σ =>
    ∑ j : Fin (n + 1), (-1 : R) ^ j.val • Finsupp.single (prismSimp H σ j) (1 : R)

@[simp]
lemma prism_single (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) (n : ℕ) (σ : C(Δ n, X)) :
    prism R H n (Finsupp.single σ 1) =
      ∑ j : Fin (n + 1), (-1 : R) ^ j.val • Finsupp.single (prismSimp H σ j) (1 : R) := by
  simp [prism]

lemma prismSimp_zero_face_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {f₁ : C(X, Y)} (h1 : ∀ x, H (1, x) = f₁ x) {n : ℕ} (σ : C(Δ n, X)) :
    sFace 0 (prismSimp H σ 0) = f₁.comp σ :=
  ContinuousMap.ext fun s => by
    change H ((prismMap (0 : Fin (n + 1)) (faceMap 0 s)).1,
        σ (prismMap (0 : Fin (n + 1)) (faceMap 0 s)).2) = f₁ (σ s)
    rw [prismMap_zero_face_zero]; exact h1 (σ s)

lemma prismSimp_last_face_last {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {f₀ : C(X, Y)} (h0 : ∀ x, H (0, x) = f₀ x) {n : ℕ} (σ : C(Δ n, X)) :
    sFace (Fin.last (n + 1)) (prismSimp H σ (Fin.last n)) = f₀.comp σ :=
  ContinuousMap.ext fun s => by
    change H ((prismMap (Fin.last n) (faceMap (Fin.last (n + 1)) s)).1,
        σ (prismMap (Fin.last n) (faceMap (Fin.last (n + 1)) s)).2) = f₀ (σ s)
    rw [prismMap_last_face_last]; exact h0 (σ s)

lemma prismSimp_diag {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {n : ℕ} (σ : C(Δ (n + 1), X)) (j : Fin (n + 1)) :
    sFace j.succ.castSucc (prismSimp H σ j.succ) =
    sFace j.succ.castSucc (prismSimp H σ j.castSucc) :=
  ContinuousMap.ext fun s => by
    change H ((prismMap j.succ (faceMap j.succ.castSucc s)).1,
        σ (prismMap j.succ (faceMap j.succ.castSucc s)).2) =
      H ((prismMap j.castSucc (faceMap j.succ.castSucc s)).1,
        σ (prismMap j.castSucc (faceMap j.succ.castSucc s)).2)
    rw [prismMap_diag]

lemma prismSimp_face_lt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {n : ℕ} (σ : C(Δ (n + 1), X)) (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : i.val ≤ j.val) :
    sFace i.castSucc (prismSimp H σ j.succ) = prismSimp H (sFace i σ) j :=
  ContinuousMap.ext fun s => by
    change H ((prismMap j.succ (faceMap i.castSucc s)).1,
        σ (prismMap j.succ (faceMap i.castSucc s)).2) =
      H ((prismMap j s).1, σ (faceMap i (prismMap j s).2))
    rw [prismMap_face_lt i j h s]

lemma prismSimp_face_gt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {n : ℕ} (σ : C(Δ (n + 1), X)) (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : j.val < i.val) :
    sFace i.succ (prismSimp H σ j.castSucc) = prismSimp H (sFace i σ) j :=
  ContinuousMap.ext fun s => by
    change H ((prismMap j.castSucc (faceMap i.succ s)).1,
        σ (prismMap j.castSucc (faceMap i.succ s)).2) =
      H ((prismMap j s).1, σ (faceMap i (prismMap j s).2))
    rw [prismMap_face_gt i j h s]

lemma bdry_prism_zero (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {f₀ f₁ : C(X, Y)} (h0 : ∀ x, H (0, x) = f₀ x) (h1 : ∀ x, H (1, x) = f₁ x)
    (x : SC R X 0) :
    bdry R 0 (prism R H 0 x) = pushSC R f₁ 0 x - pushSC R f₀ 0 x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]; abel
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    rw [prism_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, bdry_single,
      Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul,
      pushSC_single, pushSC_single]
    have e0 : sFace 0 (prismSimp H σ 0) = f₁.comp σ := by
      ext s
      change H ((prismMap (0 : Fin 1) (faceMap 0 s)).1, σ (prismMap (0 : Fin 1) (faceMap 0 s)).2) = f₁ (σ s)
      rw [prismMap_zero_face_zero]; exact h1 (σ s)
    have e1 : sFace 1 (prismSimp H σ 0) = f₀.comp σ := by
      ext s
      change H ((prismMap (Fin.last 0) (faceMap (Fin.last 1) s)).1, σ (prismMap (Fin.last 0) (faceMap (Fin.last 1) s)).2) = f₀ (σ s)
      rw [prismMap_last_face_last]; exact h0 (σ s)
    rw [e0, e1]; abel

lemma bdry_prism_succ (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {f₀ f₁ : C(X, Y)} (h0 : ∀ x, H (0, x) = f₀ x) (h1 : ∀ x, H (1, x) = f₁ x)
    (n : ℕ) (x : SC R X (n + 1)) :
    bdry R (n + 1) (prism R H (n + 1) x) + prism R H n (bdry R n x) =
      pushSC R f₁ (n + 1) x - pushSC R f₀ (n + 1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    calc _ = (bdry R (n + 1) (prism R H (n + 1) a) + prism R H n (bdry R n a)) +
             (bdry R (n + 1) (prism R H (n + 1) b) + prism R H n (bdry R n b)) := by abel
      _ = (pushSC R f₁ (n + 1) a - pushSC R f₀ (n + 1) a) +
          (pushSC R f₁ (n + 1) b - pushSC R f₀ (n + 1) b) := by rw [ha, hb]
      _ = _ := by abel
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    let term (j : Fin (n + 2)) (i : Fin (n + 3)) : SC R Y (n + 1) :=
      ((-1 : R) ^ j.val * (-1 : R) ^ i.val) • Finsupp.single (sFace i (prismSimp H σ j)) 1
    have hlhs : bdry R (n + 1) (prism R H (n + 1) (Finsupp.single σ 1)) =
        ∑ j : Fin (n + 2), ∑ i : Fin (n + 3), term j i := by
      simp only [prism_single, map_sum, map_smul, bdry_single, Finset.smul_sum, smul_smul, term]
    have hrhs_p : prism R H n (bdry R n (Finsupp.single σ 1)) =
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
          ((-1 : R) ^ i.val * (-1 : R) ^ j.val) • Finsupp.single (prismSimp H (sFace i σ) j) 1 := by
      simp only [bdry_single, map_sum, map_smul, prism_single, Finset.smul_sum, smul_smul]
    -- Split `∑ j : Fin (n+2), ∑ i : Fin (n+3), term j i` into:
    -- (1) diagonal: `∑ j, (term j j.castSucc + term j j.succ)`
    -- (2) `i ≤ j`: `∑ (i, j) : Fin (n+2) × Fin (n+1), if i ≤ j then term j.succ i.castSucc else 0`
    -- (3) `j < i`: `∑ (i, j) : Fin (n+2) × Fin (n+1), if j < i then term j.castSucc i.succ else 0`
    have hdiag : (∑ j : Fin (n + 2), (term j j.castSucc + term j j.succ)) =
        pushSC R f₁ (n + 1) (Finsupp.single σ 1) - pushSC R f₀ (n + 1) (Finsupp.single σ 1) := by
      have htel : ∀ {m : ℕ} (g : Fin (m + 1) → SC R Y (n + 1)),
          ∑ j : Fin m, (g j.castSucc - g j.succ) = g 0 - g (Fin.last m) := by
        intro m g
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          have := ih (fun k => g k.castSucc)
          simp only [Fin.castSucc_zero] at this
          rw [show (∑ i : Fin m, (g i.castSucc.castSucc - g i.castSucc.succ)) =
              ∑ i : Fin m, (g i.castSucc.castSucc - g i.succ.castSucc) from rfl, this]
          simp [Fin.last]
      let g (k : Fin (n + 3)) : SC R Y (n + 1) :=
        if hk0 : k.val = 0 then pushSC R f₁ (n + 1) (Finsupp.single σ 1)
        else if hkL : k.val = n + 2 then pushSC R f₀ (n + 1) (Finsupp.single σ 1)
        else Finsupp.single (sFace (⟨k.val, by omega⟩ : Fin (n + 3)) (prismSimp H σ ⟨k.val - 1, by omega⟩)) 1
      have ht0 : ∀ j : Fin (n + 2), term j j.castSucc = g j.castSucc := by
        intro j
        have hsign : (-1 : R) ^ j.val * (-1 : R) ^ j.castSucc.val = 1 := by
          rw [Fin.val_castSucc, ← mul_pow]; norm_num
        simp only [term, hsign, one_smul]
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0; subst hj
          simp only [g, Fin.castSucc_zero, Fin.val_zero, ↓reduceDIte, pushSC_single]
          rw [prismSimp_zero_face_zero H h1 σ]
        · have hneL : ¬ j.val = n + 2 := by omega
          simp only [g, Fin.val_castSucc, hj0, hneL, ↓reduceDIte]
          let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
          have hj1 : j'.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
          have hj2 : (⟨j.val, by omega⟩ : Fin (n + 3)) = j'.succ.castSucc :=
            Fin.ext (by change j.val = j.val - 1 + 1; omega)
          have hj3 : (⟨j.val - 1, by omega⟩ : Fin (n + 2)) = j'.castSucc := rfl
          rw [hj2, hj3, ← hj1, prismSimp_diag H σ j']
      have ht1 : ∀ j : Fin (n + 2), term j j.succ = -g j.succ := by
        intro j
        have hsign : (-1 : R) ^ j.val * (-1 : R) ^ j.succ.val = -1 := by
          rw [Fin.val_succ, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        simp only [term, hsign, neg_smul, one_smul]
        congr 1
        by_cases hjL : j.val = n + 1
        · have hj : j = Fin.last (n + 1) := Fin.ext hjL; subst hj
          simp only [g, Fin.val_succ, Fin.val_last, show n + 1 + 1 ≠ 0 by omega, ↓reduceDIte, pushSC_single]
          rw [Fin.succ_last, prismSimp_last_face_last H h0 σ]
        · have hne0 : j.succ.val ≠ 0 := by simp
          have hneL : j.succ.val ≠ n + 2 := by simp; omega
          simp only [g, hne0, hneL, ↓reduceDIte]
          have hfj : (⟨j.succ.val, by omega⟩ : Fin (n + 3)) = j.succ := by ext; rfl
          have hjj : (⟨j.succ.val - 1, by omega⟩ : Fin (n + 2)) = j := by ext; simp
          simp only [hfj, hjj]
      calc (∑ j : Fin (n + 2), (term j j.castSucc + term j j.succ))
          = ∑ j : Fin (n + 2), (g j.castSucc - g j.succ) := by
            refine Finset.sum_congr rfl fun j _ => by rw [ht0 j, ht1 j, sub_eq_add_neg]
        _ = g 0 - g (Fin.last (n + 2)) := htel g
        _ = pushSC R f₁ (n + 1) (Finsupp.single σ 1) - pushSC R f₀ (n + 1) (Finsupp.single σ 1) := by
            simp [g, Fin.last]
    have hsplit : ∑ j : Fin (n + 2), ∑ i : Fin (n + 3), term j i =
        (∑ j : Fin (n + 2), (term j j.castSucc + term j j.succ)) +
        ∑ p : Fin (n + 2) × Fin (n + 1),
          if p.1.val ≤ p.2.val then term p.2.succ p.1.castSucc else term p.2.castSucc p.1.succ := by
      -- Exact bijection between `Fin (n+2) × Fin (n+3)` minus diagonal and `Fin (n+2) × Fin (n+1)`!
      have hsub : ∀ j : Fin (n + 2),
          ∑ i : Fin (n + 3), term j i =
          (term j j.castSucc + term j j.succ) +
          ∑ i : Fin (n + 2),
            if i.val < j.val then term j i.castSucc else
            if j.val < i.val then term j i.succ else 0 := by
        intro j
        have h1 := Fin.sum_univ_succAbove (fun i : Fin (n + 3) => term j i) j.castSucc
        rw [h1, Fin.sum_univ_succAbove (fun k : Fin (n + 2) => term j (j.castSucc.succAbove k)) j]
        have h2 : j.castSucc.succAbove j = j.succ := by
          ext; simp [Fin.succAbove_castSucc_self]
        rw [h2, ← add_assoc]
        congr 1
        rw [Fin.sum_univ_succAbove (fun i : Fin (n + 2) =>
          if i.val < j.val then term j i.castSucc else if j.val < i.val then term j i.succ else 0) j]
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hlt : r.val < j.val
        · have hs : j.succAbove r = r.castSucc := by
            ext; unfold Fin.succAbove; split_ifs with h; simp; simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
          have hs2 : j.castSucc.succAbove (j.succAbove r) = r.castSucc.castSucc := by
            rw [hs]; ext; unfold Fin.succAbove; split_ifs with h; simp; simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
          rw [hs2]; simp only [hs, Fin.val_castSucc, hlt, ↓reduceIte]
        · have hge : j.val ≤ r.val := not_lt.mp hlt
          have hs : j.succAbove r = r.succ := by
            ext; unfold Fin.succAbove; split_ifs with h; simp only [Fin.lt_def, Fin.val_castSucc] at h; omega; simp
          have hs2 : j.castSucc.succAbove (j.succAbove r) = r.succ.succ := by
            rw [hs]; ext; unfold Fin.succAbove; split_ifs with h; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h; omega; simp
          have hgt : j.val < r.succ.val := by simp; omega
          have hnlt : ¬ r.succ.val < j.val := by simp; omega
          rw [hs2]; simp only [hs, hnlt, hgt, ↓reduceIte]
      rw [Finset.sum_congr rfl fun j _ => hsub j, Finset.sum_add_distrib]
      congr 1
      rw [← Fintype.sum_prod_type (fun q : Fin (n + 2) × Fin (n + 2) =>
            if q.2.val < q.1.val then term q.1 q.2.castSucc
            else if q.1.val < q.2.val then term q.1 q.2.succ else 0)]
      let A := Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 2) => q.2.val < q.1.val)
      let B := Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 2) => q.1.val < q.2.val)
      have hAB : (∑ q : Fin (n + 2) × Fin (n + 2),
          if q.2.val < q.1.val then term q.1 q.2.castSucc
          else if q.1.val < q.2.val then term q.1 q.2.succ else 0) =
          ∑ q ∈ A, term q.1 q.2.castSucc + ∑ q ∈ B, term q.1 q.2.succ := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h1 : q.2.val < q.1.val
        · have h2 : ¬ q.1.val < q.2.val := by omega
          simp [h1, h2]
        · by_cases h2 : q.1.val < q.2.val <;> simp [h1, h2]
      rw [hAB]
      have hA : ∑ q ∈ A, term q.1 q.2.castSucc =
          ∑ p : Fin (n + 2) × Fin (n + 1), if p.1.val ≤ p.2.val then term p.2.succ p.1.castSucc else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun q hq => (q.2, q.1.pred (by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            intro h; rw [h] at hq; simp at hq))) ?_ ?_ ?_ ?_
        · intro q hq; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; simp; omega
        · intro q₁ _ q₂ _ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (by simpa using congrArg Fin.succ h.2) h.1
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(p.2.succ, p.1), by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega, by ext <;> simp⟩
        · intro q _; simp
      have hB : ∑ q ∈ B, term q.1 q.2.succ =
          ∑ p : Fin (n + 2) × Fin (n + 1), if ¬ p.1.val ≤ p.2.val then term p.2.castSucc p.1.succ else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun q hq => (q.2, q.1.castPred (by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            intro h; rw [h] at hq; simp at hq; omega))) ?_ ?_ ?_ ?_
        · intro q hq; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; simp; omega
        · intro q₁ _ q₂ _ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (by simpa using congrArg Fin.castSucc h.2) h.1
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(p.2.castSucc, p.1), by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]; omega, by ext <;> simp⟩
        · intro q _; simp
      rw [hA, hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hcancel : (∑ p : Fin (n + 2) × Fin (n + 1),
          if p.1.val ≤ p.2.val then term p.2.succ p.1.castSucc else term p.2.castSucc p.1.succ) =
        -prism R H n (bdry R n (Finsupp.single σ 1)) := by
      rw [hrhs_p, ← Fintype.sum_prod_type (fun p : Fin (n + 2) × Fin (n + 1) =>
            ((-1 : R) ^ p.1.val * (-1 : R) ^ p.2.val) • Finsupp.single (prismSimp H (sFace p.1 σ) p.2) 1),
          ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hle
      · simp only [term, Fin.val_succ, Fin.val_castSucc, ← neg_smul]
        rw [prismSimp_face_lt H σ p.1 p.2 hle]
        congr 1; ring
      · simp only [term, Fin.val_succ, Fin.val_castSucc, ← neg_smul]
        rw [prismSimp_face_gt H σ p.1 p.2 (by omega)]
        congr 1; ring
    rw [hlhs, hsplit, hdiag, hcancel]; abel

noncomputable def chainHomotopyOfHomotopy (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)}
    (H : C(I × X, Y)) (h0 : ∀ x, H (0, x) = f₀ x) (h1 : ∀ x, H (1, x) = f₁ x) :
    ChCpx.Map.Homotopy (pushMap R f₁) (pushMap R f₀) where
  h n := prism R H n
  eq_zero x := bdry_prism_zero R H h0 h1 x
  eq_succ n x := bdry_prism_succ R H h0 h1 n x

lemma homotopyEquiv_isQuasiIso (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (H1 : C(I × X, X)) (h10 : ∀ x, H1 (0, x) = x) (h11 : ∀ x, H1 (1, x) = g (f x))
    (H2 : C(I × Y, Y)) (h20 : ∀ y, H2 (0, y) = y) (h21 : ∀ y, H2 (1, y) = f (g y)) :
    (pushMap R f).IsQuasiIso :=
  ChCpx.Map.isQuasiIso_of_homotopyEquiv (pushMap R f) (pushMap R g)
    (by rw [pushMap_comp, ← pushMap_id]; exact chainHomotopyOfHomotopy R H1 h10 h11)
    (by rw [pushMap_comp, ← pushMap_id]; exact chainHomotopyOfHomotopy R H2 h20 h21)

/-! ## Section 4: Abstract simplicial complexes and `simplicial_iso_singular` -/

noncomputable def punit_hom_zero_equiv (R : Type) [CommRing R] :
    (SCpx R PUnit).Hom 0 ≃ₗ[R] R := by
  let augHom : (SCpx R PUnit).Hom 0 →ₗ[R] R :=
    Submodule.liftQ _ ((aug R (X := PUnit)).comp ((SCpx R PUnit).cycles 0).subtype) (by
      rintro ⟨z, _⟩ ⟨w, hw⟩
      have hzw : bdry R 0 w = z := hw
      change aug R z = 0
      rw [← hzw]; exact aug_bdry R w)
  have hbij : Function.Bijective augHom := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro α hα
      obtain ⟨z, _, rfl⟩ := (SCpx R PUnit).mkHom_surj 0 α
      have hz0 : aug R z = 0 := hα
      let c0 : C(Δ 0, PUnit) := ContinuousMap.const (Δ 0) PUnit.unit
      have huniq : ∀ σ : C(Δ 0, PUnit), σ = c0 := fun _ => ContinuousMap.ext fun _ => rfl
      have hzeq : ∀ y : SC R PUnit 0, y = aug R y • Finsupp.single c0 1 := fun y => by
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]
        | single σ r =>
          rw [huniq σ, show Finsupp.single c0 r = r • Finsupp.single c0 1 by simp,
            map_smul, aug_single, smul_eq_mul, mul_one]
      have hz_zero : z = 0 := by rw [hzeq z, hz0, zero_smul]
      subst hz_zero; rfl
    · intro r
      refine ⟨(SCpx R PUnit).mkHom (Finsupp.single (ContinuousMap.const (Δ 0) PUnit.unit) r) trivial, ?_⟩
      change aug R (Finsupp.single (ContinuousMap.const (Δ 0) PUnit.unit) r) = r
      rw [show Finsupp.single (ContinuousMap.const (Δ 0) PUnit.unit) r =
        r • Finsupp.single (ContinuousMap.const (Δ 0) PUnit.unit) 1 by simp,
        map_smul, aug_single, smul_eq_mul, mul_one]
  exact LinearEquiv.ofBijective augHom hbij

lemma punit_hom_succ_subsingleton (R : Type) [CommRing R] (q : ℕ) :
    Subsingleton ((SCpx R PUnit).Hom (q + 1)) := by
  let c (k : ℕ) : C(Δ k, PUnit) := ContinuousMap.const (Δ k) PUnit.unit
  have huniq : ∀ (k : ℕ) (σ : C(Δ k, PUnit)), σ = c k := fun _ _ => ContinuousMap.ext fun _ => rfl
  have hbdry_c : ∀ (k : ℕ), bdry R k (Finsupp.single (c (k + 1)) 1) =
      (if k % 2 = 0 then (0 : R) else 1) • Finsupp.single (c k) 1 := by
    intro k
    rw [bdry_single]
    have hface : ∀ i : Fin (k + 2), sFace i (c (k + 1)) = c k := fun _ => ContinuousMap.ext fun _ => rfl
    simp_rw [hface, ← Finset.sum_smul]
    congr 1
    have hsum : ∀ m : ℕ, ∑ i : Fin m, (-1 : R) ^ i.val = if m % 2 = 0 then 0 else 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        by_cases h : m % 2 = 0
        · have h1 : (m + 1) % 2 ≠ 0 := by omega
          have hp : (-1 : R) ^ m = 1 := Even.neg_one_pow (Nat.even_iff.mpr h)
          simp [h, h1, hp]
        · have h1 : (m + 1) % 2 = 0 := by omega
          have hp : (-1 : R) ^ m = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
          simp [h, h1, hp]
    rw [hsum (k + 2)]
    split_ifs with h1 h2 <;> first | rfl | omega
  have heq_single : ∀ (k : ℕ) (x : SC R PUnit k), x = (x (c k)) • Finsupp.single (c k) 1 := by
    intro k x; ext σ
    rw [huniq k σ]; simp
  refine subsingleton_iff.mpr fun α β => ?_
  suffices h0 : ∀ γ : (SCpx R PUnit).Hom (q + 1), γ = 0 by rw [h0 α, h0 β]
  intro γ
  obtain ⟨z, hz, rfl⟩ := (SCpx R PUnit).mkHom_surj (q + 1) γ
  rw [ChCpx.mkHom_eq_zero_iff]
  have hzeq := heq_single (q + 1) z
  have hdz : bdry R q z = 0 := hz
  by_cases hpar : q % 2 = 0
  · have hpar' : (q + 1) % 2 ≠ 0 := by omega
    refine ⟨(z (c (q + 1))) • Finsupp.single (c (q + 2)) 1, ?_⟩
    rw [map_smul, hbdry_c (q + 1)]
    simp only [hpar', ↓reduceIte, one_smul]
    exact hzeq.symm
  · rw [hzeq, map_smul, hbdry_c q] at hdz
    simp only [hpar, ↓reduceIte, one_smul] at hdz
    have hcoeff : z (c (q + 1)) = 0 := by
      have := congrArg (fun f : SC R PUnit q => f (c q)) hdz
      simpa using this
    rw [hzeq, hcoeff, zero_smul]; exact Submodule.zero_mem _

structure ASC (n : ℕ) where
  simps : Finset (Finset (Fin n))
  nonempty_mem : ∀ σ ∈ simps, σ.Nonempty
  down_closed : ∀ σ ∈ simps, ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ simps

abbrev Simp {n : ℕ} (K : ASC n) (q : ℕ) :=
  {σ : Fin (q + 1) ↪o Fin n // Finset.univ.image σ ∈ K.simps}

def simpFace {n : ℕ} (K : ASC n) {q : ℕ} (σ : Simp K (q + 1)) (i : Fin (q + 2)) : Simp K q :=
  ⟨(Fin.succAboveOrderEmb i).trans σ.1,
    K.down_closed _ σ.2 _
      (by
        rintro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨i.succAbove j, Finset.mem_univ _, rfl⟩)
      ⟨σ.1 (i.succAbove 0), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩⟩

lemma simpFace_simpFace {n : ℕ} (K : ASC n) {q : ℕ} (σ : Simp K (q + 2))
    {i j : Fin (q + 2)} (h : i.val ≤ j.val) :
    simpFace K (simpFace K σ j.succ) i = simpFace K (simpFace K σ i.castSucc) j := by
  apply Subtype.ext; apply DFunLike.ext; intro t
  change σ.1 (j.succ.succAbove (i.succAbove t)) = σ.1 (i.castSucc.succAbove (j.succAbove t))
  rw [succAbove_succAbove_le h t]

noncomputable def sbdry (R : Type) [CommRing R] {n : ℕ} (K : ASC n) (q : ℕ) :
    (Simp K (q + 1) →₀ R) →ₗ[R] (Simp K q →₀ R) :=
  Finsupp.linearCombination R fun σ =>
    ∑ i : Fin (q + 2), (-1 : R) ^ i.val • Finsupp.single (simpFace K σ i) (1 : R)

@[simp]
lemma sbdry_single (R : Type) [CommRing R] {n : ℕ} (K : ASC n) (q : ℕ) (σ : Simp K (q + 1)) :
    sbdry R K q (Finsupp.single σ 1) =
      ∑ i : Fin (q + 2), (-1 : R) ^ i.val • Finsupp.single (simpFace K σ i) (1 : R) := by
  simp [sbdry]

lemma sbdry_sbdry (R : Type) [CommRing R] {n : ℕ} (K : ASC n) (q : ℕ)
    (x : Simp K (q + 2) →₀ R) : sbdry R K q (sbdry R K (q + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp, map_smul, map_smul]
    suffices sbdry R K q (sbdry R K (q + 1) (Finsupp.single σ 1)) = 0 by
      simpa [this] using congrArg (c • ·) this
    simp only [sbdry_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [sum_pair_split]
    apply Finset.sum_eq_zero; intro p _
    split_ifs with hle
    · rw [simpFace_simpFace K σ hle, Fin.val_succ, Fin.val_castSucc, ← add_smul]
      have : (-1 : R) ^ (p.2.val + 1) * (-1 : R) ^ p.1.val +
          (-1 : R) ^ p.1.val * (-1 : R) ^ p.2.val = 0 := by ring
      rw [this, zero_smul]
    · rfl

noncomputable abbrev SCx (R : Type) [CommRing R] {n : ℕ} (K : ASC n) : ChCpx R where
  X q := Simp K q →₀ R
  d q := sbdry R K q
  d_comp_d q x := sbdry_sbdry R K q x

abbrev RealK {n : ℕ} (K : ASC n) :=
  {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ σ ∈ K.simps, ∀ i, x i ≠ 0 → i ∈ σ}

noncomputable def geomSimp {n : ℕ} (K : ASC n) {q : ℕ} (σ : Simp K q) : C(Δ q, RealK K) :=
  ⟨fun t =>
    ⟨fun i => ∑ j : Fin (q + 1), if σ.1 j = i then t j else 0,
     ⟨fun _ => Finset.sum_nonneg fun j _ => by split_ifs; exact t.2.1 j; exact le_rfl,
      by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_ite_eq]
        simp [Finset.mem_univ],
      ⟨Finset.univ.image σ.1, σ.2, fun i hi => by
        by_contra hni
        apply hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : σ.1 j ≠ i := fun h => hni (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
        simp [hne]⟩⟩⟩,
   Continuous.subtype_mk (continuous_pi fun i => continuous_finsetSum _ fun j _ => by
     by_cases h : σ.1 j = i
     · simp only [h, ↓reduceIte]; exact (continuous_apply j).comp continuous_subtype_val
     · simp only [h, ↓reduceIte]; exact continuous_const) _⟩

lemma sFace_geomSimp {n : ℕ} (K : ASC n) {q : ℕ} (σ : Simp K (q + 1)) (i : Fin (q + 2)) :
    sFace i (geomSimp K σ) = geomSimp K (simpFace K σ i) := by
  ext t k
  change ∑ j : Fin (q + 2), (if σ.1 j = k then faceMap i t j else 0) =
         ∑ u : Fin (q + 1), (if σ.1 (i.succAbove u) = k then t u else 0)
  rw [Fin.sum_univ_succAbove _ i]
  have hzero : faceMap i t i = 0 := by rw [faceMap_apply_eq_sum]; simp [Fin.succAbove_ne]
  rw [hzero]; simp only [ite_self, zero_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hval : faceMap i t (i.succAbove u) = t u := by
    rw [faceMap_apply_eq_sum]
    have : (Finset.univ.filter fun v : Fin (q + 1) => i.succAbove v = i.succAbove u) = {u} := by
      ext v; simp [Fin.succAbove_right_injective.eq_iff]
    rw [this, Finset.sum_singleton]
  rw [hval]

noncomputable def iotaMap (R : Type) [CommRing R] {n : ℕ} (K : ASC n) :
    ChCpx.Map (SCx R K) (SCpx R (RealK K)) where
  f q := Finsupp.linearCombination R fun σ => Finsupp.single (geomSimp K σ) (1 : R)
  comm q x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single σ c =>
      rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
        map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [Finsupp.linearCombination_single, one_smul, bdry_single, sbdry_single,
        map_sum, map_smul, sFace_geomSimp]

def incK {n : ℕ} {K₁ K₂ : ASC n} (h : K₁.simps ⊆ K₂.simps) : C(RealK K₁, RealK K₂) :=
  ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, let ⟨σ, hσ, hx⟩ := x.2.2.2; ⟨σ, h hσ, hx⟩⟩,
   continuous_subtype_val.subtype_mk _⟩

noncomputable def incSCx (R : Type) [CommRing R] {n : ℕ} {K₁ K₂ : ASC n}
    (h : K₁.simps ⊆ K₂.simps) : ChCpx.Map (SCx R K₁) (SCx R K₂) where
  f _ := Finsupp.lmapDomain R R (fun σ => ⟨σ.1, h σ.2⟩)
  comm q x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]
    | single σ c =>
      rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
        map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, sbdry_single,
        map_sum, map_smul]
      rfl

lemma incSCx_injective (R : Type) [CommRing R] {n : ℕ} {K₁ K₂ : ASC n}
    (h : K₁.simps ⊆ K₂.simps) (q : ℕ) : Function.Injective ((incSCx R h).f q) :=
  Finsupp.mapDomain_injective (f := fun σ : Simp K₁ q => (⟨σ.1, h σ.2⟩ : Simp K₂ q))
    (fun _ _ heq => Subtype.ext (congrArg (fun x : Simp K₂ q => x.1) heq))

lemma iotaMap_comm_inc (R : Type) [CommRing R] {n : ℕ} {K₁ K₂ : ASC n}
    (h : K₁.simps ⊆ K₂.simps) (q : ℕ) (a : (SCx R K₁).X q) :
    (iotaMap R K₂).f q ((incSCx R h).f q a) = (pushMap R (incK h)).f q ((iotaMap R K₁).f q a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [incSCx, iotaMap, pushMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, one_smul, pushSC_single]
    rfl

def simplexASC {n : ℕ} (σ : Finset (Fin n)) : ASC n where
  simps := σ.powerset.erase ∅
  nonempty_mem _ hτ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hτ).1
  down_closed _ hτ _ hρ hne := Finset.mem_erase.mpr
    ⟨hne.ne_empty, Finset.mem_powerset.mpr (hρ.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2))⟩

def bdryASC {n : ℕ} (σ : Finset (Fin n)) : ASC n where
  simps := (σ.powerset.erase ∅).erase σ
  nonempty_mem τ hτ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hτ).2).1
  down_closed τ hτ ρ hρ hne := by
    have hτ' := Finset.mem_erase.mp hτ
    have hsub : ρ ⊆ σ := hρ.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp hτ'.2).2)
    have hne_σ : ρ ≠ σ := fun heq => hτ'.1 (Finset.Subset.antisymm
      (Finset.mem_powerset.mp (Finset.mem_erase.mp hτ'.2).2) (heq ▸ hρ))
    exact Finset.mem_erase.mpr ⟨hne_σ, Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hsub⟩⟩

def vertexPt {n : ℕ} (v : Fin n) : Fin n → ℝ := Pi.single v 1

lemma vertexPt_mem_RealK {n : ℕ} {K : ASC n} {v : Fin n} (hv : ({v} : Finset (Fin n)) ∈ K.simps) :
    (∀ i, 0 ≤ vertexPt v i) ∧ (∑ i, vertexPt v i) = 1 ∧ ∃ σ ∈ K.simps, ∀ i, vertexPt v i ≠ 0 → i ∈ σ :=
  ⟨fun i => by simp only [vertexPt, Pi.single_apply]; split_ifs <;> norm_num,
   by simp [vertexPt],
   ⟨{v}, hv, fun i hi => by
     by_contra hne; simp [vertexPt, Finset.mem_singleton.not.mp hne] at hi⟩⟩

def mkVertSimp {n : ℕ} (v : Fin n) : Fin 1 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun _ => v) (fun a b hab => absurd (Subsingleton.elim a b) (ne_of_lt hab))

lemma orderEmb_eq_of_range_eq {n k : ℕ} {f g : Fin k ↪o Fin n}
    (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hc : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hf : (f : Fin k → Fin n) = ((Finset.univ.image f).orderEmbOfFin hc : Fin k → Fin n) :=
    Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) f.strictMono
  have hg : (g : Fin k → Fin n) = ((Finset.univ.image f).orderEmbOfFin hc : Fin k → Fin n) :=
    Finset.orderEmbOfFin_unique hc (fun i => h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) g.strictMono
  exact DFunLike.coe_injective (hf.trans hg.symm)

/-- Explicit cone on `SCx R (simplexASC σ)` with apex `v₀ ∈ σ`. -/
noncomputable def simpConeElem (R : Type) [CommRing R] {n : ℕ} (σ : Finset (Fin n))
    (v₀ : Fin n) (hv₀ : v₀ ∈ σ) {q : ℕ} (τ : Simp (simplexASC σ) q) :
    (SCx R (simplexASC σ)).X (q + 1) :=
  if hm : v₀ ∈ Finset.univ.image τ.1 then 0
  else
    let s : Finset (Fin n) := insert v₀ (Finset.univ.image τ.1)
    have hcard : s.card = q + 2 := by
      rw [Finset.card_insert_of_notMem hm, Finset.card_image_of_injective _ τ.1.injective,
        Finset.card_univ, Fintype.card_fin]
    let emb : Fin (q + 2) ↪o Fin n := s.orderEmbOfFin hcard
    have hmem : Finset.univ.image emb ∈ (simplexASC σ).simps := by
      rw [Finset.image_orderEmbOfFin_univ]
      refine Finset.mem_erase.mpr ⟨(Finset.insert_nonempty v₀ _).ne_empty, Finset.mem_powerset.mpr ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₀
      · exact Finset.mem_powerset.mp (Finset.mem_erase.mp τ.2).2 hx'
    let k : ℕ := (Finset.univ.filter fun j : Fin (q + 1) => τ.1 j < v₀).card
    (-1 : R) ^ k • Finsupp.single ⟨emb, hmem⟩ (1 : R)

lemma simpConeElem_zero_bdry (R : Type) [CommRing R] {n : ℕ} (σ : Finset (Fin n))
    (v₀ : Fin n) (hv₀ : v₀ ∈ σ) (τ : Simp (simplexASC σ) 0) :
    let v0S : Simp (simplexASC σ) 0 :=
      ⟨mkVertSimp v₀, Finset.mem_erase.mpr ⟨by simp, Finset.mem_powerset.mpr (by
         rintro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hv₀)⟩⟩
    sbdry R (simplexASC σ) 0 (simpConeElem R σ v₀ hv₀ τ) =
      Finsupp.single τ 1 - Finsupp.single v0S 1 := by
  intro v0S
  unfold simpConeElem
  by_cases hm : v₀ ∈ Finset.univ.image τ.1
  · simp only [hm, ↓reduceDIte, map_zero]
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have heq : τ = v0S := Subtype.ext (DFunLike.ext _ _ fun x => by
      have h0 : x = 0 := Fin.eq_zero x
      have hj0 : j = 0 := Fin.eq_zero j
      subst h0; subst hj0; exact hj)
    rw [heq, sub_self]
  · simp only [hm, ↓reduceDIte, map_smul, sbdry_single]
    set s : Finset (Fin n) := insert v₀ (Finset.univ.image τ.1)
    have hcard : s.card = 2 := by
      rw [Finset.card_insert_of_notMem hm, Finset.card_image_of_injective _ τ.1.injective,
        Finset.card_univ, Fintype.card_fin]
    have hne : τ.1 0 ≠ v₀ := fun h => hm (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h⟩)
    set emb := s.orderEmbOfFin hcard
    have hemb_mem : Finset.univ.image emb ∈ (simplexASC σ).simps := by
      rw [Finset.image_orderEmbOfFin_univ]
      refine Finset.mem_erase.mpr ⟨(Finset.insert_nonempty v₀ _).ne_empty, Finset.mem_powerset.mpr ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₀
      · exact Finset.mem_powerset.mp (Finset.mem_erase.mp τ.2).2 hx'
    have hsum_eq : ∑ i : Fin 2, (-1 : R) ^ i.val • Finsupp.single (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ i) (1 : R) =
        Finsupp.single (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ 0) 1 -
        Finsupp.single (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ 1) 1 := by
      rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]
    have hlt_or : τ.1 0 < v₀ ∨ v₀ < τ.1 0 := lt_or_gt_of_ne hne
    rcases hlt_or with hlt | hgt
    · have hk : (Finset.univ.filter fun j : Fin 1 => τ.1 j < v₀).card = 1 := by
        have : Finset.univ.filter (fun j : Fin 1 => τ.1 j < v₀) = {0} := by
          ext j; rw [Fin.eq_zero j]; simp [hlt]
        rw [this, Finset.card_singleton]
      have he0 : emb 0 = τ.1 0 := by
        have h0 : emb 0 ∈ s := Finset.orderEmbOfFin_mem s hcard 0
        have h1 : emb 1 ∈ s := Finset.orderEmbOfFin_mem s hcard 1
        have hlt01 : emb 0 < emb 1 := emb.strictMono (by decide)
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0 h1
        rcases h0 with h0 | ⟨j0, h0⟩ <;> rcases h1 with h1 | ⟨j1, h1⟩
        · rw [h0, h1] at hlt01; exact (lt_irrefl _ hlt01).elim
        · rw [Fin.eq_zero j1] at h1; rw [h0, ← h1] at hlt01; exact (lt_asymm hlt hlt01).elim
        · rw [Fin.eq_zero j0] at h0; exact h0.symm
        · rw [Fin.eq_zero j0] at h0; rw [Fin.eq_zero j1] at h1; rw [← h0, ← h1] at hlt01; exact (lt_irrefl _ hlt01).elim
      have he1 : emb 1 = v₀ := by
        have h1 : emb 1 ∈ s := Finset.orderEmbOfFin_mem s hcard 1
        have hlt01 : emb 0 < emb 1 := emb.strictMono (by decide)
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1
        rcases h1 with h1 | ⟨j1, h1⟩
        · exact h1
        · rw [Fin.eq_zero j1] at h1; rw [he0, ← h1] at hlt01; exact (lt_irrefl _ hlt01).elim
      have hf0 : simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ 0 = v0S :=
        Subtype.ext (DFunLike.ext _ _ fun x => by rw [Fin.eq_zero x]; exact he1)
      have hf1 : simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ 1 = τ :=
        Subtype.ext (DFunLike.ext _ _ fun x => by rw [Fin.eq_zero x]; exact he0)
      rw [hk, pow_one, neg_one_smul]
      change -(∑ i : Fin 2, (-1 : R) ^ i.val • Finsupp.single (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ i) (1 : R)) = _
      rw [hsum_eq, hf0, hf1]; abel
    · have hk : (Finset.univ.filter fun j : Fin 1 => τ.1 j < v₀).card = 0 := by
        have : Finset.univ.filter (fun j : Fin 1 => τ.1 j < v₀) = ∅ := by
          ext j; rw [Fin.eq_zero j]; simp [not_lt.mpr hgt.le]
        rw [this, Finset.card_empty]
      have he0 : emb 0 = v₀ := by
        have h0 : emb 0 ∈ s := Finset.orderEmbOfFin_mem s hcard 0
        have h1 : emb 1 ∈ s := Finset.orderEmbOfFin_mem s hcard 1
        have hlt01 : emb 0 < emb 1 := emb.strictMono (by decide)
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0 h1
        rcases h0 with h0 | ⟨j0, h0⟩ <;> rcases h1 with h1 | ⟨j1, h1⟩
        · rw [h0, h1] at hlt01; exact (lt_irrefl _ hlt01).elim
        · exact h0
        · rw [Fin.eq_zero j0] at h0; rw [← h0, h1] at hlt01; exact (lt_asymm hgt hlt01).elim
        · rw [Fin.eq_zero j0] at h0; rw [Fin.eq_zero j1] at h1; rw [← h0, ← h1] at hlt01; exact (lt_irrefl _ hlt01).elim
      have he1 : emb 1 = τ.1 0 := by
        have h1 : emb 1 ∈ s := Finset.orderEmbOfFin_mem s hcard 1
        have hlt01 : emb 0 < emb 1 := emb.strictMono (by decide)
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1
        rcases h1 with h1 | ⟨j1, h1⟩
        · rw [he0, h1] at hlt01; exact (lt_irrefl _ hlt01).elim
        · rw [Fin.eq_zero j1] at h1; exact h1.symm
      have hf0 : simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ 0 = τ :=
        Subtype.ext (DFunLike.ext _ _ fun x => by rw [Fin.eq_zero x]; exact he1)
      have hf1 : simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ 1 = v0S :=
        Subtype.ext (DFunLike.ext _ _ fun x => by rw [Fin.eq_zero x]; exact he0)
      rw [hk, pow_zero, one_smul]
      change ∑ i : Fin 2, (-1 : R) ^ i.val • Finsupp.single (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ i) (1 : R) = _
      rw [hsum_eq, hf0, hf1]

lemma orderEmbOfFin_insert_eq {n q : ℕ} (τ : Fin (q + 1) ↪o Fin n) (v₀ : Fin n)
    (hm : v₀ ∉ Finset.univ.image τ) :
    let s : Finset (Fin n) := insert v₀ (Finset.univ.image τ)
    have hcard : s.card = q + 2 := by
      rw [Finset.card_insert_of_notMem hm, Finset.card_image_of_injective _ τ.injective,
        Finset.card_univ, Fintype.card_fin]
    let k : Fin (q + 2) := ⟨(Finset.univ.filter fun j : Fin (q + 1) => τ j < v₀).card, by
      have := Finset.card_le_univ (Finset.univ.filter fun j : Fin (q + 1) => τ j < v₀)
      rw [Fintype.card_fin] at this; omega⟩
    let emb := s.orderEmbOfFin hcard
    emb k = v₀ ∧ ∀ j : Fin (q + 1), emb (k.succAbove j) = τ j := by
  intro s hcard k emb
  let f : Fin (q + 2) → Fin n := fun i =>
    if hi : i = k then v₀
    else τ (if hlt : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩)
  have hf_k : f k = v₀ := by simp [f]
  have hf_succ : ∀ j : Fin (q + 1), f (k.succAbove j) = τ j := by
    intro j
    have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
    simp only [f, hne, ↓reduceDIte]
    by_cases hlt : j.val < k.val
    · have hval : (k.succAbove j).val = j.val := by
        unfold Fin.succAbove; rw [if_pos (show j.castSucc < k from hlt)]; rfl
      simp only [hval, hlt, ↓reduceDIte]
    · have hval : (k.succAbove j).val = j.val + 1 := by
        unfold Fin.succAbove; rw [if_neg (show ¬ j.castSucc < k from hlt)]; rfl
      simp only [hval, show ¬ j.val + 1 < k.val by omega, ↓reduceDIte]
      simp only [Nat.add_sub_cancel]
  have hlt_k : ∀ j : Fin (q + 1), τ j < v₀ ↔ j.val < k.val := by
    intro j
    set S := Finset.univ.filter fun r : Fin (q + 1) => τ r < v₀
    constructor
    · intro h
      have hsub : Finset.univ.filter (fun r : Fin (q + 1) => r.val ≤ j.val) ⊆ S := by
        intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (τ.monotone (Finset.mem_filter.mp hr).2) h⟩
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun r : Fin (q + 1) => r.val ≤ j.val).card = j.val + 1 := by
        have := Finset.card_bij (s := Finset.univ.filter fun r : Fin (q + 1) => r.val ≤ j.val)
          (t := Finset.range (j.val + 1)) (fun r _ => r.val)
          (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change m ≤ j.val; have := Finset.mem_range.mp hm; omega⟩, rfl⟩)
        rw [this, Finset.card_range]
      change j.val < S.card; omega
    · intro h
      by_contra hnl
      have hgt : v₀ < τ j := lt_of_le_of_ne (not_lt.mp hnl)
        (fun heq => hm (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩))
      have hsub : S ⊆ Finset.univ.filter (fun r : Fin (q + 1) => r.val < j.val) := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact τ.lt_iff_lt.mp ((Finset.mem_filter.mp hr).2.trans hgt)
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun r : Fin (q + 1) => r.val < j.val).card = j.val := by
        have := Finset.card_bij (s := Finset.univ.filter fun r : Fin (q + 1) => r.val < j.val)
          (t := Finset.range j.val) (fun r _ => r.val)
          (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        rw [this, Finset.card_range]
      change j.val < S.card at h; omega
  have hf_strict : StrictMono f := by
    intro a b hab
    by_cases ha : a = k
    · subst ha
      have ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_gt hab)
      rw [hf_k, ← hj, hf_succ]
      have hnotlt : ¬ j.val < k.val := by
        have : k.val < (k.succAbove j).val := hj ▸ hab
        unfold Fin.succAbove at this; split_ifs at this with h1 <;>
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 this <;> omega
      exact lt_of_le_of_ne (not_lt.mp ((hlt_k j).not.mpr hnotlt))
        (fun h => hm (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩))
    · by_cases hb : b = k
      · subst hb
        have ⟨j, hj⟩ := Fin.exists_succAbove_eq ha
        rw [hf_k, ← hj, hf_succ]
        have hltj : j.val < k.val := by
          have : (k.succAbove j).val < k.val := hj ▸ hab
          unfold Fin.succAbove at this; split_ifs at this with h1 <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 this <;> omega
        exact (hlt_k j).mpr hltj
      · obtain ⟨ja, hja⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨jb, hjb⟩ := Fin.exists_succAbove_eq hb
        rw [← hja, ← hjb, hf_succ, hf_succ]
        have hlt_ab : k.succAboveOrderEmb ja < k.succAboveOrderEmb jb := by
          change k.succAbove ja < k.succAbove jb; rw [hja, hjb]; exact hab
        exact τ.strictMono ((Fin.succAboveOrderEmb k).lt_iff_lt.mp hlt_ab)
  let fEmb : Fin (q + 2) ↪o Fin n := OrderEmbedding.ofStrictMono f hf_strict
  have hrange : Finset.univ.image fEmb = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, s, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = k
      · subst hi; exact Or.inl hf_k
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        exact Or.inr ⟨j, (hj ▸ hf_succ j).symm⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨k, hf_k⟩
      · exact ⟨k.succAbove j, hf_succ j⟩
  have heq_emb : emb = fEmb := orderEmb_eq_of_range_eq (by
    rw [Finset.image_orderEmbOfFin_univ, hrange])
  rw [heq_emb]
  exact ⟨hf_k, hf_succ⟩

lemma simpConeElem_succ_bdry (R : Type) [CommRing R] {n : ℕ} (σ : Finset (Fin n))
    (v₀ : Fin n) (hv₀ : v₀ ∈ σ) (q : ℕ) (τ : Simp (simplexASC σ) (q + 1)) :
    let coneLin (m : ℕ) : (SCx R (simplexASC σ)).X m →ₗ[R] (SCx R (simplexASC σ)).X (m + 1) :=
      Finsupp.linearCombination R (simpConeElem R σ v₀ hv₀)
    sbdry R (simplexASC σ) (q + 1) (simpConeElem R σ v₀ hv₀ τ) +
      coneLin q (sbdry R (simplexASC σ) q (Finsupp.single τ 1)) =
    Finsupp.single τ 1 := by
  intro coneLin
  by_cases hm : v₀ ∈ Finset.univ.image τ.1
  · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hm
    have hcτ : simpConeElem R σ v₀ hv₀ τ = 0 := by simp [simpConeElem, hm]
    rw [hcτ, map_zero, zero_add, sbdry_single, map_sum]
    have hother : ∀ i : Fin (q + 2), i ≠ j₀ →
        coneLin q ((-1 : R) ^ i.val • Finsupp.single (simpFace (simplexASC σ) τ i) 1) = 0 := by
      intro i hi
      rw [map_smul]
      suffices simpConeElem R σ v₀ hv₀ (simpFace (simplexASC σ) τ i) = 0 by
        simp [coneLin, this]
      have hmi : v₀ ∈ Finset.univ.image (simpFace (simplexASC σ) τ i).1 := by
        obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by
          change τ.1 (i.succAbove u) = v₀; rw [hu, hj₀]⟩
      simp [simpConeElem, hmi]
    rw [Finset.sum_eq_single j₀ (fun i _ hi => hother i hi) (fun h => (h (Finset.mem_univ _)).elim)]
    rw [map_smul]
    simp only [coneLin, Finsupp.linearCombination_single, one_smul]
    have hnm : v₀ ∉ Finset.univ.image (simpFace (simplexASC σ) τ j₀).1 := by
      rintro hx; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      have : j₀.succAbove u = j₀ := τ.1.injective (hu.trans hj₀.symm)
      exact Fin.succAbove_ne j₀ u this
    have ⟨hk_eq, hsucc_eq⟩ := orderEmbOfFin_insert_eq (simpFace (simplexASC σ) τ j₀).1 v₀ hnm
    have hset_eq : insert v₀ (Finset.univ.image (simpFace (simplexASC σ) τ j₀).1) =
        Finset.univ.image τ.1 := by
      ext x; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨u, rfl⟩)
        · exact ⟨j₀, hj₀⟩
        · exact ⟨j₀.succAbove u, rfl⟩
      · rintro ⟨r, rfl⟩
        by_cases hr : r = j₀
        · subst hr; exact Or.inl hj₀
        · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hr
          exact Or.inr ⟨u, by change τ.1 (j₀.succAbove u) = τ.1 r; rw [hu]⟩
    have htau_eq : (insert v₀ (Finset.univ.image (simpFace (simplexASC σ) τ j₀).1)).orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem hnm,
          Finset.card_image_of_injective _ (simpFace (simplexASC σ) τ j₀).1.injective,
          Finset.card_univ, Fintype.card_fin]) = τ.1 :=
      orderEmb_eq_of_range_eq (by rw [Finset.image_orderEmbOfFin_univ, hset_eq])
    have hk_val : (Finset.univ.filter fun u : Fin (q + 1) =>
        (simpFace (simplexASC σ) τ j₀).1 u < v₀).card = j₀.val := by
      have : Finset.univ.filter (fun u : Fin (q + 1) => (simpFace (simplexASC σ) τ j₀).1 u < v₀) =
          Finset.univ.filter (fun u : Fin (q + 1) => u.val < j₀.val) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change τ.1 (j₀.succAbove u) < v₀ ↔ u.val < j₀.val
        rw [← hj₀, τ.1.lt_iff_lt]
        unfold Fin.succAbove; split_ifs with h <;>
          (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; try omega)
      rw [this]
      have := Finset.card_bij (s := Finset.univ.filter fun u : Fin (q + 1) => u.val < j₀.val)
        (t := Finset.range j₀.val) (fun r _ => r.val)
        (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [this, Finset.card_range]
    simp only [simpConeElem, hnm, ↓reduceDIte, smul_smul, hk_val]
    have hsign : (-1 : R) ^ j₀.val * (-1 : R) ^ j₀.val = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsign, one_smul]
    congr 1; exact Subtype.ext htau_eq
  · have ⟨hk_eq, hsucc_eq⟩ := orderEmbOfFin_insert_eq τ.1 v₀ hm
    let k : Fin (q + 3) := ⟨(Finset.univ.filter fun j : Fin (q + 2) => τ.1 j < v₀).card, by
      have := Finset.card_le_univ (Finset.univ.filter fun j : Fin (q + 2) => τ.1 j < v₀)
      rw [Fintype.card_fin] at this; omega⟩
    let emb := (insert v₀ (Finset.univ.image τ.1)).orderEmbOfFin
      (by rw [Finset.card_insert_of_notMem hm, Finset.card_image_of_injective _ τ.1.injective,
        Finset.card_univ, Fintype.card_fin])
    have hemb_k : emb k = v₀ := hk_eq
    have hemb_s : ∀ j : Fin (q + 2), emb (k.succAbove j) = τ.1 j := hsucc_eq
    have hemb_mem : Finset.univ.image emb ∈ (simplexASC σ).simps := by
      rw [Finset.image_orderEmbOfFin_univ]
      refine Finset.mem_erase.mpr ⟨(Finset.insert_nonempty v₀ _).ne_empty, Finset.mem_powerset.mpr ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₀
      · exact Finset.mem_powerset.mp (Finset.mem_erase.mp τ.2).2 hx'
    have h1 : simpConeElem R σ v₀ hv₀ τ = (-1 : R) ^ k.val • Finsupp.single ⟨emb, hemb_mem⟩ 1 := by
      simp [simpConeElem, hm, emb, k]
    rw [h1, map_smul, sbdry_single, Fin.sum_univ_succAbove _ k]
    have hface_k : simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ k = τ :=
      Subtype.ext (DFunLike.ext _ _ fun j => hemb_s j)
    have hsign_k : (-1 : R) ^ k.val * (-1 : R) ^ k.val = 1 := by rw [← mul_pow]; norm_num
    rw [hface_k, smul_add, smul_smul, hsign_k, one_smul]
    suffices hcancel : (-1 : R) ^ k.val • ∑ j : Fin (q + 2),
          (-1 : R) ^ (k.succAbove j).val • Finsupp.single (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ (k.succAbove j)) 1 +
        coneLin q (sbdry R (simplexASC σ) q (Finsupp.single τ 1)) = 0 by
      rw [add_assoc, hcancel, add_zero]
    rw [sbdry_single, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    have hnm_j : v₀ ∉ Finset.univ.image (simpFace (simplexASC σ) τ j).1 := fun hx =>
      hm (by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨j.succAbove u, Finset.mem_univ _, hu⟩)
    rw [map_smul, smul_smul]
    simp only [coneLin, Finsupp.linearCombination_single, simpConeElem, hnm_j, ↓reduceDIte, smul_smul]
    have hj_mem : Finset.univ.image
        ((insert v₀ (Finset.univ.image (simpFace (simplexASC σ) τ j).1)).orderEmbOfFin
          (by rw [Finset.card_insert_of_notMem hnm_j,
            Finset.card_image_of_injective _ (simpFace (simplexASC σ) τ j).1.injective,
            Finset.card_univ, Fintype.card_fin])) ∈ (simplexASC σ).simps := by
      rw [Finset.image_orderEmbOfFin_univ]
      refine Finset.mem_erase.mpr ⟨(Finset.insert_nonempty v₀ _).ne_empty, Finset.mem_powerset.mpr ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₀
      · exact Finset.mem_powerset.mp (Finset.mem_erase.mp (simpFace (simplexASC σ) τ j).2).2 hx'
    have hface_eq : simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ (k.succAbove j) =
        ⟨(insert v₀ (Finset.univ.image (simpFace (simplexASC σ) τ j).1)).orderEmbOfFin
          (by rw [Finset.card_insert_of_notMem hnm_j,
            Finset.card_image_of_injective _ (simpFace (simplexASC σ) τ j).1.injective,
            Finset.card_univ, Fintype.card_fin]), hj_mem⟩ := by
      apply Subtype.ext
      apply DFunLike.coe_injective
      refine Finset.orderEmbOfFin_unique (s := insert v₀ (Finset.univ.image (simpFace (simplexASC σ) τ j).1))
        (by rw [Finset.card_insert_of_notMem hnm_j,
            Finset.card_image_of_injective _ (simpFace (simplexASC σ) τ j).1.injective,
            Finset.card_univ, Fintype.card_fin])
        (f := (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ (k.succAbove j)).1)
        (fun u => ?_)
        (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ (k.succAbove j)).1.strictMono
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      change emb ((k.succAbove j).succAbove u) = v₀ ∨ _
      by_cases hkj : (k.succAbove j).succAbove u = k
      · exact Or.inl (by rw [hkj, hemb_k])
      · obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hkj
        have hwne : w ≠ j := fun heq => by
          rw [heq] at hw
          exact Fin.succAbove_ne (k.succAbove j) u hw.symm
        obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hwne
        exact Or.inr ⟨t, by change τ.1 (j.succAbove t) = emb ((k.succAbove j).succAbove u); rw [← hemb_s, ht, hw]⟩
    have hcard_j : (Finset.univ.filter fun u : Fin (q + 1) => (simpFace (simplexASC σ) τ j).1 u < v₀).card =
        if j.val < k.val then k.val - 1 else k.val := by
      have hcard_eq : (Finset.univ.filter fun u : Fin (q + 1) => τ.1 (j.succAbove u) < v₀).card =
          ((Finset.univ.filter fun r : Fin (q + 2) => τ.1 r < v₀).erase j).card := by
        refine Finset.card_bij (fun u _ => j.succAbove u) ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩
        · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
        · intro r hr
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
          obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hne
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ (Finset.mem_filter.mp hmem).2⟩, hu⟩
      change (Finset.univ.filter fun u : Fin (q + 1) => τ.1 (j.succAbove u) < v₀).card = _
      rw [hcard_eq]
      have hlt_j : τ.1 j < v₀ ↔ j.val < k.val := by
        constructor
        · intro h
          have : (Finset.univ.filter fun r : Fin (q + 2) => r.val ≤ j.val) ⊆
              Finset.univ.filter fun r : Fin (q + 2) => τ.1 r < v₀ :=
            fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_lt (τ.1.monotone (Finset.mem_filter.mp hr).2) h⟩
          have hc := Finset.card_le_card this
          have hce : (Finset.univ.filter fun r : Fin (q + 2) => r.val ≤ j.val).card = j.val + 1 := by
            have := Finset.card_bij (s := Finset.univ.filter fun r : Fin (q + 2) => r.val ≤ j.val)
              (t := Finset.range (j.val + 1)) (fun r _ => r.val)
              (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hm; omega⟩, rfl⟩)
            rw [this, Finset.card_range]
          change j.val < (Finset.univ.filter fun r : Fin (q + 2) => τ.1 r < v₀).card; omega
        · intro h
          by_contra hnl
          have hgt : v₀ < τ.1 j := lt_of_le_of_ne (not_lt.mp hnl)
            (fun heq => hm (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩))
          have : (Finset.univ.filter fun r : Fin (q + 2) => τ.1 r < v₀) ⊆
              Finset.univ.filter fun r : Fin (q + 2) => r.val < j.val :=
            fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              τ.1.lt_iff_lt.mp ((Finset.mem_filter.mp hr).2.trans hgt)⟩
          have hc := Finset.card_le_card this
          have hce : (Finset.univ.filter fun r : Fin (q + 2) => r.val < j.val).card = j.val := by
            have := Finset.card_bij (s := Finset.univ.filter fun r : Fin (q + 2) => r.val < j.val)
              (t := Finset.range j.val) (fun r _ => r.val)
              (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            rw [this, Finset.card_range]
          change j.val < (Finset.univ.filter fun r : Fin (q + 2) => τ.1 r < v₀).card at h; omega
      by_cases h : j.val < k.val
      · simp only [h, ↓reduceIte]
        exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_j.mpr h⟩)
      · simp only [h, ↓reduceIte]
        rw [Finset.erase_eq_of_notMem (a := j) (fun hx => h (hlt_j.mp (Finset.mem_filter.mp hx).2))]
    set s₀ := (insert v₀ (Finset.univ.image (simpFace (simplexASC σ) τ j).1)).orderEmbOfFin
      (by rw [Finset.card_insert_of_notMem hnm_j,
        Finset.card_image_of_injective _ (simpFace (simplexASC σ) τ j).1.injective,
        Finset.card_univ, Fintype.card_fin])
    change ((-1 : R) ^ k.val * (-1 : R) ^ (k.succAbove j).val) • Finsupp.single (simpFace (simplexASC σ) ⟨emb, hemb_mem⟩ (k.succAbove j)) (1 : R) +
        ((-1 : R) ^ j.val * (1 * (-1 : R) ^ (Finset.univ.filter fun u : Fin (q + 1) => (simpFace (simplexASC σ) τ j).1 u < v₀).card)) •
          Finsupp.single (⟨s₀, hj_mem⟩ : Simp (simplexASC σ) (q + 1)) (1 : R) = 0
    rw [hface_eq, ← add_smul, hcard_j]
    suffices hsign : (-1 : R) ^ k.val * (-1 : R) ^ (k.succAbove j).val +
        (-1 : R) ^ j.val * (-1 : R) ^ (if j.val < k.val then k.val - 1 else k.val) = 0 by
      simp only [one_mul]; rw [hsign, zero_smul]
    by_cases h : j.val < k.val
    · have hkj : (k.succAbove j).val = j.val := by
        unfold Fin.succAbove; simp [Fin.lt_def, h]
      simp only [h, ↓reduceIte, hkj]
      have hkpos : 1 ≤ k.val := by omega
      have hpow : (-1 : R) ^ k.val = -(-1 : R) ^ (k.val - 1) := by
        cases hk_c : k.val with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [hpow]; ring
    · have hkj : (k.succAbove j).val = j.val + 1 := by
        unfold Fin.succAbove; rw [if_neg (show ¬ j.castSucc < k from h)]; rfl
      simp only [h, ↓reduceIte, hkj, pow_succ]; ring

lemma iotaMap_simplex_isQuasiIso (R : Type) [CommRing R] {n : ℕ} (σ : Finset (Fin n))
    (hσ : σ.Nonempty) : (iotaMap R (simplexASC σ)).IsQuasiIso := by
  obtain ⟨v₀, hv₀⟩ := hσ
  have hv₀_mem : ({v₀} : Finset (Fin n)) ∈ (simplexASC σ).simps :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv₀)⟩
  let e₀ : RealK (simplexASC σ) := ⟨vertexPt v₀, vertexPt_mem_RealK hv₀_mem⟩
  let toPt : C(RealK (simplexASC σ), PUnit) := ContinuousMap.const _ PUnit.unit
  let fromPt : C(PUnit, RealK (simplexASC σ)) := ContinuousMap.const _ e₀
  let H : C(I × RealK (simplexASC σ), RealK (simplexASC σ)) :=
    ⟨fun ⟨t, x⟩ =>
      ⟨fun i => (1 - t.val) * x.1 i + t.val * e₀.1 i,
       ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 i)) (mul_nonneg t.2.1 (e₀.2.1 i)),
        by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.2.2.1, e₀.2.2.1]
          ring,
        ⟨σ, Finset.mem_erase.mpr ⟨(show σ.Nonempty from ⟨v₀, hv₀⟩).ne_empty, Finset.mem_powerset.mpr le_rfl⟩,
         fun i hi => by
           by_contra hni
           apply hi
           have hx0 : x.1 i = 0 := by
             obtain ⟨τ, hτ, htx⟩ := x.2.2.2
             by_contra hne
             exact hni (Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2 (htx i hne))
           have he0 : e₀.1 i = 0 := by
             have : i ≠ v₀ := fun h => hni (h ▸ hv₀)
             simp [e₀, vertexPt, this]
           simp [hx0, he0]⟩⟩⟩,
     Continuous.subtype_mk (continuous_pi fun i =>
       ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).add
       ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _⟩
  have htoPt_qi : (pushMap R toPt).IsQuasiIso :=
    homotopyEquiv_isQuasiIso R toPt fromPt H
      (fun x => Subtype.ext (funext fun i => by simp [H]))
      (fun x => Subtype.ext (funext fun i => by simp [H, toPt, fromPt]))
      (ContinuousMap.const _ PUnit.unit) (fun _ => rfl) (fun _ => rfl)
  let v0S : Simp (simplexASC σ) 0 :=
    ⟨mkVertSimp v₀, Finset.mem_erase.mpr ⟨by simp, Finset.mem_powerset.mpr (by
       rintro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hv₀)⟩⟩
  let coneLin (m : ℕ) : (SCx R (simplexASC σ)).X m →ₗ[R] (SCx R (simplexASC σ)).X (m + 1) :=
    Finsupp.linearCombination R (simpConeElem R σ v₀ hv₀)
  intro q
  cases q with
  | zero =>
    suffices hbij : Function.Bijective (((pushMap R toPt).comp (iotaMap R (simplexASC σ))).hom 0) by
      rw [ChCpx.Map.hom_comp] at hbij
      exact (Function.Bijective.of_comp_iff' (htoPt_qi 0) _).mp hbij
    let eR := punit_hom_zero_equiv R
    have hcomp : eR.toLinearMap.comp (((pushMap R toPt).comp (iotaMap R (simplexASC σ))).hom 0) =
        Submodule.liftQ _ ((Finsupp.linearCombination R fun _ => (1 : R)).comp ((SCx R (simplexASC σ)).cycles 0).subtype)
          (by
            have haug_d : ∀ y : (SCx R (simplexASC σ)).X 1,
                Finsupp.linearCombination R (fun _ : Simp (simplexASC σ) 0 => (1 : R))
                  (sbdry R (simplexASC σ) 0 y) = 0 := by
              intro y; induction y using Finsupp.induction_linear with
              | zero => simp
              | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
              | single τ c =>
                rw [show Finsupp.single τ c = c • Finsupp.single τ 1 by simp,
                  map_smul, map_smul, sbdry_single, Fin.sum_univ_two]; simp
            rintro ⟨z, _⟩ ⟨w, hw⟩
            have hzw : sbdry R (simplexASC σ) 0 w = z := hw
            change Finsupp.linearCombination R (fun _ : Simp (simplexASC σ) 0 => (1 : R)) z = 0
            rw [← hzw]; exact haug_d w) := by
      apply LinearMap.ext; intro α
      obtain ⟨z, _, rfl⟩ := (SCx R (simplexASC σ)).mkHom_surj 0 α
      have hlin_eq : ∀ y : (SCx R (simplexASC σ)).X 0,
          eR (((pushMap R toPt).comp (iotaMap R (simplexASC σ))).hom 0 ((SCx R (simplexASC σ)).mkHom y trivial)) =
          Finsupp.linearCombination R (fun _ : Simp (simplexASC σ) 0 => (1 : R)) y := by
        intro y; induction y using Finsupp.induction_linear with
        | zero => simp [eR]; rfl
        | add a b ha hb =>
          have hmk : (SCx R (simplexASC σ)).mkHom (a + b) trivial =
              (SCx R (simplexASC σ)).mkHom a trivial + (SCx R (simplexASC σ)).mkHom b trivial := rfl
          rw [hmk, map_add, map_add, map_add, ha, hb]
        | single τ c =>
          change aug R (pushSC R toPt 0 ((iotaMap R (simplexASC σ)).f 0 (Finsupp.single τ c))) =
            Finsupp.linearCombination R (fun _ : Simp (simplexASC σ) 0 => (1 : R)) (Finsupp.single τ c)
          rw [show Finsupp.single τ c = c • Finsupp.single τ 1 by simp,
            map_smul, map_smul, map_smul, map_smul]
          congr 1
          simp [iotaMap, pushSC_single, aug_single]
      exact hlin_eq z
    have hRHS_bij : Function.Bijective
        (eR.toLinearMap.comp (((pushMap R toPt).comp (iotaMap R (simplexASC σ))).hom 0)) := by
      rw [hcomp]
      constructor
      · rw [injective_iff_map_eq_zero]
        intro α hα
        obtain ⟨z, _, rfl⟩ := (SCx R (simplexASC σ)).mkHom_surj 0 α
        rw [ChCpx.mkHom_eq_zero_iff]
        refine ⟨coneLin 0 z, ?_⟩
        have hz0 : Finsupp.linearCombination R (fun _ : Simp (simplexASC σ) 0 => (1 : R)) z = 0 := hα
        have hcone : ∀ y : (SCx R (simplexASC σ)).X 0,
            sbdry R (simplexASC σ) 0 (coneLin 0 y) =
              y - (Finsupp.linearCombination R (fun _ : Simp (simplexASC σ) 0 => (1 : R)) y) • Finsupp.single v0S 1 := by
          intro y; induction y using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb, add_smul]; abel
          | single τ c =>
            rw [show Finsupp.single τ c = c • Finsupp.single τ 1 by simp,
              map_smul, map_smul, map_smul]
            simp only [coneLin, Finsupp.linearCombination_single, one_smul]
            rw [simpConeElem_zero_bdry R σ v₀ hv₀ τ, smul_sub]
            simp [v0S]
        rw [hcone z, hz0, zero_smul, sub_zero]
      · intro r
        refine ⟨(SCx R (simplexASC σ)).mkHom (Finsupp.single v0S r) trivial, ?_⟩
        change Finsupp.linearCombination R (fun _ : Simp (simplexASC σ) 0 => (1 : R)) (Finsupp.single v0S r) = r
        simp
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hRHS_bij
  | succ q' =>
    have hdom : Subsingleton ((SCx R (simplexASC σ)).Hom (q' + 1)) := by
      refine subsingleton_iff.mpr fun α β => ?_
      suffices h0 : ∀ γ : (SCx R (simplexASC σ)).Hom (q' + 1), γ = 0 by rw [h0 α, h0 β]
      intro γ
      obtain ⟨z, hz, rfl⟩ := (SCx R (simplexASC σ)).mkHom_surj (q' + 1) γ
      rw [ChCpx.mkHom_eq_zero_iff]
      refine ⟨coneLin (q' + 1) z, ?_⟩
      have hcone : ∀ y : (SCx R (simplexASC σ)).X (q' + 1),
          sbdry R (simplexASC σ) (q' + 1) (coneLin (q' + 1) y) +
            coneLin q' (sbdry R (simplexASC σ) q' y) = y := by
        intro y; induction y using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add]
          calc _ = (sbdry R (simplexASC σ) (q' + 1) (coneLin (q' + 1) a) +
                    coneLin q' (sbdry R (simplexASC σ) q' a)) +
                   (sbdry R (simplexASC σ) (q' + 1) (coneLin (q' + 1) b) +
                    coneLin q' (sbdry R (simplexASC σ) q' b)) := by abel
            _ = a + b := by rw [ha, hb]
        | single τ c =>
          rw [show Finsupp.single τ c = c • Finsupp.single τ 1 by simp,
            map_smul, map_smul, map_smul, map_smul, ← smul_add]
          congr 1
          simpa [coneLin] using simpConeElem_succ_bdry R σ v₀ hv₀ q' τ
      have := hcone z
      rw [show sbdry R (simplexASC σ) q' z = 0 from hz, map_zero, add_zero] at this
      exact this
    have hcod_pt : Subsingleton ((SCpx R PUnit).Hom (q' + 1)) := punit_hom_succ_subsingleton R q'
    have hcod : Subsingleton ((SCpx R (RealK (simplexASC σ))).Hom (q' + 1)) :=
      (LinearEquiv.ofBijective _ (htoPt_qi (q' + 1))).subsingleton
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### Section 4b: Radial deformation retraction, excision, and `simplicial_iso_singular` -/

lemma simplexASC_sub_of_mem {n : ℕ} {K : ASC n} {σ : Finset (Fin n)} (hσ : σ ∈ K.simps) :
    (simplexASC σ).simps ⊆ K.simps := fun τ hτ =>
  K.down_closed σ hσ τ (Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2)
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hτ).1)

def eraseMaxASC {n : ℕ} (K : ASC n) (σ : Finset (Fin n))
    (hmax : ∀ τ ∈ K.simps, τ.card ≤ σ.card) : ASC n where
  simps := K.simps.erase σ
  nonempty_mem τ hτ := K.nonempty_mem τ (Finset.mem_erase.mp hτ).2
  down_closed τ hτ ρ hρ hne := by
    have hτ' := Finset.mem_erase.mp hτ
    have hne_σ : ρ ≠ σ := fun heq => by
      have hσ_sub : σ ⊆ τ := heq ▸ hρ
      exact hτ'.1 (Finset.eq_of_subset_of_card_le hσ_sub (hmax τ hτ'.2)).symm
    exact Finset.mem_erase.mpr ⟨hne_σ, K.down_closed τ hτ'.2 ρ hρ hne⟩

lemma bdryASC_sub_eraseMax {n : ℕ} (K : ASC n) (σ : Finset (Fin n)) (hσ : σ ∈ K.simps)
    (hmax : ∀ τ ∈ K.simps, τ.card ≤ σ.card) :
    (bdryASC σ).simps ⊆ (eraseMaxASC K σ hmax).simps := fun τ hτ => by
  have h1 := Finset.mem_erase.mp hτ
  have h2 := Finset.mem_erase.mp h1.2
  exact Finset.mem_erase.mpr ⟨h1.1, K.down_closed σ hσ τ (Finset.mem_powerset.mp h2.2)
    (Finset.nonempty_iff_ne_empty.mpr h2.1)⟩

/-- Strict degreewise isomorphism between `SCx(Δσ) / SCx(∂σ)` and `SCx(K) / SCx(K')`. -/
lemma quot_simp_isQuasiIso (R : Type) [CommRing R] {n : ℕ} (K : ASC n) (σ : Finset (Fin n))
    (hσ : σ ∈ K.simps) (hmax : ∀ τ ∈ K.simps, τ.card ≤ σ.card) :
    let h1 : (bdryASC σ).simps ⊆ (simplexASC σ).simps := fun _ h => (Finset.mem_erase.mp h).2
    let h2 : (eraseMaxASC K σ hmax).simps ⊆ K.simps := fun _ h => (Finset.mem_erase.mp h).2
    let h3 : (bdryASC σ).simps ⊆ (eraseMaxASC K σ hmax).simps := bdryASC_sub_eraseMax K σ hσ hmax
    let h4 : (simplexASC σ).simps ⊆ K.simps := simplexASC_sub_of_mem hσ
    (ChCpx.quotMap (i := incSCx R h1) (j := incSCx R h2) (incSCx R h3) (incSCx R h4)
      (fun q a => by
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | single τ c => simp [incSCx])).IsQuasiIso := by
  intro h1 h2 h3 h4
  let qm := ChCpx.quotMap (i := incSCx R h1) (j := incSCx R h2) (incSCx R h3) (incSCx R h4)
    (fun q a => by
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single τ c => simp [incSCx])
  have hbij : ∀ q, Function.Bijective (qm.f q) := fun q => by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := ChCpx.quot_mk_surj (incSCx R h1) q x
      have hmem : (incSCx R h4).f q a ∈ LinearMap.range ((incSCx R h2).f q) :=
        (ChCpx.quot_mk_eq_zero_iff (incSCx R h2) q _).mp hx
      obtain ⟨b, hb⟩ := hmem
      -- Every `τ ∈ a.support` has `image τ ≠ σ` (since `τ` lies in `range (incSCx h2)`)!
      have hne_σ : ∀ τ ∈ a.support, Finset.univ.image τ.1 ≠ σ := fun τ hτ heq => by
        let τK : Simp K q := ⟨τ.1, h4 τ.2⟩
        have hval : (incSCx R h4).f q a τK = a τ := by
          simpa [incSCx] using Finsupp.mapDomain_apply
            (f := fun x : Simp (simplexASC σ) q => (⟨x.1, h4 x.2⟩ : Simp K q))
            (fun _ _ h => Subtype.ext (congrArg (fun z : Simp K q => z.1) h)) a τ
        have hmem_s : τK ∈ ((incSCx R h4).f q a).support :=
          Finsupp.mem_support_iff.mpr (hval ▸ Finsupp.mem_support_iff.mp hτ)
        rw [← hb] at hmem_s
        obtain ⟨ρ, _, hρ⟩ := mem_support_mapDomain_of_inj hmem_s
        have hρ_eq : Finset.univ.image ρ.1 = σ := by
          have : ρ.1 = τ.1 := congrArg Subtype.val hρ
          rw [this, heq]
        exact (Finset.mem_erase.mp ρ.2).1 hρ_eq
      refine (ChCpx.quot_mk_eq_zero_iff (incSCx R h1) q a).mpr ?_
      refine ⟨∑ τ : a.support, Finsupp.single ⟨τ.1.1, Finset.mem_erase.mpr ⟨hne_σ τ.1 τ.2, τ.1.2⟩⟩ (a τ.1), ?_⟩
      simp only [incSCx, map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact (Finset.sum_coe_sort a.support (fun τ => Finsupp.single τ (a τ))).trans (Finsupp.sum_single a)
    · intro y
      obtain ⟨b, rfl⟩ := ChCpx.quot_mk_surj (incSCx R h2) q y
      classical
      let Aσ := b.support.filter (fun τ => Finset.univ.image τ.1 = σ)
      let AK := b.support.filter (fun τ => Finset.univ.image τ.1 ≠ σ)
      have hmemΔ : ∀ τ ∈ Aσ, Finset.univ.image τ.1 ∈ (simplexASC σ).simps := fun τ hτ => by
        rw [(Finset.mem_filter.mp hτ).2]
        exact Finset.mem_erase.mpr ⟨(K.nonempty_mem σ hσ).ne_empty, Finset.mem_powerset.mpr le_rfl⟩
      have hmemK' : ∀ τ ∈ AK, Finset.univ.image τ.1 ∈ (eraseMaxASC K σ hmax).simps := fun τ hτ =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hτ).2, τ.2⟩
      let a : (SCx R (simplexASC σ)).X q :=
        ∑ τ : Aσ, Finsupp.single ⟨τ.1.1, hmemΔ τ.1 τ.2⟩ (b τ.1)
      let c : (SCx R (eraseMaxASC K σ hmax)).X q :=
        ∑ τ : AK, Finsupp.single ⟨τ.1.1, hmemK' τ.1 τ.2⟩ (b τ.1)
      refine ⟨(ChCpx.mkQuot (incSCx R h1)).f q a, ?_⟩
      change (ChCpx.mkQuot (incSCx R h2)).f q ((incSCx R h4).f q a) = (ChCpx.mkQuot (incSCx R h2)).f q b
      rw [← sub_eq_zero, ← map_sub, ChCpx.quot_mk_eq_zero_iff]
      refine ⟨-c, ?_⟩
      rw [map_neg]
      have hsplit : (incSCx R h4).f q a + (incSCx R h2).f q c = b := by
        simp only [incSCx, a, c, map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [Finset.sum_coe_sort Aσ (fun τ => Finsupp.single τ (b τ)),
            Finset.sum_coe_sort AK (fun τ => Finsupp.single τ (b τ)),
            ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : Aσ ∪ AK = b.support := by
          ext τ; simp only [Aσ, AK, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h => h.elim (·.1) (·.1), fun h => by
            by_cases he : Finset.univ.image τ.1 = σ; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, he⟩⟩
        rw [hun]; exact Finsupp.sum_single b
      calc -((incSCx R h2).f q c) = (incSCx R h4).f q a - ((incSCx R h4).f q a + (incSCx R h2).f q c) := by abel
        _ = (incSCx R h4).f q a - b := by rw [hsplit]
  let eQ (q : ℕ) := LinearEquiv.ofBijective (qm.f q) (hbij q)
  let qinv : ChCpx.Map (ChCpx.Quot (SCx R K) (SCx R (eraseMaxASC K σ hmax)) (incSCx R h2))
      (ChCpx.Quot (SCx R (simplexASC σ)) (SCx R (bdryASC σ)) (incSCx R h1)) :=
    { f := fun q => (eQ q).symm.toLinearMap
      comm := fun q y => (hbij q).1 (by
        have hR : qm.f q ((eQ q).symm (((SCx R K).Quot (SCx R (eraseMaxASC K σ hmax)) (incSCx R h2)).d q y)) =
            ((SCx R K).Quot (SCx R (eraseMaxASC K σ hmax)) (incSCx R h2)).d q y := (eQ q).apply_symm_apply _
        have hL : qm.f (q + 1) ((eQ (q + 1)).symm y) = y := (eQ (q + 1)).apply_symm_apply y
        change qm.f q (((SCx R (simplexASC σ)).Quot (SCx R (bdryASC σ)) (incSCx R h1)).d q ((eQ (q + 1)).symm y)) =
          qm.f q ((eQ q).symm (((SCx R K).Quot (SCx R (eraseMaxASC K σ hmax)) (incSCx R h2)).d q y))
        rw [hR]
        calc qm.f q (((SCx R (simplexASC σ)).Quot (SCx R (bdryASC σ)) (incSCx R h1)).d q ((eQ (q + 1)).symm y))
            = ((SCx R K).Quot (SCx R (eraseMaxASC K σ hmax)) (incSCx R h2)).d q (qm.f (q + 1) ((eQ (q + 1)).symm y)) :=
              (qm.comm q _).symm
          _ = ((SCx R K).Quot (SCx R (eraseMaxASC K σ hmax)) (incSCx R h2)).d q y := by rw [hL]) }
  exact ChCpx.Map.isQuasiIso_of_homotopyEquiv qm qinv
    ⟨fun _ => 0,
      fun x => by
        simp only [LinearMap.zero_apply, map_zero]
        change 0 = (eQ 0).symm (qm.f 0 x) - x
        rw [show (eQ 0).symm (qm.f 0 x) = x from (eQ 0).symm_apply_apply x, sub_self],
      fun q x => by
        simp only [LinearMap.zero_apply, map_zero, add_zero]
        change 0 = (eQ (q + 1)).symm (qm.f (q + 1) x) - x
        rw [show (eQ (q + 1)).symm (qm.f (q + 1) x) = x from (eQ (q + 1)).symm_apply_apply x, sub_self]⟩
    ⟨fun _ => 0,
      fun y => by
        simp only [LinearMap.zero_apply, map_zero]
        change 0 = qm.f 0 ((eQ 0).symm y) - y
        rw [show qm.f 0 ((eQ 0).symm y) = y from (eQ 0).apply_symm_apply y, sub_self],
      fun q y => by
        simp only [LinearMap.zero_apply, map_zero, add_zero]
        change 0 = qm.f (q + 1) ((eQ (q + 1)).symm y) - y
        rw [show qm.f (q + 1) ((eQ (q + 1)).symm y) = y from (eQ (q + 1)).apply_symm_apply y, sub_self]⟩

/-- Barycenter of a nonempty finite subset `σ ⊆ Fin n`. -/
noncomputable def faceBary {n : ℕ} (σ : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ σ then (σ.card : ℝ)⁻¹ else 0

/-- Radial projection formula from `faceBary σ` to `∂σ`. -/
noncomputable def radProj {n : ℕ} (σ : Finset (Fin n)) (hσ : σ.Nonempty) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  let m := σ.inf' hσ x
  if i ∈ σ then (x i - m) / (1 - (σ.card : ℝ) * m) else 0

lemma radProj_spec {n : ℕ} (σ : Finset (Fin n)) (hσ : σ.Nonempty) (hc : 2 ≤ σ.card)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hsupp : ∀ i, x i ≠ 0 → i ∈ σ) (hnb : x ≠ faceBary σ) :
    let m := σ.inf' hσ x
    0 ≤ m ∧ 0 < 1 - (σ.card : ℝ) * m ∧
    (∀ i, 0 ≤ radProj σ hσ x i) ∧
    (∑ i, radProj σ hσ x i = 1) ∧
    (∃ τ ∈ (bdryASC σ).simps, ∀ i, radProj σ hσ x i ≠ 0 → i ∈ τ) ∧
    (∀ i, x i = 0 → radProj σ hσ x i = 0) ∧
    (∀ i, radProj σ hσ x i = x i ∨ m > 0) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun i => (1 - t) * x i + t * radProj σ hσ x i) ≠ faceBary σ) := by
  intro m
  have hm0 : 0 ≤ m := Finset.le_inf' hσ x fun i _ => hx0 i
  obtain ⟨i₀, hi₀, hmi₀⟩ := Finset.exists_mem_eq_inf' hσ x
  have hsum_σ : ∑ i ∈ σ, x i = 1 := by
    rw [← hx1]
    exact (Finset.sum_subset (Finset.subset_univ σ) fun i _ hi => by
      by_contra hne; exact hi (hsupp i hne))
  have hle_sum : (σ.card : ℝ) * m ≤ 1 := by
    rw [← hsum_σ]
    calc (σ.card : ℝ) * m = ∑ _i ∈ σ, m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ σ, x i := Finset.sum_le_sum fun i hi => Finset.inf'_le x hi
  have hlt_one : (σ.card : ℝ) * m < 1 := by
    refine lt_of_le_of_ne hle_sum fun heq => hnb (funext fun i => ?_)
    have hpos_c : (0 : ℝ) < σ.card := by exact_mod_cast (show 0 < σ.card by omega)
    have hm_val : m = (σ.card : ℝ)⁻¹ := by
      field_simp at heq ⊢; linarith
    by_cases hi : i ∈ σ
    · simp only [faceBary, hi, ↓reduceIte]
      have hge : m ≤ x i := Finset.inf'_le x hi
      by_contra hne
      have hgt : m < x i := lt_of_le_of_ne hge (Ne.symm (hm_val ▸ hne))
      have : ∑ j ∈ σ, m < ∑ j ∈ σ, x j :=
        Finset.sum_lt_sum (fun j hj => Finset.inf'_le x hj) ⟨i, hi, hgt⟩
      rw [Finset.sum_const, nsmul_eq_mul, hsum_σ] at this
      linarith
    · simp only [faceBary, hi, ↓reduceIte]
      by_contra hne; exact hi (hsupp i hne)
  have hdenom : 0 < 1 - (σ.card : ℝ) * m := sub_pos.mpr hlt_one
  have hr0 : ∀ i, 0 ≤ radProj σ hσ x i := fun i => by
    unfold radProj; split_ifs with hi
    · exact div_nonneg (sub_nonneg.mpr (Finset.inf'_le x hi)) hdenom.le
    · exact le_rfl
  have hr1 : ∑ i, radProj σ hσ x i = 1 := by
    calc ∑ i, radProj σ hσ x i
        = ∑ i ∈ σ, (x i - m) / (1 - (σ.card : ℝ) * m) := by
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun i _ hi => by simp [radProj, hi])]
          exact Finset.sum_congr rfl fun i hi => by simp only [radProj, hi, ↓reduceIte]; rfl
      _ = (∑ i ∈ σ, x i - ∑ _i ∈ σ, m) / (1 - (σ.card : ℝ) * m) := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib]
      _ = (1 - (σ.card : ℝ) * m) / (1 - (σ.card : ℝ) * m) := by
          rw [hsum_σ, Finset.sum_const, nsmul_eq_mul]
      _ = 1 := div_self hdenom.ne'
  have hri₀ : radProj σ hσ x i₀ = 0 := by simp [radProj, hi₀, hmi₀]
  have hne_τ : (σ.erase i₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀]; omega)
  have hτ_mem : σ.erase i₀ ∈ (bdryASC σ).simps :=
    Finset.mem_erase.mpr ⟨Finset.erase_ne_self.mpr hi₀,
      Finset.mem_erase.mpr ⟨hne_τ.ne_empty, Finset.mem_powerset.mpr (Finset.erase_subset _ _)⟩⟩
  have hτ_supp : ∀ i, radProj σ hσ x i ≠ 0 → i ∈ σ.erase i₀ := fun i hi => by
    have hne : i ≠ i₀ := fun h => hi (h ▸ hri₀)
    have hmem : i ∈ σ := by by_contra hni; simp [radProj, hni] at hi
    exact Finset.mem_erase.mpr ⟨hne, hmem⟩
  have hzero_case : m = 0 → ∀ i, radProj σ hσ x i = x i := fun hm i => by
    unfold radProj; by_cases hi : i ∈ σ
    · simp only [hi, ↓reduceIte]; change (x i - m) / (1 - (σ.card : ℝ) * m) = x i; rw [hm]; simp
    · simp only [hi, ↓reduceIte]; by_contra hne; exact hi (hsupp i (Ne.symm hne))
  have hline_ne : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun i => (1 - t) * x i + t * radProj σ hσ x i) ≠ faceBary σ := fun t ht0 ht1 heq => by
    have hval := congrFun heq i₀
    simp only [hri₀, mul_zero, add_zero, faceBary, hi₀, ↓reduceIte] at hval
    have hpos_c : (0 : ℝ) < σ.card := by exact_mod_cast (show 0 < σ.card by omega)
    have hm_lt : m < (σ.card : ℝ)⁻¹ := by
      have : m * (σ.card : ℝ) < 1 := by linarith
      exact (lt_div_iff₀ hpos_c).mpr this |>.trans_eq (one_div _)
    have h1 : (1 - t) * m ≤ m := mul_le_of_le_one_left hm0 (by linarith)
    rw [← hmi₀] at hval
    linarith
  exact ⟨hm0, hdenom, hr0, hr1, ⟨σ.erase i₀, hτ_mem, hτ_supp⟩,
    fun i hxi => by
      by_cases hi : i ∈ σ
      · have hm_eq0 : m = 0 := le_antisymm (hxi ▸ Finset.inf'_le x hi) hm0
        rw [hzero_case hm_eq0 i, hxi]
      · simp [radProj, hi],
    fun i => by by_cases hm : m = 0; exact Or.inl (hzero_case hm i); exact Or.inr (lt_of_le_of_ne hm0 (Ne.symm hm)),
    hline_ne⟩

lemma radProj_eq_self_of_mem_bdry {n : ℕ} (σ : Finset (Fin n)) (hσ : σ.Nonempty)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (τ : Finset (Fin n)) (hτ : τ ∈ (bdryASC σ).simps)
    (hsupp : ∀ i, x i ≠ 0 → i ∈ τ) : radProj σ hσ x = x := by
  have hne := (Finset.mem_erase.mp hτ).1
  have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hτ).2).2
  have ⟨i₀, hi₀σ, hi₀τ⟩ : ∃ i₀ ∈ σ, i₀ ∉ τ := by
    by_contra h; push Not at h
    exact hne (Finset.Subset.antisymm hsub h)
  have hxi₀ : x i₀ = 0 := by by_contra hne0; exact hi₀τ (hsupp i₀ hne0)
  have hm0 : σ.inf' hσ x = 0 :=
    le_antisymm (hxi₀ ▸ Finset.inf'_le x hi₀σ) (Finset.le_inf' hσ x fun i _ => hx0 i)
  funext i; unfold radProj; by_cases hi : i ∈ σ
  · simp [hi, hm0]
  · simp only [hi, ↓reduceIte]; by_contra hne0; exact hi (hsub (hsupp i (Ne.symm hne0)))

/-- Key inductive step: the quotient inclusion `SC(|Δσ|)/SC(|∂σ|) → SC(|K|)/SC(|K'|)`
is a quasi-isomorphism whenever `σ` is a maximal simplex of `K`. -/
lemma excision_pair_isQuasiIso (R : Type) [CommRing R] {n : ℕ} (K : ASC n)
    (σ : Finset (Fin n)) (hσ : σ ∈ K.simps) (hmax : ∀ τ ∈ K.simps, τ.card ≤ σ.card) :
    let h1 : (bdryASC σ).simps ⊆ (simplexASC σ).simps := fun _ h => (Finset.mem_erase.mp h).2
    let h2 : (eraseMaxASC K σ hmax).simps ⊆ K.simps := fun _ h => (Finset.mem_erase.mp h).2
    let h3 : (bdryASC σ).simps ⊆ (eraseMaxASC K σ hmax).simps := bdryASC_sub_eraseMax K σ hσ hmax
    let h4 : (simplexASC σ).simps ⊆ K.simps := simplexASC_sub_of_mem hσ
    (ChCpx.quotMap (i := pushMap R (incK h1)) (j := pushMap R (incK h2))
      (pushMap R (incK h3)) (pushMap R (incK h4))
      (fun q a => by
        change pushSC R (incK h4) q (pushSC R (incK h1) q a) =
               pushSC R (incK h2) q (pushSC R (incK h3) q a)
        rw [pushSC_comp, pushSC_comp]; rfl)).IsQuasiIso := by
  intro h1 h2 h3 h4
  have hne : σ.Nonempty := K.nonempty_mem σ hσ
  let b := faceBary σ
  let U : Set (RealK K) := {x | x.1 ≠ b}
  let V : Set (RealK K) := {x | ∀ i ∈ σ, 0 < x.1 i}
  let U' : Set (RealK (simplexASC σ)) := {x | x.1 ≠ b}
  let V' : Set (RealK (simplexASC σ)) := {x | ∀ i ∈ σ, 0 < x.1 i}
  have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val
  have hU'_open : IsOpen U' := isOpen_ne.preimage continuous_subtype_val
  have hV_open : IsOpen V := by
    have : V = ⋂ i ∈ σ, {x : RealK K | 0 < x.1 i} := by ext x; simp [V]
    rw [this]; exact isOpen_biInter_finset fun i _ =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hV'_open : IsOpen V' := by
    have : V' = ⋂ i ∈ σ, {x : RealK (simplexASC σ) | 0 < x.1 i} := by ext x; simp [V']
    rw [this]; exact isOpen_biInter_finset fun i _ =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hcov : U ∪ V = univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, U, V, mem_ofPred_eq]
    by_cases hxb : x.1 = b
    · right; intro i hi; rw [hxb]; simp only [b, faceBary, hi, ↓reduceIte]
      exact inv_pos.mpr (by exact_mod_cast hne.card_pos)
    · exact Or.inl hxb
  have hcov' : U' ∪ V' = univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, U', V', mem_ofPred_eq]
    by_cases hxb : x.1 = b
    · right; intro i hi; rw [hxb]; simp only [b, faceBary, hi, ↓reduceIte]
      exact inv_pos.mpr (by exact_mod_cast hne.card_pos)
    · exact Or.inl hxb
  have hV_supp : ∀ x : RealK K, x ∈ V → ∀ i, x.1 i ≠ 0 → i ∈ σ := by
    intro x hx i hi
    obtain ⟨τ, hτ, htx⟩ := x.2.2.2
    have hsub : σ ⊆ τ := fun j hj => htx j (hx j hj).ne'
    have heq : σ = τ := Finset.eq_of_subset_of_card_le hsub (hmax τ hτ)
    rw [heq]; exact htx i hi
  -- Homeomorphism `↥V' ≃ₜ ↥V` and `↥(U' ∩ V') ≃ₜ ↥(U ∩ V)`!
  let vMap : C(↥V', ↥V) :=
    ⟨fun x => ⟨incK h4 x.1, x.2⟩, (incK h4).continuous.comp continuous_subtype_val |>.subtype_mk _⟩
  let vInv : C(↥V, ↥V') :=
    ⟨fun x => ⟨⟨x.1.1, x.1.2.1, x.1.2.2.1, ⟨σ, Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr le_rfl⟩, hV_supp x.1 x.2⟩⟩, x.2⟩,
     (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _).subtype_mk _⟩
  let uvMap : C(↥(U' ∩ V'), ↥(U ∩ V)) :=
    ⟨fun x => ⟨incK h4 x.1, ⟨x.2.1, x.2.2⟩⟩,
     ((incK h4).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let uvInv : C(↥(U ∩ V), ↥(U' ∩ V')) :=
    ⟨fun x => ⟨⟨x.1.1, x.1.2.1, x.1.2.2.1, ⟨σ, Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr le_rfl⟩, hV_supp x.1 x.2.2⟩⟩, ⟨x.2.1, x.2.2⟩⟩,
     ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hK'_sub_U : ∀ x : RealK (eraseMaxASC K σ hmax), incK h2 x ∈ U := by
    intro x heq
    obtain ⟨τ, hτ, htx⟩ := x.2.2.2
    have hsub : σ ⊆ τ := fun i hi => htx i (by
      have hv : x.1 i = (σ.card : ℝ)⁻¹ := by
        have := congrFun heq i; simpa [incK, b, faceBary, hi] using this
      rw [hv]; exact inv_ne_zero (by exact_mod_cast hne.card_pos.ne'))
    exact (Finset.mem_erase.mp hτ).1 (Finset.eq_of_subset_of_card_le hsub (hmax τ (Finset.mem_erase.mp hτ).2)).symm
  have hB_sub_U' : ∀ x : RealK (bdryASC σ), incK h1 x ∈ U' := by
    intro x heq
    obtain ⟨τ, hτ, htx⟩ := x.2.2.2
    have hsub : σ ⊆ τ := fun i hi => htx i (by
      have hv : x.1 i = (σ.card : ℝ)⁻¹ := by
        have := congrFun heq i; simpa [incK, b, faceBary, hi] using this
      rw [hv]; exact inv_ne_zero (by exact_mod_cast hne.card_pos.ne'))
    exact (Finset.mem_erase.mp hτ).1 (Finset.Subset.antisymm
      (Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hτ).2).2) hsub)
  let incK'_U : C(RealK (eraseMaxASC K σ hmax), ↥U) :=
    ⟨fun x => ⟨incK h2 x, hK'_sub_U x⟩, (incK h2).continuous.subtype_mk _⟩
  let incB_U' : C(RealK (bdryASC σ), ↥U') :=
    ⟨fun x => ⟨incK h1 x, hB_sub_U' x⟩, (incK h1).continuous.subtype_mk _⟩
  -- Excision gives quasi-isos `SC(V)/SC(U∩V) → SC(|K|)/SC(U)` and `SC(V')/SC(U'∩V') → SC(|Δσ|)/SC(U')`.
  let iUV : C(↥(U ∩ V), ↥V) := ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩
  let iVU : C(↥(U ∩ V), ↥U) := ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
  let iUV' : C(↥(U' ∩ V'), ↥V') := ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩
  let iVU' : C(↥(U' ∩ V'), ↥U') := ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
  have hExcK := excision_isQuasiIso R hU_open hV_open hcov
  have hExcΔ := excision_isQuasiIso R hU'_open hV'_open hcov'
  have hv_qi : (pushMap R vMap).IsQuasiIso :=
    homotopyEquiv_isQuasiIso R vMap vInv
      ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => rfl)
      ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => rfl)
  have huv_qi : (pushMap R uvMap).IsQuasiIso :=
    homotopyEquiv_isQuasiIso R uvMap uvInv
      ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => rfl)
      ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => rfl)
  have hqV : (ChCpx.quotMap (i := pushMap R iUV') (j := pushMap R iUV)
      (pushMap R uvMap) (pushMap R vMap) (fun q a => by
        change pushSC R vMap q (pushSC R iUV' q a) = pushSC R iUV q (pushSC R uvMap q a)
        rw [pushSC_comp, pushSC_comp]; rfl)).IsQuasiIso :=
    ChCpx.quotMap_isQuasiIso
      (fun q => pushSC_injective R iUV' (Set.inclusion_injective Set.inter_subset_right) q)
      (fun q => pushSC_injective R iUV (Set.inclusion_injective Set.inter_subset_right) q)
      (pushMap R uvMap) (pushMap R vMap) _ huv_qi hv_qi
  let incU'_U : C(↥U', ↥U) :=
    ⟨fun x => ⟨incK h4 x.1, x.2⟩, ((incK h4).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hδ : (ChCpx.quotMap (i := pushMap R (incU U')) (j := pushMap R (incU U))
      (pushMap R incU'_U) (pushMap R (incK h4)) (fun q a => by
        change pushSC R (incK h4) q (pushSC R (incU U') q a) =
               pushSC R (incU U) q (pushSC R incU'_U q a)
        rw [pushSC_comp, pushSC_comp]; rfl)).IsQuasiIso := by
    let e1 := ChCpx.quotMap (i := pushMap R iUV') (j := pushMap R (incU U'))
      (pushMap R iVU') (pushMap R (incU V')) (fun q a => by
        change pushSC R (incU V') q (pushSC R iUV' q a) = pushSC R (incU U') q (pushSC R iVU' q a)
        rw [pushSC_comp, pushSC_comp]; rfl)
    let e2 := ChCpx.quotMap (i := pushMap R iUV) (j := pushMap R (incU U))
      (pushMap R iVU) (pushMap R (incU V)) (fun q a => by
        change pushSC R (incU V) q (pushSC R iUV q a) = pushSC R (incU U) q (pushSC R iVU q a)
        rw [pushSC_comp, pushSC_comp]; rfl)
    let mv := ChCpx.quotMap (i := pushMap R iUV') (j := pushMap R iUV)
      (pushMap R uvMap) (pushMap R vMap) (fun q a => by
        change pushSC R vMap q (pushSC R iUV' q a) = pushSC R iUV q (pushSC R uvMap q a)
        rw [pushSC_comp, pushSC_comp]; rfl)
    let δ := ChCpx.quotMap (i := pushMap R (incU U')) (j := pushMap R (incU U))
      (pushMap R incU'_U) (pushMap R (incK h4)) (fun q a => by
        change pushSC R (incK h4) q (pushSC R (incU U') q a) =
               pushSC R (incU U) q (pushSC R incU'_U q a)
        rw [pushSC_comp, pushSC_comp]; rfl)
    have hsq : δ.comp e1 = e2.comp mv := ChCpx.Map.ext fun q x => by
      obtain ⟨b, rfl⟩ := ChCpx.quot_mk_surj (pushMap R iUV') q x
      change (ChCpx.mkQuot (pushMap R (incU U))).f q (pushSC R (incK h4) q (pushSC R (incU V') q b)) =
             (ChCpx.mkQuot (pushMap R (incU U))).f q (pushSC R (incU V) q (pushSC R vMap q b))
      rw [pushSC_comp, pushSC_comp]; rfl
    exact ChCpx.Map.IsQuasiIso.of_comp_right (hsq ▸ hExcK.comp hqV) hExcΔ
  -- Now prove `incK'_U : |K'| ↪ U` and `incB_U' : |∂σ| ↪ U'` are homotopy equivalences!
  have hβ_γ : (pushMap R incK'_U).IsQuasiIso ∧ (pushMap R incB_U').IsQuasiIso := by
    by_cases hc : σ.card < 2
    · -- `d = 0`: `σ = {v}` is an isolated vertex, so `incK'_U` and `incB_U'` are bijective homeos!
      have hcard1 : σ.card = 1 := by have := hne.card_pos; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hU_eq : ∀ x : ↥U, ∃ τ ∈ (eraseMaxASC K {v} hmax).simps, ∀ i, x.1.1 i ≠ 0 → i ∈ τ := fun x => by
        obtain ⟨τ, hτ, htx⟩ := x.1.2.2.2
        refine ⟨τ, Finset.mem_erase.mpr ⟨fun heq => x.2 (funext fun i => ?_), hτ⟩, htx⟩
        subst heq
        by_cases hi : i = v
        · subst hi; simp only [b, faceBary, Finset.mem_singleton_self, ↓reduceIte, Finset.card_singleton,
            Nat.cast_one, inv_one]
          calc x.1.1 i = ∑ j, x.1.1 j := (Finset.sum_eq_single i (fun j _ hj => by
                by_contra hne0; exact hj (Finset.mem_singleton.mp (htx j hne0)))
                (fun h => (h (Finset.mem_univ _)).elim)).symm
            _ = 1 := x.1.2.2.1
        · simp only [b, faceBary, Finset.mem_singleton.not.mpr hi, ↓reduceIte]
          by_contra hne0; exact hi (Finset.mem_singleton.mp (htx i hne0))
      have hU'_empty : IsEmpty ↥U' := ⟨fun x => by
        obtain ⟨τ, hτ, htx⟩ := x.1.2.2.2
        have hτv : τ = {v} := Finset.Subset.antisymm
          (Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2)
          (by obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hτ).1
              have := Finset.mem_singleton.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2 hj)
              subst this; exact Finset.singleton_subset_iff.mpr hj)
        subst hτv
        apply x.2; funext i
        by_cases hi : i = v
        · subst hi; simp only [b, faceBary, Finset.mem_singleton_self, ↓reduceIte, Finset.card_singleton,
            Nat.cast_one, inv_one]
          calc x.1.1 i = ∑ j, x.1.1 j := (Finset.sum_eq_single i (fun j _ hj => by
                by_contra hne0; exact hj (Finset.mem_singleton.mp (htx j hne0)))
                (fun h => (h (Finset.mem_univ _)).elim)).symm
            _ = 1 := x.1.2.2.1
        · simp only [b, faceBary, Finset.mem_singleton.not.mpr hi, ↓reduceIte]
          by_contra hne0; exact hi (Finset.mem_singleton.mp (htx i hne0))⟩
      let rU : C(↥U, RealK (eraseMaxASC K {v} hmax)) :=
        ⟨fun x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, hU_eq x⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      let rU' : C(↥U', RealK (bdryASC {v})) :=
        ⟨fun x => (hU'_empty.false x).elim, continuous_of_discreteTopology⟩
      exact ⟨homotopyEquiv_isQuasiIso R incK'_U rU
          ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => rfl)
          ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => rfl),
        homotopyEquiv_isQuasiIso R incB_U' rU'
          ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun x => (hU'_empty.false (incB_U' x)).elim)
          ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun x => (hU'_empty.false x).elim)⟩
    · -- `d ≥ 1`: radial projection from `faceBary σ`!
      have hc2 : 2 ≤ σ.card := by omega
      have hinf_cont : Continuous (fun x : Fin n → ℝ => σ.inf' hne x) := by
        suffices ∀ (s : Finset (Fin n)) (hs : s.Nonempty), Continuous (fun x : Fin n → ℝ => s.inf' hs x) from
          this σ hne
        intro s; induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | @insert a t hat ih =>
          intro _
          by_cases ht : t.Nonempty
          · have heq : (fun x : Fin n → ℝ => (insert a t).inf' (Finset.insert_nonempty a t) x) =
                (fun x : Fin n → ℝ => min (x a) (t.inf' ht x)) :=
              funext fun x => Finset.inf'_insert ht x
            rw [heq]; exact (continuous_apply a).min (ih ht)
          · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
            subst hte; simp [continuous_apply a]
      -- Piecewise retraction `rU : U → |K'|` glued on closed sets `F1 = |K'|` and `F2 = |Δσ| \ {b}`.
      let F1 : Set ↥U := {x | ∃ τ ∈ (eraseMaxASC K σ hmax).simps, ∀ i, x.1.1 i ≠ 0 → i ∈ τ}
      let F2 : Set ↥U := {x | ∀ i, x.1.1 i ≠ 0 → i ∈ σ}
      have hF1_cl : IsClosed F1 := by
        have : F1 = ⋃ τ ∈ (eraseMaxASC K σ hmax).simps, ⋂ i : Fin n,
            if i ∈ τ then univ else {x : ↥U | x.1.1 i = 0} := by
          ext x; simp only [F1, mem_iUnion, mem_iInter, mem_ofPred_eq]
          constructor
          · rintro ⟨τ, hτ, hx⟩; exact ⟨τ, hτ, fun i => by by_cases hi : i ∈ τ; simp [hi]; simp [hi]; by_contra hne; exact hi (hx i hne)⟩
          · rintro ⟨τ, hτ, hx⟩; exact ⟨τ, hτ, fun i hi => by have := hx i; by_contra hni; simp [hni] at this; exact hi this⟩
        rw [this]
        exact isClosed_biUnion_finset fun τ _ => isClosed_iInter fun i => by
          by_cases hi : i ∈ τ; simp [hi]; simp [hi]
          exact isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
      have hF2_cl : IsClosed F2 := by
        have : F2 = ⋂ i : Fin n, if i ∈ σ then univ else {x : ↥U | x.1.1 i = 0} := by
          ext x; simp only [F2, mem_iInter, mem_ofPred_eq]
          constructor
          · intro hx i; by_cases hi : i ∈ σ; simp [hi]; simp [hi]; by_contra hne; exact hi (hx i hne)
          · intro hx i hi; have := hx i; by_contra hni; simp [hni] at this; exact hi this
        rw [this]; exact isClosed_iInter fun i => by
          by_cases hi : i ∈ σ; simp [hi]; simp [hi]
          exact isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
      have hFcov : ∀ x : ↥U, x ∈ F1 ∨ x ∈ F2 := fun x => by
        obtain ⟨τ, hτ, htx⟩ := x.1.2.2.2
        by_cases he : τ = σ
        · subst he; exact Or.inr htx
        · exact Or.inl ⟨τ, Finset.mem_erase.mpr ⟨he, hτ⟩, htx⟩
      classical
      let rFun (x : ↥U) : Fin n → ℝ := if x ∈ F1 then x.1.1 else radProj σ hne x.1.1
      have hr_mem : ∀ x : ↥U, (∀ i, 0 ≤ rFun x i) ∧ (∑ i, rFun x i) = 1 ∧
          ∃ τ ∈ (eraseMaxASC K σ hmax).simps, ∀ i, rFun x i ≠ 0 → i ∈ τ := fun x => by
        by_cases h1x : x ∈ F1
        · simp only [rFun, h1x, ↓reduceIte]; exact ⟨x.1.2.1, x.1.2.2.1, h1x⟩
        · have h2x : x ∈ F2 := (hFcov x).resolve_left h1x
          simp only [rFun, h1x, ↓reduceIte]
          have hs := radProj_spec σ hne hc2 x.1.2.1 x.1.2.2.1 h2x x.2
          exact ⟨hs.2.2.1, hs.2.2.2.1, let ⟨τ, hτ, hst⟩ := hs.2.2.2.2.1; ⟨τ, h3 hτ, hst⟩⟩
      have hagree : ∀ x : ↥U, x ∈ F1 → x ∈ F2 → radProj σ hne x.1.1 = x.1.1 := fun x hx1 hx2 => by
        obtain ⟨τ, hτ, htx⟩ := hx1
        exact radProj_eq_self_of_mem_bdry σ hne x.1.2.1
          (Finset.univ.filter fun i : Fin n => x.1.1 i ≠ 0)
          (Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hτ).1
            (Finset.eq_of_subset_of_card_le (heq ▸ fun i hi => htx i (Finset.mem_filter.mp hi).2)
              (hmax τ (Finset.mem_erase.mp hτ).2)).symm,
            Finset.mem_erase.mpr ⟨by
              intro he; have h0 : ∑ i, x.1.1 i = 0 := Finset.sum_eq_zero fun i _ => by
                by_contra hne0; exact Finset.notMem_empty i (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)
              linarith [x.1.2.2.1],
              Finset.mem_powerset.mpr fun i hi => hx2 i (Finset.mem_filter.mp hi).2⟩⟩)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hr_cont : Continuous rFun := by
        refine continuous_iff_isClosed.mpr fun s hs => ?_
        have hpre : rFun ⁻¹' s = (F1 ∩ (fun x : ↥U => x.1.1) ⁻¹' s) ∪ (F2 ∩ (fun x : ↥U => radProj σ hne x.1.1) ⁻¹' s) := by
          ext x; simp only [mem_preimage, mem_union, mem_inter_iff]
          constructor
          · intro hx
            by_cases h1x : x ∈ F1
            · exact Or.inl ⟨h1x, by simpa [rFun, h1x] using hx⟩
            · exact Or.inr ⟨(hFcov x).resolve_left h1x, by simpa [rFun, h1x] using hx⟩
          · rintro (⟨h1x, hx⟩ | ⟨h2x, hx⟩)
            · simpa [rFun, h1x] using hx
            · by_cases h1x : x ∈ F1
              · simp only [rFun, h1x, ↓reduceIte]
                rw [← hagree x h1x h2x]; exact hx
              · simpa [rFun, h1x] using hx
        rw [hpre]
        refine (hF1_cl.inter (hs.preimage (continuous_subtype_val.comp continuous_subtype_val))).union ?_
        -- `F2 ∩ radProj⁻¹ s` is closed because `radProj` is continuous on `F2`!
        have hcont_F2 : ContinuousOn (fun x : ↥U => radProj σ hne x.1.1) F2 := by
          refine continuousOn_pi.mpr fun i => ?_
          by_cases hi : i ∈ σ
          · have hfun : (fun x : ↥U => radProj σ hne x.1.1 i) =
                (fun x : ↥U => x.1.1 i - σ.inf' hne x.1.1) /
                (fun x : ↥U => 1 - (σ.card : ℝ) * σ.inf' hne x.1.1) := by
              funext x; simp [radProj, hi]
            rw [hfun]
            refine ContinuousOn.div ?_ ?_ ?_
            · exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
                (hinf_cont.comp (continuous_subtype_val.comp continuous_subtype_val))).continuousOn
            · exact (continuous_const.sub (continuous_const.mul
                (hinf_cont.comp (continuous_subtype_val.comp continuous_subtype_val)))).continuousOn
            · intro x hx
              exact (radProj_spec σ hne hc2 x.1.2.1 x.1.2.2.1 hx x.2).2.1.ne'
          · simpa [radProj, hi] using (continuousOn_const : ContinuousOn (fun _ : ↥U => (0 : ℝ)) F2)
        have hcl : IsClosed (F2 ∩ (fun x : ↥U => radProj σ hne x.1.1) ⁻¹' s) :=
          hcont_F2.preimage_isClosed_of_isClosed hF2_cl hs
        exact hcl
      let rU : C(↥U, RealK (eraseMaxASC K σ hmax)) := ⟨fun x => ⟨rFun x, hr_mem x⟩, hr_cont.subtype_mk _⟩
      let HU : C(I × ↥U, ↥U) :=
        ⟨fun ⟨t, x⟩ =>
          ⟨⟨fun i => (1 - t.val) * x.1.1 i + t.val * rFun x i,
           ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.1.2.1 i)) (mul_nonneg t.2.1 ((hr_mem x).1 i)),
            by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.1.2.2.1, (hr_mem x).2.1]; ring,
            by
              by_cases h1x : x ∈ F1
              · obtain ⟨τ, hτ, htx⟩ := h1x
                have h1x' : x ∈ F1 := ⟨τ, hτ, htx⟩
                exact ⟨τ, (Finset.mem_erase.mp hτ).2, fun i hi => by
                  simp only [rFun, h1x', ↓reduceIte] at hi
                  by_contra hni; simp [show x.1.1 i = 0 by by_contra hne0; exact hni (htx i hne0)] at hi⟩
              · have h2x : x ∈ F2 := (hFcov x).resolve_left h1x
                refine ⟨σ, hσ, fun i hi => ?_⟩
                simp only [rFun, h1x, ↓reduceIte] at hi
                by_contra hni
                have hx0 : x.1.1 i = 0 := by by_contra hne0; exact hni (h2x i hne0)
                have hr0 : radProj σ hne x.1.1 i = 0 := by simp [radProj, hni]
                simp [hx0, hr0] at hi⟩⟩,
           by
             by_cases h1x : x ∈ F1
             · simp only [rFun, h1x, ↓reduceIte]
               convert hK'_sub_U ⟨x.1.1, x.1.2.1, x.1.2.2.1, h1x⟩ using 1
               apply Subtype.ext; funext i
               change (1 - t.val) * x.1.1 i + t.val * x.1.1 i = x.1.1 i
               ring
             · have h2x : x ∈ F2 := (hFcov x).resolve_left h1x
               simp only [rFun, h1x, ↓reduceIte]
               exact (radProj_spec σ hne hc2 x.1.2.1 x.1.2.2.1 h2x x.2).2.2.2.2.2.2.2 t.val t.2.1 t.2.2⟩,
         ((continuous_pi fun i =>
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
           ((continuous_subtype_val.comp continuous_fst).mul
             ((continuous_apply i).comp (hr_cont.comp continuous_snd)))).subtype_mk _).subtype_mk _⟩
      -- Same radial projection restricted to `U' = |Δσ| \ {b}` → `|∂σ|`!
      have hrU'_cont : Continuous (fun x : ↥U' => radProj σ hne x.1.1) := by
        refine continuous_pi fun i => ?_
        by_cases hi : i ∈ σ
        · have hfun : (fun x : ↥U' => radProj σ hne x.1.1 i) =
              (fun x : ↥U' => x.1.1 i - σ.inf' hne x.1.1) /
              (fun x : ↥U' => 1 - (σ.card : ℝ) * σ.inf' hne x.1.1) := by
            funext x; simp [radProj, hi]
          rw [hfun]
          refine Continuous.div ?_ ?_ ?_
          · exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
              (hinf_cont.comp (continuous_subtype_val.comp continuous_subtype_val))
          · exact continuous_const.sub (continuous_const.mul
              (hinf_cont.comp (continuous_subtype_val.comp continuous_subtype_val)))
          · intro x
            have hsupp : ∀ j, x.1.1 j ≠ 0 → j ∈ σ := fun j hj => by
              obtain ⟨τ, hτ, htx⟩ := x.1.2.2.2
              exact Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2 (htx j hj)
            exact (radProj_spec σ hne hc2 x.1.2.1 x.1.2.2.1 hsupp x.2).2.1.ne'
        · simpa [radProj, hi] using (continuous_const : Continuous (fun _ : ↥U' => (0 : ℝ)))
      let rU' : C(↥U', RealK (bdryASC σ)) :=
        ⟨fun x =>
          have hsupp : ∀ j, x.1.1 j ≠ 0 → j ∈ σ := fun j hj => by
            obtain ⟨τ, hτ, htx⟩ := x.1.2.2.2
            exact Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2 (htx j hj)
          have hs := radProj_spec σ hne hc2 x.1.2.1 x.1.2.2.1 hsupp x.2
          ⟨radProj σ hne x.1.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩,
         hrU'_cont.subtype_mk _⟩
      let HU' : C(I × ↥U', ↥U') :=
        ⟨fun ⟨t, x⟩ =>
          have hsupp : ∀ j, x.1.1 j ≠ 0 → j ∈ σ := fun j hj => by
            obtain ⟨τ, hτ, htx⟩ := x.1.2.2.2
            exact Finset.mem_powerset.mp (Finset.mem_erase.mp hτ).2 (htx j hj)
          have hs := radProj_spec σ hne hc2 x.1.2.1 x.1.2.2.1 hsupp x.2
          ⟨⟨fun i => (1 - t.val) * x.1.1 i + t.val * radProj σ hne x.1.1 i,
           ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.1.2.1 i)) (mul_nonneg t.2.1 (hs.2.2.1 i)),
            by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.1.2.2.1, hs.2.2.2.1]; ring,
            ⟨σ, Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr le_rfl⟩, fun i hi => by
              by_contra hni
              have hx0 : x.1.1 i = 0 := by by_contra hne0; exact hni (hsupp i hne0)
              have hr0 : radProj σ hne x.1.1 i = 0 := by simp [radProj, hni]
              simp [hx0, hr0] at hi⟩⟩⟩,
           hs.2.2.2.2.2.2.2 t.val t.2.1 t.2.2⟩,
         ((continuous_pi fun i =>
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
           ((continuous_subtype_val.comp continuous_fst).mul
             ((continuous_apply i).comp (hrU'_cont.comp continuous_snd)))).subtype_mk _).subtype_mk _⟩
      exact ⟨homotopyEquiv_isQuasiIso R incK'_U rU
          ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun x => Subtype.ext (funext fun i => by
            have hx1 : incK'_U x ∈ F1 := x.2.2.2
            change x.1 i = (if incK'_U x ∈ F1 then x.1 else radProj σ hne x.1) i
            rw [if_pos hx1]))
          HU (fun x => Subtype.ext (Subtype.ext (funext fun i => by simp [HU])))
          (fun x => Subtype.ext (Subtype.ext (funext fun i => by simp [HU, incK'_U, rU, incK]))),
        homotopyEquiv_isQuasiIso R incB_U' rU'
          ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun x => Subtype.ext (by
            obtain ⟨τ, hτ, htx⟩ := x.2.2.2
            exact (radProj_eq_self_of_mem_bdry σ hne x.2.1 τ hτ htx).symm))
          HU' (fun x => Subtype.ext (Subtype.ext (funext fun i => by simp [HU'])))
          (fun x => Subtype.ext (Subtype.ext (funext fun i => by simp [HU', incB_U', rU', incK])))⟩
  have hγ : (ChCpx.quotMap (i := pushMap R (incK h2)) (j := pushMap R (incU U))
      (pushMap R incK'_U) (ChCpx.Map.id (SCpx R (RealK K))) (fun q a => by
        change pushSC R (incK h2) q a = pushSC R (incU U) q (pushSC R incK'_U q a)
        rw [pushSC_comp]; rfl)).IsQuasiIso :=
    ChCpx.quotMap_isQuasiIso
      (fun q => pushSC_injective R (incK h2) (fun _ _ h => Subtype.ext (congrArg (fun z : RealK K => z.1) h)) q)
      (fun q => pushSC_injective R (incU U) Subtype.val_injective q)
      (pushMap R incK'_U) (ChCpx.Map.id _) _ hβ_γ.1 (ChCpx.Map.IsQuasiIso.id _)
  have hβ : (ChCpx.quotMap (i := pushMap R (incK h1)) (j := pushMap R (incU U'))
      (pushMap R incB_U') (ChCpx.Map.id (SCpx R (RealK (simplexASC σ)))) (fun q a => by
        change pushSC R (incK h1) q a = pushSC R (incU U') q (pushSC R incB_U' q a)
        rw [pushSC_comp]; rfl)).IsQuasiIso :=
    ChCpx.quotMap_isQuasiIso
      (fun q => pushSC_injective R (incK h1) (fun _ _ h => Subtype.ext (congrArg (fun z : RealK (simplexASC σ) => z.1) h)) q)
      (fun q => pushSC_injective R (incU U') Subtype.val_injective q)
      (pushMap R incB_U') (ChCpx.Map.id _) _ hβ_γ.2 (ChCpx.Map.IsQuasiIso.id _)
  let α := ChCpx.quotMap (i := pushMap R (incK h1)) (j := pushMap R (incK h2))
    (pushMap R (incK h3)) (pushMap R (incK h4)) (fun q a => by
      change pushSC R (incK h4) q (pushSC R (incK h1) q a) =
             pushSC R (incK h2) q (pushSC R (incK h3) q a)
      rw [pushSC_comp, pushSC_comp]; rfl)
  let β := ChCpx.quotMap (i := pushMap R (incK h1)) (j := pushMap R (incU U'))
    (pushMap R incB_U') (ChCpx.Map.id _) (fun q a => by
      change pushSC R (incK h1) q a = pushSC R (incU U') q (pushSC R incB_U' q a)
      rw [pushSC_comp]; rfl)
  let γ := ChCpx.quotMap (i := pushMap R (incK h2)) (j := pushMap R (incU U))
    (pushMap R incK'_U) (ChCpx.Map.id _) (fun q a => by
      change pushSC R (incK h2) q a = pushSC R (incU U) q (pushSC R incK'_U q a)
      rw [pushSC_comp]; rfl)
  let δ := ChCpx.quotMap (i := pushMap R (incU U')) (j := pushMap R (incU U))
    (pushMap R incU'_U) (pushMap R (incK h4)) (fun q a => by
      change pushSC R (incK h4) q (pushSC R (incU U') q a) =
             pushSC R (incU U) q (pushSC R incU'_U q a)
      rw [pushSC_comp, pushSC_comp]; rfl)
  have hsq : γ.comp α = δ.comp β := ChCpx.Map.ext fun q x => by
    obtain ⟨c, rfl⟩ := ChCpx.quot_mk_surj (pushMap R (incK h1)) q x; rfl
  exact ChCpx.Map.IsQuasiIso.of_comp_left (hsq ▸ hδ.comp hβ) hγ

/-- Main topological theorem: for every finite abstract simplicial complex `K` on `Fin n`
and every commutative ring `R`, `iotaMap R K` induces an isomorphism on homology in all degrees. -/
theorem simplicial_iso_singular (R : Type) [CommRing R] {n : ℕ} :
    ∀ (m : ℕ) (K : ASC n), K.simps.card ≤ m → (iotaMap R K).IsQuasiIso
  | m, K, hcard => by
    by_cases hemp : K.simps = ∅
    · intro q
      have hSimp_emp : IsEmpty (Simp K q) := ⟨fun σ => by have := σ.2; simp [hemp] at this⟩
      have hReal_emp : IsEmpty (RealK K) := ⟨fun x => by
        obtain ⟨τ, hτ, _⟩ := x.2.2.2; simp [hemp] at hτ⟩
      have hC_emp : IsEmpty C(Δ q, RealK K) := ⟨fun σ => hReal_emp.false (σ (stdSimplex.vertex 0))⟩
      have hS1 : Subsingleton ((SCx R K).Hom q) :=
        subsingleton_iff.mpr fun a b => by
          obtain ⟨za, hza, rfl⟩ := (SCx R K).mkHom_surj q a
          obtain ⟨zb, hzb, rfl⟩ := (SCx R K).mkHom_surj q b
          have : za = zb := Finsupp.ext fun σ => (hSimp_emp.false σ).elim
          subst this; rfl
      have hS2 : Subsingleton ((SCpx R (RealK K)).Hom q) :=
        subsingleton_iff.mpr fun a b => by
          obtain ⟨za, hza, rfl⟩ := (SCpx R (RealK K)).mkHom_surj q a
          obtain ⟨zb, hzb, rfl⟩ := (SCpx R (RealK K)).mkHom_surj q b
          have : za = zb := Finsupp.ext fun σ => (hC_emp.false σ).elim
          subst this; rfl
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hneK : K.simps.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image K.simps Finset.card hneK
      cases m with
      | zero =>
        have := hneK.card_pos; omega
      | succ m' =>
        let K' := eraseMaxASC K σ hmax
        have hK'_card : K'.simps.card ≤ m' := by
          have : K'.simps.card + 1 = K.simps.card := by
            rw [show K'.simps = K.simps.erase σ from rfl, Finset.card_erase_add_one hσ]
          omega
        have hB_card : (bdryASC σ).simps.card ≤ m' :=
          (Finset.card_le_card (bdryASC_sub_eraseMax K σ hσ hmax)).trans hK'_card
        have ih_K' : (iotaMap R K').IsQuasiIso := simplicial_iso_singular R m' K' hK'_card
        have ih_B : (iotaMap R (bdryASC σ)).IsQuasiIso := simplicial_iso_singular R m' (bdryASC σ) hB_card
        have hΔ : (iotaMap R (simplexASC σ)).IsQuasiIso :=
          iotaMap_simplex_isQuasiIso R σ (K.nonempty_mem σ hσ)
        let h1 : (bdryASC σ).simps ⊆ (simplexASC σ).simps := fun _ h => (Finset.mem_erase.mp h).2
        let h2 : K'.simps ⊆ K.simps := fun _ h => (Finset.mem_erase.mp h).2
        let h3 : (bdryASC σ).simps ⊆ K'.simps := bdryASC_sub_eraseMax K σ hσ hmax
        let h4 : (simplexASC σ).simps ⊆ K.simps := simplexASC_sub_of_mem hσ
        have hq_ΔB := ChCpx.quotMap_isQuasiIso
          (incSCx_injective R h1)
          (fun q => pushSC_injective R (incK h1) (fun _ _ h => Subtype.ext (congrArg (fun z : RealK (simplexASC σ) => z.1) h)) q)
          (iotaMap R (bdryASC σ)) (iotaMap R (simplexASC σ))
          (iotaMap_comm_inc R h1) ih_B hΔ
        have hq_simp := quot_simp_isQuasiIso R K σ hσ hmax
        have hq_exc := excision_pair_isQuasiIso R K σ hσ hmax
        let q_simp := ChCpx.quotMap (i := incSCx R h1) (j := incSCx R h2) (incSCx R h3) (incSCx R h4)
          (fun q a => by
            induction a using Finsupp.induction_linear with
            | zero => simp
            | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
            | single τ c => simp [incSCx])
        let q_KK' := ChCpx.quotMap (i := incSCx R h2) (j := pushMap R (incK h2))
          (iotaMap R K') (iotaMap R K) (iotaMap_comm_inc R h2)
        let q_ΔB := ChCpx.quotMap (i := incSCx R h1) (j := pushMap R (incK h1))
          (iotaMap R (bdryASC σ)) (iotaMap R (simplexASC σ)) (iotaMap_comm_inc R h1)
        let q_exc := ChCpx.quotMap (i := pushMap R (incK h1)) (j := pushMap R (incK h2))
          (pushMap R (incK h3)) (pushMap R (incK h4)) (fun q a => by
            change pushSC R (incK h4) q (pushSC R (incK h1) q a) =
                   pushSC R (incK h2) q (pushSC R (incK h3) q a)
            rw [pushSC_comp, pushSC_comp]; rfl)
        have hsq : q_KK'.comp q_simp = q_exc.comp q_ΔB := ChCpx.Map.ext fun q x => by
          obtain ⟨a, rfl⟩ := ChCpx.quot_mk_surj (incSCx R h1) q x
          change (ChCpx.mkQuot (pushMap R (incK h2))).f q ((iotaMap R K).f q ((incSCx R h4).f q a)) =
                 (ChCpx.mkQuot (pushMap R (incK h2))).f q ((pushMap R (incK h4)).f q ((iotaMap R (simplexASC σ)).f q a))
          rw [iotaMap_comm_inc R h4]
        have hq_KK'_qi : q_KK'.IsQuasiIso :=
          ChCpx.Map.IsQuasiIso.of_comp_right (hsq ▸ hq_exc.comp hq_ΔB) hq_simp
        exact ChCpx.middle_isQuasiIso
          (incSCx_injective R h2)
          (fun q => pushSC_injective R (incK h2) (fun _ _ h => Subtype.ext (congrArg (fun z : RealK K => z.1) h)) q)
          (iotaMap R K') (iotaMap R K) (iotaMap_comm_inc R h2) ih_K' hq_KK'_qi

end H3Proof

namespace AlgSec

open OMA.S_opg_which_homology_3_spheres_bound_homology_4_balls
open scoped Matrix

/-! ## Part A: Signed naturals `SInt`, `gcdNat`, and `Primrec` decision procedure `acFun` -/

abbrev SInt := Bool × ℕ

def sintZero : SInt := (false, 0)
def sintOne : SInt := (false, 1)
def sintNegOne : SInt := (true, 1)

def sintToInt (z : SInt) : ℤ := if z.1 then -(z.2 : ℤ) else (z.2 : ℤ)

lemma sintToInt_zero : sintToInt sintZero = 0 := by simp [sintToInt, sintZero]
lemma sintToInt_one : sintToInt sintOne = 1 := by simp [sintToInt, sintOne]
lemma sintToInt_negOne : sintToInt sintNegOne = -1 := by simp [sintToInt, sintNegOne]

def sintAdd (a b : SInt) : SInt :=
  if a.1 = b.1 then (a.1, a.2 + b.2)
  else if b.2 ≤ a.2 then (a.1, a.2 - b.2)
  else (b.1, b.2 - a.2)

lemma sintToInt_add (a b : SInt) : sintToInt (sintAdd a b) = sintToInt a + sintToInt b := by
  rcases a with ⟨sa, ma⟩; rcases b with ⟨sb, mb⟩
  cases sa <;> cases sb <;> simp only [sintAdd, sintToInt, Bool.false_eq_true, ↓reduceIte,
    Bool.true_eq_false]
  · omega
  · by_cases h : mb ≤ ma
    · simp only [h, ↓reduceIte]; rw [Int.ofNat_sub h]; simp [sub_eq_add_neg, Bool.false_eq_true]
    · simp only [h, ↓reduceIte]; rw [Int.ofNat_sub (by omega)]; simp; omega
  · by_cases h : mb ≤ ma
    · simp only [h, ↓reduceIte]; rw [Int.ofNat_sub h]; simp; omega
    · simp only [h, ↓reduceIte]; rw [Int.ofNat_sub (by omega)]; simp; omega
  · omega

def sintMul (a b : SInt) : SInt := (xor a.1 b.1, a.2 * b.2)

lemma sintToInt_mul (a b : SInt) : sintToInt (sintMul a b) = sintToInt a * sintToInt b := by
  rcases a with ⟨sa, ma⟩; rcases b with ⟨sb, mb⟩
  cases sa <;> cases sb <;> simp [sintMul, sintToInt]

lemma sint_natAbs (z : SInt) : (sintToInt z).natAbs = z.2 := by
  rcases z with ⟨s, m⟩; cases s <;> simp [sintToInt]

lemma sint_ne_zero_iff (z : SInt) : sintToInt z ≠ 0 ↔ z.2 ≠ 0 := by
  rcases z with ⟨s, m⟩; cases s <;> simp [sintToInt]

def gcdNat (a b : ℕ) : ℕ :=
  (List.range (max a b + 1)).foldl (fun acc d =>
    if d ≠ 0 ∧ a % d = 0 ∧ b % d = 0 then d else acc) 0

lemma gcdNat_eq (a b : ℕ) : gcdNat a b = Nat.gcd a b := by
  have haux : ∀ k : ℕ,
      let r := (List.range k).foldl (fun acc d =>
        if d ≠ 0 ∧ a % d = 0 ∧ b % d = 0 then d else acc) 0
      (r = 0 ∨ (r ≠ 0 ∧ r ∣ a ∧ r ∣ b)) ∧
      (∀ d, d < k → d ≠ 0 → d ∣ a → d ∣ b → d ≤ r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set r := (List.range k).foldl (fun acc d =>
        if d ≠ 0 ∧ a % d = 0 ∧ b % d = 0 then d else acc) 0
      by_cases hk : k ≠ 0 ∧ a % k = 0 ∧ b % k = 0
      · rw [if_pos hk]
        refine ⟨Or.inr ⟨hk.1, Nat.dvd_of_mod_eq_zero hk.2.1, Nat.dvd_of_mod_eq_zero hk.2.2⟩, ?_⟩
        intro d hd _ _ _; omega
      · rw [if_neg hk]
        refine ⟨ih.1, fun d hd h0 hda hdb => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | rfl
        · exact ih.2 d hlt h0 hda hdb
        · exact (hk ⟨h0, Nat.mod_eq_zero_of_dvd hda, Nat.mod_eq_zero_of_dvd hdb⟩).elim
  have ⟨hr, hmax⟩ := haux (max a b + 1)
  change (List.range (max a b + 1)).foldl _ 0 = Nat.gcd a b
  set r := (List.range (max a b + 1)).foldl (fun acc d =>
    if d ≠ 0 ∧ a % d = 0 ∧ b % d = 0 then d else acc) 0
  by_cases hg : Nat.gcd a b = 0
  · have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp hg).1
    have hb0 : b = 0 := (Nat.gcd_eq_zero_iff.mp hg).2
    subst ha0 hb0
    rcases hr with h | ⟨h0, hd, _⟩
    · exact h.trans hg.symm
    · exact (h0 (Nat.eq_zero_of_zero_dvd hd)).elim
  · have hgle : Nat.gcd a b ≤ max a b := by
      by_cases ha : a = 0
      · subst ha; simp [Nat.gcd_zero_left]
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.gcd_dvd_left a b)).trans (le_max_left a b)
    have h1 : Nat.gcd a b ≤ r := hmax _ (by omega) hg (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    rcases hr with h0 | ⟨_, hda, hdb⟩
    · omega
    · have h2 : r ≤ Nat.gcd a b := Nat.le_of_dvd (Nat.pos_of_ne_zero hg) (Nat.dvd_gcd hda hdb)
      omega

/-! ## Part B: Computable combinatorics and `acFun` -/

def incLists (m r : ℕ) : List (List ℕ) :=
  (List.range m).sublists'.filter (fun l => decide (l.length = r))

def insAt (i n : ℕ) (p : List ℕ) : List ℕ :=
  p.take i ++ n :: p.drop i

def permsSign : ℕ → List (List ℕ × SInt)
  | 0 => [([], sintOne)]
  | n + 1 => (permsSign n).flatMap fun ps =>
      (List.range (n + 1)).map fun i =>
        (insAt i n ps.1, sintMul ps.2 (if (n - i) % 2 = 0 then sintOne else sintNegOne))

def detSub (M : List (List SInt)) (I J : List ℕ) : SInt :=
  (permsSign I.length).foldl (fun acc ps =>
    sintAdd acc (sintMul ps.2 ((List.range I.length).foldl (fun pr k =>
      sintMul pr ((M.getD (I.getD (ps.1.getD k 0) 0) []).getD (J.getD k 0) sintZero)) sintOne)))
    sintZero

def anyBool {α : Type*} (l : List α) (p : α → Bool) : Bool :=
  l.foldl (fun acc x => acc || p x) false

def allBool {α : Type*} (l : List α) (p : α → Bool) : Bool :=
  l.foldl (fun acc x => acc && p x) true

def memNat (x : ℕ) (l : List ℕ) : Bool :=
  anyBool l (fun y => decide (x = y))

def maxRankList (M : List (List SInt)) (a b : ℕ) : ℕ :=
  (List.range (min a b + 1)).foldl (fun acc r =>
    if anyBool (incLists a r) (fun I =>
         anyBool (incLists b r) (fun J => decide ((detSub M I J).2 ≠ 0)))
    then r else acc) 0

def minorsGcdList (M : List (List SInt)) (a b r : ℕ) : ℕ :=
  (incLists a r).foldl (fun g I =>
    (incLists b r).foldl (fun g' J => gcdNat g' (detSub M I J).2) g) 0

def KqList (n : ℕ) (l : List (List ℕ)) (q : ℕ) : List (List ℕ) :=
  (List.range n).sublists'.filter (fun σ =>
    decide (σ.length = q + 1) &&
    anyBool l (fun s => allBool σ (fun v => memNat v s)))

def bdryEntry (σ τ : List ℕ) : SInt :=
  (List.range σ.length).foldl (fun acc j =>
    if decide (σ.take j ++ σ.drop (j + 1) = τ)
    then sintAdd acc (if j % 2 = 0 then sintOne else sintNegOne)
    else acc) sintZero

def Dmat (n : ℕ) (l : List (List ℕ)) (q : ℕ) : List (List SInt) :=
  match q with
  | 0 => [(KqList n l 0).map (fun _ => sintOne)]
  | q' + 1 => (KqList n l q').map fun τ =>
      (KqList n l (q' + 1)).map fun σ => bdryEntry σ τ

def acFun (p : Bool × TriangulationCode) : Bool :=
  let isRat := p.1
  let n := p.2.1
  let l := p.2.2
  let ms := (List.range (n + 1)).map fun q => (KqList n l q).length
  let ranks := (List.range (n + 1)).map fun q =>
    let a := if q = 0 then 1 else ms.getD (q - 1) 0
    maxRankList (Dmat n l q) a (ms.getD q 0)
  let ok_m0 := decide (0 < ms.getD 0 0)
  let ok_r0 := decide (ranks.getD 0 0 = 1)
  let ok_exact := allBool (List.range n) fun q =>
    decide (ranks.getD (q + 1) 0 + ranks.getD q 0 = ms.getD q 0)
  let ok_int := isRat || allBool (List.range n) fun k =>
    let r := ranks.getD (k + 1) 0
    decide (r = 0) || decide (minorsGcdList (Dmat n l (k + 1)) (ms.getD k 0) (ms.getD (k + 1) 0) r = 1)
  ok_m0 && ok_r0 && ok_exact && ok_int

/-! ## Part C: `Primrec acFun` -/

lemma primrec_xor : Primrec₂ xor :=
  (Primrec.to₂ (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
    (Primrec.const false) (Primrec.const true))).of_eq fun a b => by
    cases a <;> cases b <;> rfl

lemma primrec_decide {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun a => decide (p a)) :=
  (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : p a <;> simp [h]

lemma primrec_anyBool {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool} (hl : Primrec l) (hp : Primrec p) :
    Primrec (fun a => anyBool (l a) (fun b => p (a, b))) :=
  Primrec.list_foldl hl (Primrec.const false)
    (Primrec.to₂ (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))))

lemma primrec_allBool {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool} (hl : Primrec l) (hp : Primrec p) :
    Primrec (fun a => allBool (l a) (fun b => p (a, b))) :=
  Primrec.list_foldl hl (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))))

lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool} (hl : Primrec l) (hp : Primrec p) :
    Primrec (fun a => (l a).filter (fun b => p (a, b))) := by
  have h : Primrec (fun a => (l a).foldr (fun b acc => if p (a, b) then b :: acc else acc) []) :=
    Primrec.list_foldr hl (Primrec.const [])
      (Primrec.to₂ (Primrec.ite
        (Primrec.eq.comp (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.const true))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))
  exact h.of_eq fun a => by
    induction l a with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldr_cons, List.filter_cons, ih]

lemma primrec_sintAdd : Primrec₂ sintAdd := by
  have h1 : PrimrecPred (fun p : SInt × SInt => p.1.1 = p.2.1) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h2 : PrimrecPred (fun p : SInt × SInt => p.2.2 ≤ p.1.2) :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite h1
    ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (Primrec.ite h2
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))))

lemma primrec_sintMul : Primrec₂ sintMul :=
  (primrec_xor.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma primrec_gcdNat : Primrec₂ gcdNat := by
  have hd : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have ha : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hpred : PrimrecPred (fun p : (ℕ × ℕ) × ℕ × ℕ =>
      p.2.2 ≠ 0 ∧ p.1.1 % p.2.2 = 0 ∧ p.1.2 % p.2.2 = 0) :=
    ((Primrec.eq.comp hd (Primrec.const 0)).not).and
      ((Primrec.eq.comp (Primrec.nat_mod.comp ha hd) (Primrec.const 0)).and
       (Primrec.eq.comp (Primrec.nat_mod.comp hb hd) (Primrec.const 0)))
  have hstep : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ =>
      if p.2.2 ≠ 0 ∧ p.1.1 % p.2.2 = 0 ∧ p.1.2 % p.2.2 = 0 then p.2.2 else p.2.1) :=
    Primrec.ite hpred hd hacc
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.nat_max))
    (Primrec.const 0) (Primrec.to₂ hstep)).of_eq fun p => rfl

lemma primrec_incLists : Primrec₂ incLists := by
  change Primrec (fun p : ℕ × ℕ => incLists p.1 p.2)
  have hl : Primrec (fun p : ℕ × ℕ => (List.range p.1).sublists') :=
    OMA.R_opg_which_homology_3_spheres_bound_homology_4_balls_R1.sublists_computable.comp
      (Primrec.list_range.comp Primrec.fst)
  have hp : Primrec (fun q : (ℕ × ℕ) × List ℕ => decide (q.2.length = q.1.2)) :=
    primrec_decide (Primrec.eq.comp
      (Primrec.list_length.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact primrec_list_filter hl hp

lemma primrec_insAt : Primrec (fun p : (ℕ × ℕ) × List ℕ => insAt p.1.1 p.1.2 p.2) :=
  Primrec.list_append.comp
    (Primrec.list_take.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_drop.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

lemma primrec_permsSign : Primrec permsSign := by
  have hstep : Primrec₂ (fun (n : ℕ) (prev : List (List ℕ × SInt)) =>
      prev.flatMap fun ps =>
        (List.range (n + 1)).map fun i =>
          (insAt i n ps.1, sintMul ps.2 (if (n - i) % 2 = 0 then sintOne else sintNegOne))) := by
    have hn : Primrec (fun q : ((ℕ × List (List ℕ × SInt)) × (List ℕ × SInt)) × ℕ => q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hps : Primrec (fun q : ((ℕ × List (List ℕ × SInt)) × (List ℕ × SInt)) × ℕ => q.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hi : Primrec (fun q : ((ℕ × List (List ℕ × SInt)) × (List ℕ × SInt)) × ℕ => q.2) :=
      Primrec.snd
    have hins : Primrec (fun q : ((ℕ × List (List ℕ × SInt)) × (List ℕ × SInt)) × ℕ =>
        insAt q.2 q.1.1.1 q.1.2.1) :=
      primrec_insAt.comp ((hi.pair hn).pair (Primrec.fst.comp hps))
    have hsgn : Primrec (fun q : ((ℕ × List (List ℕ × SInt)) × (List ℕ × SInt)) × ℕ =>
        if (q.1.1.1 - q.2) % 2 = 0 then sintOne else sintNegOne) :=
      Primrec.ite
        (Primrec.eq.comp
          (Primrec.nat_mod.comp (Primrec.nat_sub.comp hn hi) (Primrec.const 2)) (Primrec.const 0))
        (Primrec.const sintOne) (Primrec.const sintNegOne)
    have hpair : Primrec (fun q : ((ℕ × List (List ℕ × SInt)) × (List ℕ × SInt)) × ℕ =>
        (insAt q.2 q.1.1.1 q.1.2.1, sintMul q.1.2.2 (if (q.1.1.1 - q.2) % 2 = 0 then sintOne else sintNegOne))) :=
      hins.pair (primrec_sintMul.comp (Primrec.snd.comp hps) hsgn)
    have hinner : Primrec (fun q : (ℕ × List (List ℕ × SInt)) × (List ℕ × SInt) =>
        (List.range (q.1.1 + 1)).map fun i =>
          (insAt i q.1.1 q.2.1, sintMul q.2.2 (if (q.1.1 - i) % 2 = 0 then sintOne else sintNegOne))) :=
      Primrec.list_map
        (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.to₂ hpair)
    exact Primrec.to₂ (Primrec.list_flatMap (Primrec.snd : Primrec (fun p : ℕ × List (List ℕ × SInt) => p.2))
      (Primrec.to₂ hinner))
  exact (Primrec.nat_rec₁ [([], sintOne)] hstep).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [permsSign, ih]

lemma primrec_detSub : Primrec (fun p : (List (List SInt) × List ℕ) × List ℕ =>
    detSub p.1.1 p.1.2 p.2) := by
  have hM : Primrec (fun q : ((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt) =>
      q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hI : Primrec (fun q : ((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt) =>
      q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hJ : Primrec (fun q : ((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt) =>
      q.1.2) := Primrec.snd.comp Primrec.fst
  have hprod : Primrec (fun q : ((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt) =>
      (List.range q.1.1.2.length).foldl (fun pr k =>
        sintMul pr ((q.1.1.1.getD (q.1.1.2.getD (q.2.2.1.getD k 0) 0) []).getD
          (q.1.2.getD k 0) sintZero)) sintOne) := by
    have hpr : Primrec (fun r : (((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt)) × SInt × ℕ =>
        r.2.1) := Primrec.fst.comp Primrec.snd
    have hk : Primrec (fun r : (((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt)) × SInt × ℕ =>
        r.2.2) := Primrec.snd.comp Primrec.snd
    have hrowIdx : Primrec (fun r : (((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt)) × SInt × ℕ =>
        r.1.1.1.2.getD (r.1.2.2.1.getD r.2.2 0) 0) :=
      (Primrec.list_getD 0).comp (hI.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) hk)
    have hcolIdx : Primrec (fun r : (((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt)) × SInt × ℕ =>
        r.1.1.2.getD r.2.2 0) :=
      (Primrec.list_getD 0).comp (hJ.comp Primrec.fst) hk
    have hrow : Primrec (fun r : (((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt)) × SInt × ℕ =>
        r.1.1.1.1.getD (r.1.1.1.2.getD (r.1.2.2.1.getD r.2.2 0) 0) []) :=
      (Primrec.list_getD []).comp (hM.comp Primrec.fst) hrowIdx
    have hentry : Primrec (fun r : (((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt)) × SInt × ℕ =>
        (r.1.1.1.1.getD (r.1.1.1.2.getD (r.1.2.2.1.getD r.2.2 0) 0) []).getD
          (r.1.1.2.getD r.2.2 0) sintZero) :=
      (Primrec.list_getD sintZero).comp hrow hcolIdx
    have hstep_p : Primrec (fun r : (((List (List SInt) × List ℕ) × List ℕ) × SInt × (List ℕ × SInt)) × SInt × ℕ =>
        sintMul r.2.1 ((r.1.1.1.1.getD (r.1.1.1.2.getD (r.1.2.2.1.getD r.2.2 0) 0) []).getD
          (r.1.1.2.getD r.2.2 0) sintZero)) :=
      primrec_sintMul.comp hpr hentry
    exact Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp hI))
      (Primrec.const sintOne) (Primrec.to₂ hstep_p)
  unfold detSub
  exact Primrec.list_foldl
    (primrec_permsSign.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.const sintZero)
    (Primrec.to₂ (primrec_sintAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_sintMul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hprod)))

lemma primrec_comp1 {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : β → γ} (hg : Primrec g) {f : α → β} (hf : Primrec f) :
    Primrec (fun x => g (f x)) := hg.comp hf

lemma primrec_comp2 {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    {g : β → γ → δ} (hg : Primrec₂ g) {f1 : α → β} {f2 : α → γ}
    (h1 : Primrec f1) (h2 : Primrec f2) :
    Primrec (fun x => g (f1 x) (f2 x)) := hg.comp h1 h2

lemma primrec_comp3 {α β γ δ ε : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] [Primcodable ε]
    {g : β → γ → δ → ε} (hg : Primrec (fun p : (β × γ) × δ => g p.1.1 p.1.2 p.2))
    {f1 : α → β} {f2 : α → γ} {f3 : α → δ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) :
    Primrec (fun x => g (f1 x) (f2 x) (f3 x)) :=
  hg.comp ((h1.pair h2).pair h3)

lemma primrec_comp4 {α β γ δ ε ζ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] [Primcodable ε] [Primcodable ζ]
    {g : β → γ → δ → ε → ζ} (hg : Primrec (fun p : ((β × γ) × δ) × ε => g p.1.1.1 p.1.1.2 p.1.2 p.2))
    {f1 : α → β} {f2 : α → γ} {f3 : α → δ} {f4 : α → ε}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) :
    Primrec (fun x => g (f1 x) (f2 x) (f3 x) (f4 x)) :=
  hg.comp (((h1.pair h2).pair h3).pair h4)

lemma primrec_hasMinorRow : Primrec (fun p : (List (List SInt) × ℕ × ℕ) × List ℕ =>
    anyBool (incLists p.1.2.1 p.1.2.2) (fun J => decide ((detSub p.1.1 p.2 J).2 ≠ 0))) :=
  primrec_anyBool
    (primrec_comp2 primrec_incLists (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (primrec_decide ((Primrec.eq.comp (Primrec.snd.comp (primrec_comp3 primrec_detSub
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const 0)).not))

lemma primrec_hasMinor : Primrec (fun p : (List (List SInt) × ℕ) × ℕ × ℕ =>
    anyBool (incLists p.1.2 p.2.2) (fun I =>
      anyBool (incLists p.2.1 p.2.2) (fun J => decide ((detSub p.1.1 I J).2 ≠ 0)))) :=
  primrec_anyBool
    (primrec_comp2 primrec_incLists (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (primrec_hasMinorRow.comp
      (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
         (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair Primrec.snd))

lemma primrec_maxRankList : Primrec (fun p : (List (List SInt) × ℕ) × ℕ =>
    maxRankList p.1.1 p.1.2 p.2) := by
  have hproj : Primrec (fun q : ((List (List SInt) × ℕ) × ℕ) × ℕ × ℕ =>
      ((q.1.1.1, q.1.1.2), (q.1.2, q.2.2))) :=
    ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
     ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))
  have hhas := primrec_hasMinor.comp hproj
  have hstep := Primrec.ite (Primrec.eq.comp hhas (Primrec.const true))
    (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_min.comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd)))
    (Primrec.const 0) (Primrec.to₂ hstep)).of_eq fun p => by
    unfold maxRankList; simp

lemma primrec_minorsGcdRow : Primrec (fun p : (List (List SInt) × ℕ × ℕ) × ℕ × List ℕ =>
    (incLists p.1.2.1 p.1.2.2).foldl (fun g' J => gcdNat g' (detSub p.1.1 p.2.2 J).2) p.2.1) :=
  Primrec.list_foldl
    (primrec_comp2 primrec_incLists (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.fst.comp Primrec.snd)
    (Primrec.to₂ (primrec_comp2 primrec_gcdNat (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (primrec_comp3 primrec_detSub
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))))

lemma primrec_minorsGcdList : Primrec (fun p : ((List (List SInt) × ℕ) × ℕ) × ℕ =>
    minorsGcdList p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  (Primrec.list_foldl
    (primrec_comp2 primrec_incLists (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    (Primrec.const 0)
    (Primrec.to₂ (primrec_minorsGcdRow.comp
      (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))).pair
       Primrec.snd)))).of_eq fun _ => rfl

lemma primrec_KqList : Primrec (fun p : (ℕ × List (List ℕ)) × ℕ => KqList p.1.1 p.1.2 p.2) := by
  have hl : Primrec (fun p : (ℕ × List (List ℕ)) × ℕ => (List.range p.1.1).sublists') :=
    OMA.R_opg_which_homology_3_spheres_bound_homology_4_balls_R1.sublists_computable.comp
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
  have hmem : Primrec (fun q : List ℕ × ℕ => memNat q.2 q.1) :=
    primrec_anyBool Primrec.fst
      (primrec_decide (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hall : Primrec (fun q : List (List ℕ) × List ℕ =>
      anyBool q.1 (fun s => allBool q.2 (fun v => memNat v s))) :=
    primrec_anyBool Primrec.fst
      (primrec_allBool (Primrec.snd.comp Primrec.fst)
        (hmem.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  have hp : Primrec (fun q : ((ℕ × List (List ℕ)) × ℕ) × List ℕ =>
      decide (q.2.length = q.1.2 + 1) &&
      anyBool q.1.1.2 (fun s => allBool q.2 (fun v => memNat v s))) :=
    Primrec.and.comp
      (primrec_decide (Primrec.eq.comp
        (Primrec.list_length.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))
      (hall.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
  exact primrec_list_filter hl hp

lemma primrec_bdryEntry : Primrec₂ bdryEntry := by
  have hσ : Primrec (fun q : (List ℕ × List ℕ) × SInt × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
  have hτ : Primrec (fun q : (List ℕ × List ℕ) × SInt × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun q : (List ℕ × List ℕ) × SInt × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : (List ℕ × List ℕ) × SInt × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have herase := Primrec.list_append.comp (Primrec.list_take.comp hj hσ)
    (Primrec.list_drop.comp (Primrec.succ.comp hj) hσ)
  have hsgn := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hj (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const sintOne) (Primrec.const sintNegOne)
  have hstep : Primrec (fun q : (List ℕ × List ℕ) × SInt × ℕ =>
      if (q.1.1.take q.2.2 ++ q.1.1.drop (q.2.2 + 1)) = q.1.2
      then sintAdd q.2.1 (if q.2.2 % 2 = 0 then sintOne else sintNegOne) else q.2.1) :=
    Primrec.ite (Primrec.eq.comp herase hτ) (primrec_sintAdd.comp hacc hsgn) hacc
  exact (Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.const sintZero) (Primrec.to₂ hstep)).of_eq fun p => by
    unfold bdryEntry; simp

lemma primrec_DmatRow : Primrec (fun p : (ℕ × List (List ℕ)) × ℕ × List ℕ =>
    (KqList p.1.1 p.1.2 p.2.1).map fun σ => bdryEntry σ p.2.2) := by
  let α := (ℕ × List (List ℕ)) × ℕ × List ℕ
  have hlist : Primrec (fun p : α => KqList p.1.1 p.1.2 p.2.1) :=
    primrec_KqList.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  have hfn : Primrec (fun q : α × List ℕ => bdryEntry q.2 q.1.2.2) :=
    primrec_bdryEntry.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.list_map hlist (Primrec.to₂ hfn)

lemma primrec_Dmat : Primrec (fun p : (ℕ × List (List ℕ)) × ℕ => Dmat p.1.1 p.1.2 p.2) := by
  have h0 : Primrec (fun p : ℕ × List (List ℕ) => [(KqList p.1 p.2 0).map (fun _ => sintOne)]) :=
    Primrec.list_cons.comp
      (Primrec.list_map (primrec_KqList.comp (Primrec.id.pair (Primrec.const 0)))
        (Primrec.to₂ (Primrec.const sintOne)))
      (Primrec.const [])
  have hsucc_body : Primrec (fun p : (ℕ × List (List ℕ)) × ℕ =>
      (KqList p.1.1 p.1.2 p.2).map fun τ =>
        (KqList p.1.1 p.1.2 (p.2 + 1)).map fun σ => bdryEntry σ τ) := by
    let α := (ℕ × List (List ℕ)) × ℕ
    have hlist : Primrec (fun p : α => KqList p.1.1 p.1.2 p.2) :=
      primrec_KqList.comp (Primrec.fst.pair Primrec.snd)
    have hfn : Primrec (fun q : α × List ℕ =>
        (KqList q.1.1.1 q.1.1.2 (q.1.2 + 1)).map fun σ => bdryEntry σ q.2) :=
      primrec_DmatRow.comp
        ((Primrec.fst.comp Primrec.fst).pair
          ((Primrec.succ.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
    exact Primrec.list_map hlist (Primrec.to₂ hfn)
  have hs : Primrec₂ (fun (p : (ℕ × List (List ℕ)) × ℕ) (q' : ℕ) =>
      (KqList p.1.1 p.1.2 q').map fun τ =>
        (KqList p.1.1 p.1.2 (q' + 1)).map fun σ => bdryEntry σ τ) :=
    Primrec.to₂ (hsucc_body.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  exact (Primrec.nat_casesOn Primrec.snd (h0.comp Primrec.fst) hs).of_eq fun p => by
    rcases p with ⟨⟨n, l⟩, q⟩; cases q <;> rfl

lemma primrec_acFun : Primrec acFun := by
  have hn : Primrec (fun p : Bool × TriangulationCode => p.2.1) := Primrec.fst.comp Primrec.snd
  have hms : Primrec (fun p : Bool × TriangulationCode =>
      (List.range (p.2.1 + 1)).map fun q => (KqList p.2.1 p.2.2 q).length) := by
    have hf : Primrec (fun q : (Bool × TriangulationCode) × ℕ => (KqList q.1.2.1 q.1.2.2 q.2).length) :=
      Primrec.list_length.comp (primrec_KqList.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
    exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hn)) (Primrec.to₂ hf)
  have hranks : Primrec (fun p : Bool × TriangulationCode =>
      let ms := (List.range (p.2.1 + 1)).map fun q => (KqList p.2.1 p.2.2 q).length
      (List.range (p.2.1 + 1)).map fun q =>
        maxRankList (Dmat p.2.1 p.2.2 q) (if q = 0 then 1 else ms.getD (q - 1) 0) (ms.getD q 0)) := by
    have hD : Primrec (fun q : (Bool × TriangulationCode) × ℕ => Dmat q.1.2.1 q.1.2.2 q.2) :=
      primrec_Dmat.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
    have ha : Primrec (fun q : (Bool × TriangulationCode) × ℕ =>
        if q.2 = 0 then 1 else ((List.range (q.1.2.1 + 1)).map fun r => (KqList q.1.2.1 q.1.2.2 r).length).getD (q.2 - 1) 0) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
        (Primrec.const 1)
        ((Primrec.list_getD 0).comp (hms.comp Primrec.fst) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
    have hb : Primrec (fun q : (Bool × TriangulationCode) × ℕ =>
        ((List.range (q.1.2.1 + 1)).map fun r => (KqList q.1.2.1 q.1.2.2 r).length).getD q.2 0) :=
      (Primrec.list_getD 0).comp (hms.comp Primrec.fst) Primrec.snd
    have hf : Primrec (fun q : (Bool × TriangulationCode) × ℕ =>
        maxRankList (Dmat q.1.2.1 q.1.2.2 q.2)
          (if q.2 = 0 then 1 else ((List.range (q.1.2.1 + 1)).map fun r => (KqList q.1.2.1 q.1.2.2 r).length).getD (q.2 - 1) 0)
          (((List.range (q.1.2.1 + 1)).map fun r => (KqList q.1.2.1 q.1.2.2 r).length).getD q.2 0)) :=
      primrec_comp3 primrec_maxRankList hD ha hb
    exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hn)) (Primrec.to₂ hf)
  have hok_m0 : Primrec (fun p : Bool × TriangulationCode =>
      decide (0 < ((List.range (p.2.1 + 1)).map fun q => (KqList p.2.1 p.2.2 q).length).getD 0 0)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0)
      ((Primrec.list_getD 0).comp hms (Primrec.const 0)))
  have hok_r0 : Primrec (fun p : Bool × TriangulationCode =>
      let ms := (List.range (p.2.1 + 1)).map fun q => (KqList p.2.1 p.2.2 q).length
      decide (((List.range (p.2.1 + 1)).map fun q =>
        maxRankList (Dmat p.2.1 p.2.2 q) (if q = 0 then 1 else ms.getD (q - 1) 0) (ms.getD q 0)).getD 0 0 = 1)) :=
    primrec_decide (Primrec.eq.comp
      ((Primrec.list_getD 0).comp hranks (Primrec.const 0)) (Primrec.const 1))
  have hok_exact : Primrec (fun p : Bool × TriangulationCode =>
      let ms := (List.range (p.2.1 + 1)).map fun q => (KqList p.2.1 p.2.2 q).length
      let ranks := (List.range (p.2.1 + 1)).map fun q =>
        maxRankList (Dmat p.2.1 p.2.2 q) (if q = 0 then 1 else ms.getD (q - 1) 0) (ms.getD q 0)
      allBool (List.range p.2.1) fun q =>
        decide (ranks.getD (q + 1) 0 + ranks.getD q 0 = ms.getD q 0)) :=
    primrec_allBool (Primrec.list_range.comp hn)
      (primrec_decide (Primrec.eq.comp
        (Primrec.nat_add.comp
          ((Primrec.list_getD 0).comp (hranks.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
          ((Primrec.list_getD 0).comp (hranks.comp Primrec.fst) Primrec.snd))
        ((Primrec.list_getD 0).comp (hms.comp Primrec.fst) Primrec.snd)))
  have hok_int : Primrec (fun p : Bool × TriangulationCode =>
      let ms := (List.range (p.2.1 + 1)).map fun q => (KqList p.2.1 p.2.2 q).length
      let ranks := (List.range (p.2.1 + 1)).map fun q =>
        maxRankList (Dmat p.2.1 p.2.2 q) (if q = 0 then 1 else ms.getD (q - 1) 0) (ms.getD q 0)
      p.1 || allBool (List.range p.2.1) fun k =>
        let r := ranks.getD (k + 1) 0
        decide (r = 0) || decide (minorsGcdList (Dmat p.2.1 p.2.2 (k + 1)) (ms.getD k 0) (ms.getD (k + 1) 0) r = 1)) := by
    refine Primrec.or.comp Primrec.fst ?_
    have hq1 : Primrec (fun q : (Bool × TriangulationCode) × ℕ => q.1) := Primrec.fst
    have hq2 : Primrec (fun q : (Bool × TriangulationCode) × ℕ => q.2) := Primrec.snd
    have hr := (Primrec.list_getD 0).comp (hranks.comp hq1) (Primrec.succ.comp hq2)
    have hD := primrec_Dmat.comp ((Primrec.snd.comp hq1).pair (Primrec.succ.comp hq2))
    have ha := (Primrec.list_getD 0).comp (hms.comp hq1) hq2
    have hb := (Primrec.list_getD 0).comp (hms.comp hq1) (Primrec.succ.comp hq2)
    have hf : Primrec (fun q : (Bool × TriangulationCode) × ℕ =>
        let ms := (List.range (q.1.2.1 + 1)).map fun r => (KqList q.1.2.1 q.1.2.2 r).length
        let ranks := (List.range (q.1.2.1 + 1)).map fun r =>
          maxRankList (Dmat q.1.2.1 q.1.2.2 r) (if r = 0 then 1 else ms.getD (r - 1) 0) (ms.getD r 0)
        let r := ranks.getD (q.2 + 1) 0
        decide (r = 0) || decide (minorsGcdList (Dmat q.1.2.1 q.1.2.2 (q.2 + 1)) (ms.getD q.2 0) (ms.getD (q.2 + 1) 0) r = 1)) :=
      Primrec.or.comp
        (primrec_decide (Primrec.eq.comp hr (Primrec.const 0)))
        (primrec_decide (Primrec.eq.comp
          (primrec_comp4 primrec_minorsGcdList hD ha hb hr) (Primrec.const 1)))
    exact primrec_allBool (Primrec.list_range.comp hn) hf
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp hok_m0 hok_r0) hok_exact) hok_int

/-! ## Part D: Minor-GCD exactness theorems over `ℚ` and `ℤ` -/

/-- Matrix rank over `ℚ` equals the largest `r` with a nonzero `r × r` minor. -/
lemma finrank_eq_max_minor {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) :
    let MQ : Matrix (Fin a) (Fin b) ℚ := M.map (Int.cast : ℤ → ℚ)
    let r := Module.finrank ℚ (LinearMap.range MQ.mulVecLin)
    (∀ k (I : Fin k ↪o Fin a) (J : Fin k ↪o Fin b), (M.submatrix I J).det ≠ 0 → k ≤ r) ∧
    (∃ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b), (M.submatrix I J).det ≠ 0) := by
  intro MQ r
  classical
  have hdet_cast : ∀ {k} (I : Fin k → Fin a) (J : Fin k → Fin b),
      (MQ.submatrix I J).det = ((M.submatrix I J).det : ℚ) := fun I J => by
    change ((Int.castRingHom ℚ).mapMatrix (M.submatrix I J)).det = (Int.castRingHom ℚ) (M.submatrix I J).det
    exact (RingHom.map_det (Int.castRingHom ℚ) (M.submatrix I J)).symm
  constructor
  · intro k I J hdet
    have hdetQ : (MQ.submatrix I J).det ≠ 0 := by
      rw [hdet_cast]; exact Int.cast_ne_zero.mpr hdet
    have hind : LinearIndependent ℚ (fun j : Fin k => (⟨fun i => MQ i (J j),
        ⟨Pi.single (J j) 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩ : LinearMap.range MQ.mulVecLin)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : (MQ.submatrix I J).mulVec c = 0 := by
        ext t
        have := congrFun (congrArg Subtype.val hc) (I t)
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      have h0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetQ hmul
      exact fun j => congrFun h0 j
    exact (hind.fintype_card_le_finrank).trans_eq' (Fintype.card_fin k)
  · -- Pick `r` linearly independent columns forming a basis of `range MQ.mulVecLin`
    have hspan : Submodule.span ℚ (Set.range fun j : Fin b => fun i : Fin a => MQ i j) =
        LinearMap.range MQ.mulVecLin := by
      ext v; constructor
      · intro hv
        refine Submodule.span_induction (fun _ ⟨j, hj⟩ => ⟨Pi.single j 1, by
            rw [← hj]; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩)
          ⟨0, by simp⟩ (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
          (fun c _ _ h => Submodule.smul_mem _ c h) hv
      · rintro ⟨w, rfl⟩
        have heq : MQ.mulVecLin w = ∑ j : Fin b, w j • (fun i => MQ i j) := by
          ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [heq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨sJ, hsJ_sub, hspanJ, hliJ⟩ := exists_linearIndependent ℚ (Set.range fun j : Fin b => fun i : Fin a => MQ i j)
    have : Finite sJ := (Set.Finite.subset (Set.finite_range _) hsJ_sub).to_subtype
    let _ := Fintype.ofFinite sJ
    have hcardJ : sJ.toFinset.card = r := by
      have hfin := finrank_span_eq_card (R := ℚ) hliJ
      have heq_sp : Submodule.span ℚ (Set.range ((↑) : sJ → Fin a → ℚ)) = LinearMap.range MQ.mulVecLin := by
        simpa [Subtype.range_coe, hspanJ] using hspan
      rw [heq_sp] at hfin
      have : Fintype.card sJ = sJ.toFinset.card := Set.toFinset_card sJ |>.symm
      rw [← this]; exact hfin.symm
    let bcol := fun j : Fin b => fun i : Fin a => MQ i j
    choose idxJ hidxJ using fun x : sJ => hsJ_sub x.2
    have hinj_idxJ : Function.Injective idxJ := fun x y h =>
      Subtype.ext (by rw [← hidxJ x, ← hidxJ y, h])
    let finsetJ : Finset (Fin b) := Finset.univ.image idxJ
    have hcard_fJ : finsetJ.card = r := by
      rw [Finset.card_image_of_injective _ hinj_idxJ, Finset.card_univ,
        ← Set.toFinset_card, hcardJ]
    let J : Fin r ↪o Fin b := finsetJ.orderEmbOfFin hcard_fJ
    have hli_cols : LinearIndependent ℚ (fun k : Fin r => fun i : Fin a => MQ i (J k)) := by
      have hJmem : ∀ k : Fin r, J k ∈ finsetJ := fun k => Finset.orderEmbOfFin_mem _ _ k
      choose preJ hpreJ using fun k : Fin r => Finset.mem_image.mp (hJmem k)
      have hinj_pre : Function.Injective preJ := fun k₁ k₂ h => J.injective (by
        rw [← (hpreJ k₁).2, ← (hpreJ k₂).2, h])
      have hcomp : (fun k : Fin r => fun i : Fin a => MQ i (J k)) = (fun x : sJ => x.1) ∘ preJ := by
        funext k; change (fun j i => MQ i j) (J k) = (preJ k).1
        rw [← (hpreJ k).2, hidxJ (preJ k)]
      rw [hcomp]
      exact hliJ.comp preJ hinj_pre
    -- Now the `a` rows of `N := MQ.submatrix id J` span `⊤ : Submodule ℚ (Fin r → ℚ)`!
    let N : Matrix (Fin a) (Fin r) ℚ := MQ.submatrix id J
    have hN_inj : Function.Injective N.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hcomb : ∑ k : Fin r, v k • (fun i : Fin a => MQ i (J k)) = 0 := by
        ext i
        have := congrFun hv i
        simpa [N, Matrix.mulVec, dotProduct, mul_comm] using this
      exact funext (Fintype.linearIndependent_iff.mp hli_cols v hcomb)
    have hN_rank : Module.finrank ℚ (LinearMap.range N.mulVecLin) = r := by
      rw [LinearMap.finrank_range_of_inj hN_inj, Module.finrank_fin_fun]
    have hrows_span : Submodule.span ℚ (Set.range fun i : Fin a => N i) = ⊤ := by
      by_contra hne
      have hlt : Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin a => N i)) < r := by
        have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        simpa [Module.finrank_fin_fun] using this
      let NT : Matrix (Fin r) (Fin a) ℚ := Nᵀ
      have hNT_range : LinearMap.range NT.mulVecLin = Submodule.span ℚ (Set.range fun i : Fin a => N i) := by
        ext v; constructor
        · rintro ⟨w, rfl⟩
          have heq : NT.mulVecLin w = ∑ i : Fin a, w i • N i := by
            ext k
            simp only [NT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun x _ => mul_comm _ _
          rw [heq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · intro hv
          exact Submodule.span_induction (fun _ ⟨i, hi⟩ => ⟨Pi.single i 1, by
              rw [← hi]; ext k
              simp only [NT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                Pi.single_apply]
              simp⟩)
            ⟨0, by simp⟩ (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
            (fun c _ _ h => Submodule.smul_mem _ c h) hv
      have hNT_lt : Module.finrank ℚ (LinearMap.range NT.mulVecLin) < r := hNT_range ▸ hlt
      -- `finrank (ker Nᵀ.mulVecLin) + finrank (range Nᵀ.mulVecLin) = a` — wait: easier!
      -- Use dual: `LinearMap.range N.mulVecLin` has a nonzero linear functional vanishing on `span(rows)`!
      let W := Submodule.span ℚ (Set.range fun i : Fin a => N i)
      have hq_nt : Nontrivial ((Fin r → ℚ) ⧸ W) := by
        rw [Submodule.Quotient.nontrivial_iff]; exact hne
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : (Fin r → ℚ) ⧸ W)
      have hpos_q : 0 < Module.finrank ℚ ((Fin r → ℚ) ⧸ W) := Module.finrank_pos
      let bq := Module.finBasis ℚ ((Fin r → ℚ) ⧸ W)
      have hne_fin : Nonempty (Fin (Module.finrank ℚ ((Fin r → ℚ) ⧸ W))) := ⟨⟨0, hpos_q⟩⟩
      obtain ⟨i₀⟩ := hne_fin
      let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := (bq.coord i₀).comp W.mkQ
      have hφ_ne : φ ≠ 0 := fun h0 => by
        have := congrArg (fun f : (Fin r → ℚ) →ₗ[ℚ] ℚ => f (Quotient.out (bq i₀))) h0
        simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply] at this
        have hout : Submodule.Quotient.mk (Quotient.out (bq i₀)) = bq i₀ := Quotient.out_eq _
        rw [hout, bq.coord_apply, bq.repr_self, Finsupp.single_eq_same] at this
        norm_num at this
      let v : Fin r → ℚ := fun k => φ (Pi.single k 1)
      have hv_ne : v ≠ 0 := fun hv0 => hφ_ne (LinearMap.ext fun u => by
        have hu : u = ∑ k : Fin r, u k • Pi.single k (1 : ℚ) := by
          ext k; simp [Pi.single_apply]
        rw [hu, map_sum]
        exact Finset.sum_eq_zero fun k _ => by rw [map_smul, show φ (Pi.single k 1) = 0 from congrFun hv0 k, smul_zero])
      have hNv : N.mulVecLin v = 0 := by
        ext i
        have hNi : N i = ∑ k : Fin r, N i k • Pi.single k (1 : ℚ) := by
          ext k; simp [Pi.single_apply]
        have hφNi : φ (N i) = 0 := by
          simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
          rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨i, rfl⟩), map_zero]
        rw [hNi, map_sum] at hφNi
        simpa [Matrix.mulVec, dotProduct, v] using hφNi
      exact hv_ne (hN_inj (by rw [hNv, map_zero]))
    -- Pick `r` linearly independent rows of `N`!
    obtain ⟨sI, hsI_sub, hspanI, hliI⟩ := exists_linearIndependent ℚ (Set.range fun i : Fin a => N i)
    have : Finite sI := (Set.Finite.subset (Set.finite_range _) hsI_sub).to_subtype
    let _ := Fintype.ofFinite sI
    have hcardI : sI.toFinset.card = r := by
      have hfin := finrank_span_eq_card (R := ℚ) hliI
      have heq_sp : Submodule.span ℚ (Set.range ((↑) : sI → Fin r → ℚ)) = ⊤ := by
        simpa [Subtype.range_coe, hspanI] using hrows_span
      rw [heq_sp, finrank_top, Module.finrank_fin_fun] at hfin
      have : Fintype.card sI = sI.toFinset.card := Set.toFinset_card sI |>.symm
      rw [← this]; exact hfin.symm
    choose idxI hidxI using fun x : sI => hsI_sub x.2
    have hinj_idxI : Function.Injective idxI := fun x y h =>
      Subtype.ext (by rw [← hidxI x, ← hidxI y, h])
    let finsetI : Finset (Fin a) := Finset.univ.image idxI
    have hcard_fI : finsetI.card = r := by
      rw [Finset.card_image_of_injective _ hinj_idxI, Finset.card_univ,
        ← Set.toFinset_card, hcardI]
    let I : Fin r ↪o Fin a := finsetI.orderEmbOfFin hcard_fI
    have hli_rows : LinearIndependent ℚ (fun k : Fin r => (MQ.submatrix I J) k) := by
      have hImem : ∀ k : Fin r, I k ∈ finsetI := fun k => Finset.orderEmbOfFin_mem _ _ k
      choose preI hpreI using fun k : Fin r => Finset.mem_image.mp (hImem k)
      have hinj_pre : Function.Injective preI := fun k₁ k₂ h => I.injective (by
        rw [← (hpreI k₁).2, ← (hpreI k₂).2, h])
      have hcomp : (fun k : Fin r => (MQ.submatrix I J) k) = (fun x : sI => x.1) ∘ preI := by
        funext k; change N (I k) = (preI k).1
        rw [← (hpreI k).2]; exact hidxI (preI k)
      rw [hcomp]; exact hliI.comp preI hinj_pre
    have hdetQ_ne : (MQ.submatrix I J).det ≠ 0 := by
      have hdetT : ((MQ.submatrix I J)ᵀ).det ≠ 0 := by
        intro h0
        obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hcomb : ∑ k : Fin r, c k • (MQ.submatrix I J) k = 0 := by
          ext j; have := congrFun hc0 j
          change ∑ k : Fin r, (MQ.submatrix I J) k j * c k = 0 at this
          rw [Finset.sum_apply, Pi.zero_apply]
          simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using this
        exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli_rows c hcomb))
      rwa [Matrix.det_transpose] at hdetT
    refine ⟨I, J, fun h0 => hdetQ_ne ?_⟩
    rw [hdet_cast, h0, Int.cast_zero]

/-- If `g` divides every `r × r` strictly-increasing minor of `D`, then `g` divides
every `r × r` arbitrary minor `det (D.submatrix f h)`. -/
lemma dvd_any_minor {a b r : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (g : ℤ)
    (hg : ∀ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b), g ∣ (D.submatrix I J).det)
    (f : Fin r → Fin a) (h : Fin r → Fin b) : g ∣ (D.submatrix f h).det := by
  by_cases hf : Function.Injective f
  · by_cases hh : Function.Injective h
    · let sI := Finset.univ.image f
      let sJ := Finset.univ.image h
      have hcI : sI.card = r := by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hcJ : sJ.card = r := by rw [Finset.card_image_of_injective _ hh, Finset.card_univ, Fintype.card_fin]
      let I : Fin r ↪o Fin a := sI.orderEmbOfFin hcI
      let J : Fin r ↪o Fin b := sJ.orderEmbOfFin hcJ
      have hf_mem : ∀ k : Fin r, ∃ t : Fin r, I t = f k := fun k => by
        have hm : f k ∈ sI := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        have hr : f k ∈ Set.range I := by rw [Finset.range_orderEmbOfFin]; exact hm
        exact hr
      have hh_mem : ∀ k : Fin r, ∃ t : Fin r, J t = h k := fun k => by
        have hm : h k ∈ sJ := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        have hr : h k ∈ Set.range J := by rw [Finset.range_orderEmbOfFin]; exact hm
        exact hr
      choose σf hσf using hf_mem
      choose σh hσh using hh_mem
      have hσf_inj : Function.Injective σf := fun x y hxy => hf (by rw [← hσf x, ← hσf y, hxy])
      have hσh_inj : Function.Injective σh := fun x y hxy => hh (by rw [← hσh x, ← hσh y, hxy])
      let pf : Equiv.Perm (Fin r) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσf_inj)
      let ph : Equiv.Perm (Fin r) := Equiv.ofBijective σh (Finite.injective_iff_bijective.mp hσh_inj)
      have heq : D.submatrix f h = ((D.submatrix I J).submatrix pf id).submatrix id ph := by
        ext i j; simp [Matrix.submatrix_apply, pf, ph, hσf, hσh]
      rw [heq, Matrix.det_permute', Matrix.det_permute]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hg I J) _) _
    · have : ∃ j₁ j₂ : Fin r, j₁ ≠ j₂ ∧ h j₁ = h j₂ := by
        by_contra hc; push Not at hc; exact hh fun j₁ j₂ he => by
          by_contra hne; exact hc j₁ j₂ hne he
      obtain ⟨j₁, j₂, hne, he⟩ := this
      have h0 : (D.submatrix f h).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun i => by dsimp [Matrix.submatrix_apply]; rw [he])
      rw [h0]; exact dvd_zero g
  · have : ∃ i₁ i₂ : Fin r, i₁ ≠ i₂ ∧ f i₁ = f i₂ := by
      by_contra hc; push Not at hc; exact hf fun i₁ i₂ he => by
        by_contra hne; exact hc i₁ i₂ hne he
    obtain ⟨i₁, i₂, hne, he⟩ := this
    have h0 : (D.submatrix f h).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j => by dsimp [Matrix.submatrix_apply]; rw [he])
    rw [h0]; exact dvd_zero g

/-- Multilinearity expansion of `det (A * B)`. -/
lemma det_mul_expand {r a : ℕ} (A : Matrix (Fin r) (Fin a) ℤ) (B : Matrix (Fin a) (Fin r) ℤ) :
    (A * B).det = ∑ f : Fin r → Fin a, (∏ i : Fin r, A i (f i)) * (B.submatrix f id).det := by
  have hrow : (A * B) = fun i => ∑ k : Fin a, A i k • B k := by
    ext i j; simp [Matrix.mul_apply]
  change (Matrix.detRowAlternating.toMultilinearMap) (A * B) = _
  rw [hrow, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- Cauchy–Binet divisibility: if `g` divides all `r × r` minors of `D`, then `g ∣ det (L * D * R)`. -/
lemma dvd_det_mul_mul {r a b : ℕ} (L : Matrix (Fin r) (Fin a) ℤ) (D : Matrix (Fin a) (Fin b) ℤ)
    (R : Matrix (Fin b) (Fin r) ℤ) (g : ℤ)
    (hg : ∀ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b), g ∣ (D.submatrix I J).det) :
    g ∣ (L * D * R).det := by
  rw [Matrix.mul_assoc, det_mul_expand L (D * R)]
  refine Finset.dvd_sum fun f _ => dvd_mul_of_dvd_right ?_ _
  have heq : (D * R).submatrix f id = (Rᵀ * (D.submatrix f id)ᵀ)ᵀ := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  rw [heq, Matrix.det_transpose, det_mul_expand Rᵀ (D.submatrix f id)ᵀ]
  refine Finset.dvd_sum fun h _ => dvd_mul_of_dvd_right ?_ _
  have heq2 : ((D.submatrix f id)ᵀ).submatrix h id = (D.submatrix f h)ᵀ := rfl
  rw [heq2, Matrix.det_transpose]
  exact dvd_any_minor D g hg f h

/-- Bézout linear combination over a list of integers. -/
lemma dvd_of_mem_span_list (l : List ℤ) :
    ((l.foldl (fun (g : ℕ) z => Nat.gcd g z.natAbs) 0 : ℕ) : ℤ) ∈ Ideal.span (l.toFinset : Set ℤ) := by
  have haux : ∀ (xs : List ℤ) (g : ℕ),
      (g : ℤ) ∈ Ideal.span (l.toFinset : Set ℤ) →
      (∀ z ∈ xs, z ∈ Ideal.span (l.toFinset : Set ℤ)) →
      ((xs.foldl (fun (g' : ℕ) z => Nat.gcd g' z.natAbs) g : ℕ) : ℤ) ∈ Ideal.span (l.toFinset : Set ℤ) := by
    intro xs
    induction xs with
    | nil => intro g hg _; exact hg
    | cons z zs ih =>
      intro g hg hzs
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun w hw => hzs w (List.mem_cons_of_mem _ hw))
      have hgcd : (Nat.gcd g z.natAbs : ℤ) = (g : ℤ) * Int.gcdA (g : ℤ) z + z * Int.gcdB (g : ℤ) z := by
        simpa [Int.gcd] using Int.gcd_eq_gcd_ab (g : ℤ) z
      rw [hgcd]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hg)
        (Ideal.mul_mem_right _ _ (hzs z List.mem_cons_self))
  exact haux l 0 (Ideal.zero_mem _) (fun z hz => Ideal.subset_span (List.mem_toFinset.mpr hz))

/-- If `x ∈ range_ℚ(D)` and the GCD of all `r × r` minors of `D` (where `r = rank_ℚ D`) is `1`,
then `x ∈ range_ℤ(D)`. -/
lemma mem_range_int_of_minorsGcd_one {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (x : Fin a → ℤ)
    (hxQ : ∃ y : Fin b → ℚ, (D.map (Int.cast : ℤ → ℚ)).mulVec y = fun i => (x i : ℚ))
    (r : ℕ) (hr : r = Module.finrank ℚ (LinearMap.range (D.map (Int.cast : ℤ → ℚ)).mulVecLin))
    (_hpos : 0 < r)
    (hgcd : ∀ g : ℕ, (∀ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b), g ∣ (D.submatrix I J).det.natAbs) → g = 1) :
    ∃ u : Fin b → ℤ, D.mulVec u = x := by
  let DQ : Matrix (Fin a) (Fin b) ℚ := D.map (Int.cast : ℤ → ℚ)
  let pairs : Finset ((Fin r ↪o Fin a) × (Fin r ↪o Fin b)) := Finset.univ
  let dets : List ℤ := pairs.toList.map fun p => (D.submatrix p.1 p.2).det
  have h1_mem : (1 : ℤ) ∈ Ideal.span (dets.toFinset : Set ℤ) := by
    have hd := dvd_of_mem_span_list dets
    set g := dets.foldl (fun g' z => Nat.gcd g' z.natAbs) 0
    have hgdvd : ∀ z ∈ dets, g ∣ z.natAbs := by
      have haux : ∀ (xs : List ℤ) (acc : ℕ),
          xs.foldl (fun g' z => Nat.gcd g' z.natAbs) acc ∣ acc ∧
          ∀ z ∈ xs, xs.foldl (fun g' z => Nat.gcd g' z.natAbs) acc ∣ z.natAbs := by
        intro xs; induction xs with
        | nil => intro acc; exact ⟨dvd_rfl, fun _ h => (List.not_mem_nil h).elim⟩
        | cons z zs ih =>
          intro acc; simp only [List.foldl_cons]
          have ⟨h1, h2⟩ := ih (Nat.gcd acc z.natAbs)
          refine ⟨h1.trans (Nat.gcd_dvd_left _ _), fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact h1.trans (Nat.gcd_dvd_right _ _)
          · exact h2 w hw'
      exact (haux dets 0).2
    have hg1 : g = 1 := hgcd g fun I J => hgdvd _ (List.mem_map.mpr ⟨(I, J), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    rwa [hg1, Nat.cast_one] at hd
  -- Show that for every `Δ ∈ dets`, `Δ • x ∈ LinearMap.range D.mulVecLin`!
  have hdet_mem : ∀ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b),
      (D.submatrix I J).det • x ∈ LinearMap.range D.mulVecLin := by
    intro I J
    set B := D.submatrix I J
    set Δ := B.det
    by_cases hΔ : Δ = 0
    · rw [hΔ, zero_smul]; exact Submodule.zero_mem _
    · have hdetQ : (B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
        change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0
        rw [← RingHom.map_det]; exact Int.cast_ne_zero.mpr hΔ
      have hli : LinearIndependent ℚ (fun k : Fin r => (⟨fun i => DQ i (J k),
          ⟨Pi.single (J k) 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩ : LinearMap.range DQ.mulVecLin)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hmul : (B.map (Int.cast : ℤ → ℚ)).mulVec c = 0 := by
          ext t; have := congrFun (congrArg Subtype.val hc) (I t)
          simpa [B, DQ, Matrix.mulVec, dotProduct, mul_comm] using this
        exact fun k => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetQ hmul) k
      have hspan : Submodule.span ℚ (Set.range fun k : Fin r => (⟨fun i => DQ i (J k),
          ⟨Pi.single (J k) 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩ : LinearMap.range DQ.mulVecLin)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hli, Fintype.card_fin, hr])
      obtain ⟨y0, hy0⟩ := hxQ
      have hx_in : (⟨fun i => (x i : ℚ), ⟨y0, hy0⟩⟩ : LinearMap.range DQ.mulVecLin) ∈
          Submodule.span ℚ (Set.range fun k : Fin r => (⟨fun i => DQ i (J k),
            ⟨Pi.single (J k) 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩ : LinearMap.range DQ.mulVecLin)) := by
        rw [hspan]; trivial
      have hcomb : ∃ y : Fin r → ℚ, ∀ i : Fin a, ∑ k : Fin r, DQ i (J k) * y k = (x i : ℚ) := by
        have h := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx_in
        obtain ⟨c, hc⟩ := h
        refine ⟨fun k => c k, fun i => ?_⟩
        have := congrFun (congrArg Subtype.val hc) i
        simpa [Finsupp.sum_fintype, mul_comm] using this
      obtain ⟨y, hy⟩ := hcomb
      let z : Fin r → ℤ := B.adjugate.mulVec (fun t => x (I t))
      have hzQ : ∀ k : Fin r, (z k : ℚ) = (Δ : ℚ) * y k := by
        intro k
        have hBy : (B.map (Int.cast : ℤ → ℚ)).mulVec y = fun t => (x (I t) : ℚ) := by
          ext t; simpa [B, DQ, Matrix.mulVec, dotProduct] using hy (I t)
        have hmul := congrArg (B.adjugate.map (Int.cast : ℤ → ℚ)).mulVec hBy
        have hleft : (B.adjugate.map (Int.cast : ℤ → ℚ)).mulVec ((B.map (Int.cast : ℤ → ℚ)).mulVec y) =
            fun m => (Δ : ℚ) * y m := by
          rw [Matrix.mulVec_mulVec]
          have hadj : B.adjugate.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) =
              (B.adjugate * B).map (Int.cast : ℤ → ℚ) := by
            ext p q; simp [Matrix.mul_apply]
          rw [hadj, Matrix.adjugate_mul]
          ext m
          change ∑ x : Fin r, (B.det * (1 : Matrix (Fin r) (Fin r) ℤ) m x : ℤ) * y x = (B.det : ℚ) * y m
          simp [Matrix.one_apply]
        rw [hleft] at hmul
        have hright := congrFun hmul k
        simpa [z, Matrix.mulVec, dotProduct] using hright.symm
      let u : Fin b → ℤ := fun j => ∑ k : Fin r, if J k = j then z k else 0
      refine ⟨u, funext fun i => Int.cast_injective (α := ℚ) ?_⟩
      have hcalc : ((D.mulVec u i : ℤ) : ℚ) = ∑ k : Fin r, DQ i (J k) * (z k : ℚ) := by
        simp only [Matrix.mulVec, dotProduct, u, Int.cast_sum, Int.cast_mul]
        rw [Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have : ∀ j : Fin b, (D i j : ℚ) * ((if J k = j then z k else 0 : ℤ) : ℚ) =
            if J k = j then DQ i j * (z k : ℚ) else 0 := fun j => by split_ifs <;> simp [DQ]
        simp_rw [this]; simp
      change ((D.mulVec u i : ℤ) : ℚ) = ((Δ • x) i : ℚ)
      rw [hcalc]
      simp_rw [hzQ, show ∀ k : Fin r, DQ i (J k) * ((Δ : ℚ) * y k) = (Δ : ℚ) * (DQ i (J k) * y k) from
        fun k => by ring, ← Finset.mul_sum, hy i]
      simp [Int.cast_mul]
  -- Now use `1 ∈ Ideal.span dets`!
  have hspan_mem : ∀ z ∈ Ideal.span (dets.toFinset : Set ℤ), z • x ∈ LinearMap.range D.mulVecLin := by
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [add_smul]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu => by rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c hu) hz
    intro w hw
    obtain ⟨⟨I, J⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact hdet_mem I J
  simpa using hspan_mem 1 h1_mem

/-! ## Part E: Necessity of `minorsGcd = 1` over `ℤ` (free quotient splitting!) -/

lemma minorsGcd_one_of_exact_int {a b c : ℕ}
    (Dprev : Matrix (Fin c) (Fin a) ℤ) (D : Matrix (Fin a) (Fin b) ℤ)
    (hex : ∀ x : Fin a → ℤ, Dprev.mulVec x = 0 → ∃ u : Fin b → ℤ, D.mulVec u = x)
    (hcomp : ∀ u : Fin b → ℤ, Dprev.mulVec (D.mulVec u) = 0)
    (r : ℕ) (hr : r = Module.finrank ℚ (LinearMap.range (D.map (Int.cast : ℤ → ℚ)).mulVecLin))
    (g : ℕ) (hg : ∀ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b), g ∣ (D.submatrix I J).det.natAbs) :
    g = 1 := by
  let M : (Fin b → ℤ) →ₗ[ℤ] (Fin a → ℤ) := D.mulVecLin
  let Mp : (Fin a → ℤ) →ₗ[ℤ] (Fin c → ℤ) := Dprev.mulVecLin
  let Im := LinearMap.range M
  let Imp := LinearMap.range Mp
  -- Both `Im` and `Imp` are submodules of finitely generated free `ℤ`-modules, hence `Free ℤ`!
  have : Module.Free ℤ Im := Module.free_of_finite_type_torsion_free'
  have : Module.Free ℤ Imp := Module.free_of_finite_type_torsion_free'
  have hker_eq : LinearMap.ker Mp = Im := by
    ext x; constructor
    · exact hex x
    · rintro ⟨u, rfl⟩; exact hcomp u
  let eQuot : ((Fin a → ℤ) ⧸ Im) ≃ₗ[ℤ] Imp :=
    (Submodule.quotEquivOfEq Im (LinearMap.ker Mp) hker_eq.symm).trans
      (Mp.quotKerEquivRange)
  have : Module.Free ℤ ((Fin a → ℤ) ⧸ Im) := Module.Free.of_equiv eQuot.symm
  -- Split the surjection `Im.mkQ : (Fin a → ℤ) →ₗ[ℤ] ((Fin a → ℤ) ⧸ Im)`!
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property Im.mkQ LinearMap.id
    (Submodule.mkQ_surjective Im)
  let proj : (Fin a → ℤ) →ₗ[ℤ] Im :=
    (LinearMap.id - sec.comp Im.mkQ).codRestrict Im fun x => by
      change x - sec (Im.mkQ x) ∈ Im
      rw [← Submodule.Quotient.mk_eq_zero Im]
      change Im.mkQ (x - sec (Im.mkQ x)) = 0
      rw [map_sub, show Im.mkQ (sec (Im.mkQ x)) = Im.mkQ x from
        LinearMap.congr_fun hsec (Im.mkQ x), sub_self]
  have hproj_id : ∀ y : Im, proj y.1 = y := fun y => Subtype.ext (by
    change y.1 - sec (Submodule.Quotient.mk y.1) = y.1
    rw [(Submodule.Quotient.mk_eq_zero Im).mpr y.2, map_zero, sub_zero])
  -- Choose a finite `ℤ`-basis of `Im`, indexed by `Fin s`.
  let s := Module.finrank ℤ Im
  let bIm : Module.Basis (Fin s) ℤ Im := Module.finBasis ℤ Im
  -- Convert `proj` and preimages of `bIm` into integer matrices `L`, `R` with `L * D * R = 1`!
  let L : Matrix (Fin s) (Fin a) ℤ := fun k i => (bIm.repr (proj (Pi.single i 1))) k
  choose rCol hrCol using fun k : Fin s => (bIm k).2
  let R : Matrix (Fin b) (Fin s) ℤ := fun j k => rCol k j
  have hLDR : L * D * R = (1 : Matrix (Fin s) (Fin s) ℤ) := by
    ext k m
    have hDR : ∀ i : Fin a, (D * R) i m = (bIm m).1 i := fun i => by
      have := congrFun (hrCol m) i
      exact this
    rw [Matrix.mul_assoc]
    change ∑ i : Fin a, L k i * (D * R) i m = (1 : Matrix (Fin s) (Fin s) ℤ) k m
    simp_rw [hDR]
    have hv : (bIm m).1 = ∑ i : Fin a, (bIm m).1 i • Pi.single i (1 : ℤ) := by
      ext i; simp [Pi.single_apply]
    have hlin : (bIm.repr (proj (bIm m).1)) k =
        ∑ i : Fin a, (bIm m).1 i * (bIm.repr (proj (Pi.single i 1))) k := by
      conv_lhs => rw [hv]
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hproj_id (bIm m), bIm.repr_self] at hlin
    simp only [L, Matrix.one_apply]
    rw [show (∑ i : Fin a, (bIm.repr (proj (Pi.single i 1))) k * (bIm m).1 i) =
        ∑ i : Fin a, (bIm m).1 i * (bIm.repr (proj (Pi.single i 1))) k from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, ← hlin]
    simp [Finsupp.single_apply, eq_comm]
  -- Show `s = r`!
  have hs_eq_r : s = r := by
    let DQ : Matrix (Fin a) (Fin b) ℚ := D.map (Int.cast : ℤ → ℚ)
    let LQ : Matrix (Fin s) (Fin a) ℚ := L.map (Int.cast : ℤ → ℚ)
    let RQ : Matrix (Fin b) (Fin s) ℚ := R.map (Int.cast : ℤ → ℚ)
    have hLDRQ : LQ * DQ * RQ = (1 : Matrix (Fin s) (Fin s) ℚ) := by
      ext k m; have := congrFun (congrFun hLDR k) m
      have hcast : ((L * D * R) k m : ℚ) = ((1 : Matrix (Fin s) (Fin s) ℤ) k m : ℚ) :=
        congrArg Int.cast this
      simpa [LQ, DQ, RQ, Matrix.mul_apply, Matrix.one_apply] using hcast
    have hs_le : s ≤ r := by
      have hinj : Function.Injective (DQ * RQ).mulVecLin := fun u v huv => by
        change (DQ * RQ).mulVec u = (DQ * RQ).mulVec v at huv
        have := congrArg LQ.mulVec huv
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hLDRQ,
          Matrix.one_mulVec, Matrix.one_mulVec] at this
        exact this
      have hsub : LinearMap.range (DQ * RQ).mulVecLin ≤ LinearMap.range DQ.mulVecLin := by
        rintro _ ⟨v, rfl⟩; exact ⟨RQ.mulVec v, by simp [Matrix.mulVec_mulVec]⟩
      calc s = Module.finrank ℚ (Fin s → ℚ) := (Module.finrank_fin_fun ℚ).symm
        _ = Module.finrank ℚ (LinearMap.range (DQ * RQ).mulVecLin) := (LinearMap.finrank_range_of_inj hinj).symm
        _ ≤ Module.finrank ℚ (LinearMap.range DQ.mulVecLin) := Submodule.finrank_mono hsub
        _ = r := hr.symm
    have hr_le : r ≤ s := by
      have hspan : LinearMap.range DQ.mulVecLin ≤
          Submodule.span ℚ (Set.range fun k : Fin s => fun i : Fin a => ((bIm k).1 i : ℚ)) := by
        rintro _ ⟨y, rfl⟩
        have heq : DQ.mulVecLin y = ∑ j : Fin b, y j • (fun i : Fin a => (D i j : ℚ)) := by
          ext i; simp [DQ, Matrix.mulVec, dotProduct, mul_comm]
        rw [heq]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        have hcol_mem : (fun i => D i j) ∈ Im := ⟨Pi.single j 1, by
          ext i
          change ∑ k : Fin b, D i k * Pi.single (M := fun _ => ℤ) j 1 k = D i j
          simp [Pi.single_apply]⟩
        set c := bIm.repr ⟨fun i => D i j, hcol_mem⟩
        have hcol_eq : (fun i => D i j) = ∑ k : Fin s, c k • (bIm k).1 := by
          have := bIm.sum_repr ⟨fun i => D i j, hcol_mem⟩
          ext i; have hvi := congrFun (congrArg Subtype.val this) i
          rw [show (∑ k : Fin s, c k • bIm k).1 i = ∑ k : Fin s, c k * (bIm k).1 i by
            simp [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]] at hvi
          rw [Finset.sum_apply]
          simpa only [Pi.smul_apply, smul_eq_mul] using hvi.symm
        have hcolQ : (fun i : Fin a => (D i j : ℚ)) =
            ∑ k : Fin s, (c k : ℚ) • (fun i : Fin a => ((bIm k).1 i : ℚ)) := by
          ext i; have := congrFun hcol_eq i
          have hcast := congrArg (Int.cast : ℤ → ℚ) this
          simpa [Finset.sum_apply, Int.cast_sum, Int.cast_mul] using hcast
        rw [hcolQ]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      calc r = Module.finrank ℚ (LinearMap.range DQ.mulVecLin) := hr
        _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin s => fun i : Fin a => ((bIm k).1 i : ℚ))) :=
            Submodule.finrank_mono hspan
        _ ≤ s := by
            let f : Fin s → Fin a → ℚ := fun k i => ((bIm k).1 i : ℚ)
            have heq_s : Set.range f = ((Finset.univ.image f : Finset (Fin a → ℚ)) : Set (Fin a → ℚ)) := by
              rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
            change Module.finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ s
            rw [heq_s]
            exact (finrank_span_le_card _).trans (by
              simpa [Fintype.card_fin] using Finset.card_image_le (s := (Finset.univ : Finset (Fin s))) (f := f))
    omega
  subst hs_eq_r
  have hdvd : (g : ℤ) ∣ (L * D * R).det :=
    dvd_det_mul_mul L D R (g : ℤ) (fun I J => Int.ofNat_dvd_left.mpr (hg I J))
  rw [hLDR, Matrix.det_one] at hdvd
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

/-! ## Part F: `detSub` matches `Matrix.det` via Laplace expansion on `Fin.last` -/

lemma sintToInt_foldl_add {α : Type*} (l : List α) (f : α → SInt) (acc : SInt) :
    sintToInt (l.foldl (fun a x => sintAdd a (f x)) acc) =
      sintToInt acc + (l.map (fun x => sintToInt (f x))).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, sintToInt_add]
    ring

lemma sintToInt_foldl_mul {α : Type*} (l : List α) (f : α → SInt) (acc : SInt) :
    sintToInt (l.foldl (fun a x => sintMul a (f x)) acc) =
      sintToInt acc * (l.map (fun x => sintToInt (f x))).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, sintToInt_mul]
    ring

lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma list_sum_map_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

lemma getD_insAt (l : List ℕ) (i r k : ℕ) (hi : i ≤ l.length) (hk : k < l.length + 1) :
    (insAt i r l).getD k 0 = if k < i then l.getD k 0 else if k = i then r else l.getD (k - 1) 0 := by
  unfold insAt
  have htlen : (l.take i).length = i := by simp [List.length_take, Nat.min_eq_left hi]
  have hlen : (l.take i ++ r :: l.drop i).length = l.length + 1 := by
    rw [List.length_append, List.length_cons, htlen, List.length_drop]; omega
  rw [List.getD_eq_getElem _ _ (by omega)]
  by_cases h1 : k < i
  · simp only [h1, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
  · simp only [h1, ↓reduceIte]
    rw [List.getElem_append_right (by omega)]
    by_cases h2 : k = i
    · subst h2; simp [htlen]
    · simp only [h2, ↓reduceIte]
      have hidx : k - (l.take i).length = (k - i - 1) + 1 := by omega
      have hget : (r :: l.drop i)[k - (l.take i).length]'(by
          rw [List.length_cons, List.length_drop]; omega) =
          (r :: l.drop i)[(k - i - 1) + 1]'(by
          rw [List.length_cons, List.length_drop]; omega) := by
        congr 1
      rw [hget, List.getElem_cons_succ, List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
      congr 1; omega

lemma length_insAt (l : List ℕ) (i r : ℕ) (hi : i ≤ l.length) :
    (insAt i r l).length = l.length + 1 := by
  unfold insAt
  rw [List.length_append, List.length_cons, List.length_take, Nat.min_eq_left hi, List.length_drop]; omega

lemma sintToInt_detSub_eq_det : ∀ (r : ℕ) (M : ℕ → ℕ → ℤ) (ML : List (List SInt))
    (I J : List ℕ) (_hI : I.length = r) (_hJ : J.length = r)
    (_hM : ∀ (a b : Fin r),
      sintToInt ((ML.getD (I.getD a.val 0) []).getD (J.getD b.val 0) sintZero) = M a.val b.val),
    sintToInt (detSub ML I J) = (Matrix.of fun (a b : Fin r) => M a.val b.val).det
  | 0, M, ML, I, J, hI, _, _ => by
    simp [detSub, hI, permsSign, sintToInt_add, sintToInt_mul, sintToInt_zero, sintToInt_one]
  | r + 1, M, ML, I, J, hI, hJ, hM => by
    unfold detSub; rw [hI]
    rw [sintToInt_foldl_add, sintToInt_zero, zero_add]
    rw [permsSign, List.map_flatMap, list_sum_flatMap]
    have hprod_eq : ∀ (ps : List ℕ × SInt) (i : ℕ), i < r + 1 →
        (∀ t < r, ps.1.getD t 0 < r) → ps.1.length = r →
        sintToInt (sintMul ps.2 ((List.range (r + 1)).foldl (fun pr k =>
          sintMul pr ((ML.getD (I.getD ((insAt i r ps.1).getD k 0) 0) []).getD
            (J.getD k 0) sintZero)) sintOne)) =
        sintToInt ps.2 * (M r i *
          ((List.range r).map fun t => M (ps.1.getD t 0) (if t < i then t else t + 1)).prod) := by
      intro ps i hi hps hplen
      rw [sintToInt_mul, sintToInt_foldl_mul, sintToInt_one, one_mul]
      congr 1
      have hterm : ∀ k ∈ List.range (r + 1),
          sintToInt ((ML.getD (I.getD ((insAt i r ps.1).getD k 0) 0) []).getD (J.getD k 0) sintZero) =
          M ((insAt i r ps.1).getD k 0) k := fun k hk => by
        have hklt : k < r + 1 := List.mem_range.mp hk
        have hlt : (insAt i r ps.1).getD k 0 < r + 1 := by
          rw [getD_insAt ps.1 i r k (by omega) (by omega)]
          split_ifs with h1 h2
          · exact Nat.lt_succ_of_lt (hps k (by omega))
          · omega
          · exact Nat.lt_succ_of_lt (hps (k - 1) (by omega))
        exact hM ⟨(insAt i r ps.1).getD k 0, hlt⟩ ⟨k, hklt⟩
      rw [show (List.range (r + 1)).map (fun k =>
          sintToInt ((ML.getD (I.getD ((insAt i r ps.1).getD k 0) 0) []).getD (J.getD k 0) sintZero)) =
          (List.range (r + 1)).map (fun k => M ((insAt i r ps.1).getD k 0) k) from
        List.map_congr_left hterm]
      rw [show (List.range (r + 1)) = (List.range i) ++ [i] ++ (List.range (r - i)).map (fun t => i + 1 + t) by
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2
          simp only [List.getElem_range]
          by_cases h1 : k < i
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_range]
          · by_cases h2 : k = i
            · subst h2
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp; omega]
      rw [List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_singleton,
          List.prod_singleton]
      have hmid : (insAt i r ps.1).getD i 0 = r := by
        rw [getD_insAt ps.1 i r i (by omega) (by omega)]; simp
      rw [hmid]
      have hleft : (List.range i).map (fun k => M ((insAt i r ps.1).getD k 0) k) =
          (List.range i).map (fun t => M (ps.1.getD t 0) (if t < i then t else t + 1)) :=
        List.map_congr_left fun k hk => by
          have hki : k < i := List.mem_range.mp hk
          rw [getD_insAt ps.1 i r k (by omega) (by omega), if_pos hki, if_pos hki]
      have hright : ((List.range (r - i)).map (fun t => i + 1 + t)).map (fun k => M ((insAt i r ps.1).getD k 0) k) =
          ((List.range (r - i)).map (fun t => i + t)).map (fun t => M (ps.1.getD t 0) (if t < i then t else t + 1)) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun t ht => ?_
        have htr : t < r - i := List.mem_range.mp ht
        change M ((insAt i r ps.1).getD (i + 1 + t) 0) (i + 1 + t) =
          M (ps.1.getD (i + t) 0) (if i + t < i then i + t else i + t + 1)
        rw [getD_insAt ps.1 i r (i + 1 + t) (by omega) (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show i + 1 + t - 1 = i + t by omega, show i + t + 1 = i + 1 + t by omega]
      have hsplit_r : List.range r = List.range i ++ (List.range (r - i)).map (fun t => i + t) := by
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2
          simp only [List.getElem_range]
          by_cases h1 : k < i
          · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [hleft, hright, hsplit_r, List.map_append, List.prod_append]
      ring
    -- Track length & bounds for `permsSign r`!
    have hps_inv : ∀ (m : ℕ) (ps : List ℕ × SInt), ps ∈ permsSign m →
        ps.1.length = m ∧ ∀ t < m, ps.1.getD t 0 < m := by
      intro m; induction m with
      | zero => intro ps hp; simp [permsSign] at hp; subst hp; simp
      | succ m ih =>
        intro ps hp
        simp only [permsSign, List.mem_flatMap, List.mem_map, List.mem_range] at hp
        obtain ⟨q, hq, i, hi, rfl⟩ := hp
        obtain ⟨hlen, hbd⟩ := ih q hq
        refine ⟨by dsimp; rw [length_insAt q.1 i m (by omega), hlen], fun t ht => ?_⟩
        dsimp
        rw [getD_insAt q.1 i m t (by omega) (by omega)]
        split_ifs with h1 h2
        · exact Nat.lt_succ_of_lt (hbd t (by omega))
        · omega
        · exact Nat.lt_succ_of_lt (hbd (t - 1) (by omega))
    -- Swap sums over `ps ∈ permsSign r` and `i ∈ range (r + 1)` and apply IH!
    rw [show (Matrix.of fun (a b : Fin (r + 1)) => M a.val b.val).det =
        ∑ i : Fin (r + 1), (-1 : ℤ) ^ ((Fin.last r).val + i.val) * M r i.val *
          (Matrix.of fun (a b : Fin r) => M a.val (i.succAbove b).val).det from by
      rw [Matrix.det_succ_row _ (Fin.last r)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq_sub : (Matrix.of fun (a b : Fin (r + 1)) => M a.val b.val).submatrix
          (Fin.last r).succAbove i.succAbove =
          Matrix.of fun (a b : Fin r) => M a.val (i.succAbove b).val := by
        ext a b; simp [Fin.succAbove_last]
      rw [heq_sub]; rfl]
    have hswap : ∀ (xs : List (List ℕ × SInt)) (ys : List ℕ) (f : List ℕ × SInt → ℕ → ℤ),
        (xs.map fun ps => (ys.map fun i => f ps i).sum).sum =
        (ys.map fun i => (xs.map fun ps => f ps i).sum).sum := by
      intro xs ys f; induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih; induction ys with
        | nil => simp
        | cons y ys ih => simp only [List.map_cons, List.sum_cons]; linarith
    simp only [List.map_map]
    rw [hswap (permsSign r) (List.range (r + 1))]
    rw [list_sum_map_range (r + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    let M' (a b : ℕ) : ℤ := M a (if b < i.val then b else b + 1)
    let I' : List ℕ := I.take r
    let J' : List ℕ := J.take i.val ++ J.drop (i.val + 1)
    have hI' : I'.length = r := by simp [I', hI]
    have hM' : ∀ (a b : Fin r),
        sintToInt ((ML.getD (I'.getD a.val 0) []).getD (J'.getD b.val 0) sintZero) = M' a.val b.val := by
      intro a b
      have hIa : I'.getD a.val 0 = I.getD a.val 0 := by
        simp [I', List.length_take, hI, a.isLt]
      have hJb : J'.getD b.val 0 = J.getD (if b.val < i.val then b.val else b.val + 1) 0 := by
        have htlen : (J.take i.val).length = i.val := by simp [List.length_take, hJ]
        have hJlen : J'.length = r := by
          dsimp [J']; rw [List.length_append, htlen, List.length_drop, hJ]; omega
        rw [List.getD_eq_getElem _ _ (by omega)]
        by_cases h1 : b.val < i.val
        · simp only [h1, ↓reduceIte]
          dsimp [J']
          rw [List.getElem_append_left (by omega), List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
        · simp only [h1, ↓reduceIte]
          dsimp [J']
          rw [List.getElem_append_right (by omega), List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
          congr 1; omega
      rw [hIa, hJb]
      exact hM a.castSucc ⟨if b.val < i.val then b.val else b.val + 1, by split_ifs <;> omega⟩
    have hJ' : J'.length = r := by
      simp [J', List.length_append, List.length_take, List.length_drop, hJ]; omega
    have hIH := sintToInt_detSub_eq_det r M' ML I' J' hI' hJ' hM'
    -- Re-express `hIH` directly:
    have hdet_eq : (Matrix.of fun (a b : Fin r) => M' a.val b.val) =
        (Matrix.of fun (a b : Fin r) => M a.val (i.succAbove b).val) := by
      ext a b; dsimp only [Matrix.of_apply, M']
      congr 1; unfold Fin.succAbove
      by_cases h : b.val < i.val
      · rw [if_pos (show b.castSucc < i from h), if_pos h]; rfl
      · rw [if_neg (show ¬ b.castSucc < i from h), if_neg h]; rfl
    have hsign_eq : (if (r - i.val) % 2 = 0 then (1 : ℤ) else -1) = (-1 : ℤ) ^ ((Fin.last r).val + i.val) := by
      have hi_le : i.val ≤ r := Nat.le_of_lt_succ i.isLt
      have hpar : Even (r - i.val) ↔ Even ((Fin.last r).val + i.val) := by
        simp only [Fin.val_last, Nat.even_iff]; omega
      by_cases h : (r - i.val) % 2 = 0
      · have he : Even ((Fin.last r).val + i.val) := hpar.mp (Nat.even_iff.mpr h)
        rw [if_pos h, he.neg_one_pow]
      · have ho : Odd ((Fin.last r).val + i.val) := Nat.not_even_iff_odd.mp (fun he => h (Nat.even_iff.mp (hpar.mpr he)))
        rw [if_neg h, ho.neg_one_pow]
    have hsum_pull : ∀ (xs : List ℤ) (c : ℤ), (xs.map (c * ·)).sum = c * xs.sum := fun xs c => by
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, mul_add]
    have hmap_eq : (permsSign r).map (fun ps =>
        sintToInt (sintMul (sintMul ps.2 (if (r - i.val) % 2 = 0 then sintOne else sintNegOne))
          ((List.range (r + 1)).foldl (fun pr k =>
            sintMul pr ((ML.getD (I.getD ((insAt i.val r ps.1).getD k 0) 0) []).getD
              (J.getD k 0) sintZero)) sintOne))) =
        ((permsSign r).map (fun ps =>
          sintToInt ps.2 * ((List.range r).map fun t => M' (ps.1.getD t 0) t).prod)).map
          (((if (r - i.val) % 2 = 0 then (1 : ℤ) else -1) * M r i.val) * ·) := by
      rw [List.map_map]
      refine List.map_congr_left fun ps hps => ?_
      obtain ⟨hplen, hbd⟩ := hps_inv r ps hps
      have hp := hprod_eq (ps.1, sintMul ps.2 (if (r - i.val) % 2 = 0 then sintOne else sintNegOne))
        i.val i.isLt hbd hplen
      rw [hp, sintToInt_mul]
      have hs : sintToInt (if (r - i.val) % 2 = 0 then sintOne else sintNegOne) =
          if (r - i.val) % 2 = 0 then (1 : ℤ) else -1 := by
        split_ifs <;> simp [sintToInt_one, sintToInt_negOne]
      rw [hs]
      dsimp only [Function.comp_apply, M']; ring
    dsimp only [Function.comp_apply]
    rw [hmap_eq, hsum_pull, hsign_eq, ← hdet_eq, ← hIH]
    unfold detSub; rw [hI', sintToInt_foldl_add, sintToInt_zero, zero_add]
    congr 1; congr 1; exact List.map_congr_left fun ps hps => by
      obtain ⟨_, hbd⟩ := hps_inv r ps hps
      rw [sintToInt_mul, sintToInt_foldl_mul, sintToInt_one, one_mul]
      congr 1; congr 1; exact List.map_congr_left fun t ht => by
        have htr : t < r := List.mem_range.mp ht
        exact (hM' ⟨ps.1.getD t 0, hbd t htr⟩ ⟨t, htr⟩).symm

end AlgSec

/-! ## Section 5: Bridge between `TriangulationCode`, `ASC`, `Dmat`, and the main theorem -/

namespace H3Bridge

open OMA.S_opg_which_homology_3_spheres_bound_homology_4_balls
open H3Proof AlgSec
open scoped Matrix

/-! ### 5a. Boolean list helpers and `sublists'` characterization -/

lemma anyBool_foldl_true {α : Type*} (l : List α) (p : α → Bool) :
    l.foldl (fun acc x => acc || p x) true = true := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldl_cons] using ih

lemma anyBool_eq_true_iff {α : Type*} (l : List α) (p : α → Bool) :
    anyBool l p = true ↔ ∃ x ∈ l, p x = true := by
  unfold anyBool
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Bool.false_or, List.mem_cons]
    cases hp : p a
    · rw [ih]; simp [hp]
    · exact ⟨fun _ => ⟨a, Or.inl rfl, hp⟩, fun _ => anyBool_foldl_true as p⟩

lemma allBool_foldl_false {α : Type*} (l : List α) (p : α → Bool) :
    l.foldl (fun acc x => acc && p x) false = false := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldl_cons] using ih

lemma allBool_eq_true_iff {α : Type*} (l : List α) (p : α → Bool) :
    allBool l p = true ↔ ∀ x ∈ l, p x = true := by
  unfold allBool
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Bool.true_and, List.mem_cons]
    cases hp : p a
    · simp only [allBool_foldl_false, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨a, Or.inl rfl, by simp [hp]⟩
    · simp only [ih, forall_eq_or_imp, hp, true_and]

lemma memNat_eq_true_iff (x : ℕ) (l : List ℕ) : memNat x l = true ↔ x ∈ l := by
  unfold memNat
  rw [anyBool_eq_true_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

lemma sublist_of_pairwise_lt : ∀ {xs s : List ℕ},
    xs.Pairwise (· < ·) → s.Pairwise (· < ·) → (∀ v ∈ s, v ∈ xs) → s.Sublist xs
  | [], [], _, _, _ => List.Sublist.slnil
  | [], a :: _, _, _, hmem => (List.not_mem_nil (hmem a List.mem_cons_self)).elim
  | x :: xs, [], _, _, _ => List.Sublist.cons x (sublist_of_pairwise_lt (List.pairwise_cons.mp (by assumption)).2 List.Pairwise.nil (fun _ h => (List.not_mem_nil h).elim))
  | x :: xs, a :: as, hxs, hs, hmem => by
    have ⟨hx_lt, hxs'⟩ := List.pairwise_cons.mp hxs
    have ⟨ha_lt, hs'⟩ := List.pairwise_cons.mp hs
    by_cases hax : a = x
    · subst hax
      refine List.Sublist.cons_cons a (sublist_of_pairwise_lt hxs' hs' fun v hv => ?_)
      rcases List.mem_cons.mp (hmem v (List.mem_cons_of_mem _ hv)) with rfl | h'
      · exact (lt_irrefl _ (ha_lt v hv)).elim
      · exact h'
    · refine List.Sublist.cons x (sublist_of_pairwise_lt hxs' hs fun v hv => ?_)
      rcases List.mem_cons.mp (hmem v hv) with rfl | h'
      · rcases List.mem_cons.mp hv with hv_eq | hv'
        · exact (hax hv_eq.symm).elim
        · have hvx : a < v := ha_lt v hv'
          rcases List.mem_cons.mp (hmem a List.mem_cons_self) with ha_eq | ha''
          · exact (hax ha_eq).elim
          · exact (lt_asymm hvx (hx_lt a ha'')).elim
      · exact h'

lemma mem_sublists'_range_iff (n : ℕ) (s : List ℕ) :
    s ∈ (List.range n).sublists' ↔ s.Pairwise (· < ·) ∧ ∀ v ∈ s, v < n := by
  rw [List.mem_sublists']
  constructor
  · intro hsub
    exact ⟨List.Pairwise.sublist hsub List.pairwise_lt_range, fun v hv => List.mem_range.mp (hsub.subset hv)⟩
  · rintro ⟨hpw, hbd⟩
    exact sublist_of_pairwise_lt List.pairwise_lt_range hpw fun v hv => List.mem_range.mpr (hbd v hv)

lemma nodup_sublists' : ∀ {l : List ℕ}, l.Nodup → l.sublists'.Nodup
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.sublists'_cons, List.nodup_append]
    have ih := nodup_sublists' hnd.2
    refine ⟨ih, ih.map (List.cons_injective), fun s hs t ht heq => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    rw [heq] at hs
    exact hnd.1 ((List.mem_sublists'.mp hs).subset List.mem_cons_self)

lemma incLists_nodup (a r : ℕ) : (incLists a r).Nodup :=
  (nodup_sublists' List.nodup_range).filter _

lemma mem_incLists_iff (a r : ℕ) (l : List ℕ) :
    l ∈ incLists a r ↔ l.length = r ∧ l.Pairwise (· < ·) ∧ ∀ v ∈ l, v < a := by
  unfold incLists
  rw [List.mem_filter, mem_sublists'_range_iff]
  simp only [decide_eq_true_eq]
  tauto

lemma pairwise_lt_ofFn_iff {r : ℕ} (f : Fin r → ℕ) :
    (List.ofFn f).Pairwise (· < ·) ↔ StrictMono f := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij
    have := h i.val j.val (by simp [i.isLt]) (by simp [j.isLt]) hij
    simpa [List.getElem_ofFn] using this
  · intro h i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact h (show (⟨i, hi⟩ : Fin r) < ⟨j, hj⟩ from hij)

lemma strictMono_of_pairwise_lt {r : ℕ} {l : List ℕ} (hl : l.length = r) (hpw : l.Pairwise (· < ·)) :
    StrictMono (fun k : Fin r => l[k.val]'(by omega)) := fun i j hij =>
  (List.pairwise_iff_getElem.mp hpw) i.val j.val (by omega) (by omega) hij

def incListToEmb (a r : ℕ) (idx : Fin (incLists a r).length) : Fin r ↪o Fin a :=
  let l := (incLists a r)[idx.val]
  have hm := (mem_incLists_iff a r l).mp (List.getElem_mem _)
  OrderEmbedding.ofStrictMono
    (fun k => ⟨l[k.val]'(by omega), hm.2.2 _ (List.getElem_mem _)⟩)
    (fun i j hij => strictMono_of_pairwise_lt hm.1 hm.2.1 hij)

lemma incListToEmb_bijective (a r : ℕ) : Function.Bijective (incListToEmb a r) := by
  constructor
  · intro i j hij
    have hli : (incLists a r)[i.val] = (incLists a r)[j.val] := by
      have hmi := (mem_incLists_iff a r (incLists a r)[i.val]).mp (List.getElem_mem _)
      have hmj := (mem_incLists_iff a r (incLists a r)[j.val]).mp (List.getElem_mem _)
      apply List.ext_getElem (hmi.1.trans hmj.1.symm)
      intro k hk1 hk2
      have := congrArg (fun e : Fin r ↪o Fin a => (e ⟨k, by omega⟩).val) hij
      exact this
    exact Fin.ext ((List.Nodup.getElem_inj_iff (incLists_nodup a r)).mp hli)
  · intro I
    let l : List ℕ := List.ofFn (fun k : Fin r => (I k).val)
    have hmem : l ∈ incLists a r := by
      rw [mem_incLists_iff]
      refine ⟨by simp [l], (pairwise_lt_ofFn_iff _).mpr (fun i j h => I.strictMono h), ?_⟩
      intro v hv
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
      exact (I k).isLt
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, DFunLike.ext _ _ fun k => Fin.ext ?_⟩
    change ((incLists a r)[idx])[k.val]'(by
      have := ((mem_incLists_iff a r (incLists a r)[idx]).mp (List.getElem_mem hidx)).1; omega) = (I k).val
    simp only [hget, l, List.getElem_ofFn]

noncomputable def incListEquivEmb (a r : ℕ) : Fin (incLists a r).length ≃ (Fin r ↪o Fin a) :=
  Equiv.ofBijective (incListToEmb a r) (incListToEmb_bijective a r)

/-! ### 5b. Canonical `ASC` for a `TriangulationCode` and homeomorphism -/

def codeASC (w : TriangulationCode) : ASC w.1 where
  simps := (Finset.univ : Finset (Fin w.1)).powerset.filter fun σ =>
    σ.Nonempty ∧ ∃ s ∈ w.2, ∀ i ∈ σ, i.val ∈ s
  nonempty_mem _ hσ := (Finset.mem_filter.mp hσ).2.1
  down_closed _ hσ _ hτ hne :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hne,
      let ⟨s, hs, hsub⟩ := (Finset.mem_filter.mp hσ).2.2
      ⟨s, hs, fun i hi => hsub i (hτ hi)⟩⟩

def realizationHomeo (w : TriangulationCode) : Realization w ≃ₜ RealK (codeASC w) where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, by
    obtain ⟨s, hs, hx⟩ := x.2.2.2
    let σ : Finset (Fin w.1) := Finset.univ.filter fun i => x.1 i ≠ 0
    have hne : σ.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have hsum0 : ∑ i : Fin w.1, x.1 i = 0 := Finset.sum_eq_zero fun i _ => by
        by_contra hne0
        have hm : i ∈ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩
        simp [he] at hm
      linarith [x.2.2.1]
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hne, s, hs, fun i hi => hx i (Finset.mem_filter.mp hi).2⟩,
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩
  invFun y := ⟨y.1, y.2.1, y.2.2.1, by
    obtain ⟨σ, hσ, hy⟩ := y.2.2.2
    obtain ⟨s, hs, hsub⟩ := (Finset.mem_filter.mp hσ).2.2
    exact ⟨s, hs, fun i hi => hsub i (hy i hi)⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

noncomputable def homologyRealizedEquiv (R : Type) [CommRing R] (w : TriangulationCode) (q : ℕ) :
    homology R (realizedSpace w) q ≃ₗ[R] (SCx R (codeASC w)).Hom q := by
  let h := realizationHomeo w
  let e1 : homology R (realizedSpace w) q ≃ₗ[R] (SCpx R (Realization w)).Hom q :=
    singularHomologyEquiv R (Realization w) q
  let fMap : C(Realization w, RealK (codeASC w)) := ⟨h, h.continuous⟩
  let gMap : C(RealK (codeASC w), Realization w) := ⟨h.symm, h.symm.continuous⟩
  have hf_qi : (pushMap R fMap).IsQuasiIso :=
    homotopyEquiv_isQuasiIso R fMap gMap
      ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun x => h.left_inv x)
      ⟨fun p => p.2, continuous_snd⟩ (fun _ => rfl) (fun x => h.right_inv x)
  let e2 : (SCpx R (Realization w)).Hom q ≃ₗ[R] (SCpx R (RealK (codeASC w))).Hom q :=
    LinearEquiv.ofBijective ((pushMap R fMap).hom q) (hf_qi q)
  have hiota_qi : (iotaMap R (codeASC w)).IsQuasiIso :=
    simplicial_iso_singular R (codeASC w).simps.card (codeASC w) le_rfl
  let e3 : (SCx R (codeASC w)).Hom q ≃ₗ[R] (SCpx R (RealK (codeASC w))).Hom q :=
    LinearEquiv.ofBijective ((iotaMap R (codeASC w)).hom q) (hiota_qi q)
  exact (e1.trans e2).trans e3.symm

/-! ### 5c. `KqList` ↔ `Simp (codeASC w)` and `DmatInt` ↔ `sbdry` / `aug` -/

lemma KqList_nodup (w : TriangulationCode) (q : ℕ) : (KqList w.1 w.2 q).Nodup :=
  (nodup_sublists' List.nodup_range).filter _

lemma mem_KqList_iff (w : TriangulationCode) (q : ℕ) (σ : List ℕ) :
    σ ∈ KqList w.1 w.2 q ↔
      σ.length = q + 1 ∧ σ.Pairwise (· < ·) ∧ (∀ v ∈ σ, v < w.1) ∧
      ∃ s ∈ w.2, ∀ v ∈ σ, v ∈ s := by
  unfold KqList
  rw [List.mem_filter, mem_sublists'_range_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, anyBool_eq_true_iff, allBool_eq_true_iff,
    memNat_eq_true_iff]
  tauto

def KqToSimp (w : TriangulationCode) (q : ℕ) (idx : Fin (KqList w.1 w.2 q).length) :
    Simp (codeASC w) q :=
  let σ := (KqList w.1 w.2 q)[idx.val]
  have hm := (mem_KqList_iff w q σ).mp (List.getElem_mem _)
  let emb : Fin (q + 1) ↪o Fin w.1 := OrderEmbedding.ofStrictMono
    (fun k => ⟨σ[k.val]'(by omega), hm.2.2.1 _ (List.getElem_mem _)⟩)
    (fun i j hij => strictMono_of_pairwise_lt hm.1 hm.2.1 hij)
  ⟨emb, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    ⟨emb 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩,
    let ⟨s, hs, hsub⟩ := hm.2.2.2
    ⟨s, hs, fun i hi => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact hsub _ (List.getElem_mem _)⟩⟩⟩

lemma KqToSimp_bijective (w : TriangulationCode) (q : ℕ) : Function.Bijective (KqToSimp w q) := by
  constructor
  · intro i j hij
    have hli : (KqList w.1 w.2 q)[i.val] = (KqList w.1 w.2 q)[j.val] := by
      have hmi := (mem_KqList_iff w q (KqList w.1 w.2 q)[i.val]).mp (List.getElem_mem _)
      have hmj := (mem_KqList_iff w q (KqList w.1 w.2 q)[j.val]).mp (List.getElem_mem _)
      apply List.ext_getElem (hmi.1.trans hmj.1.symm)
      intro k hk1 hk2
      exact congrArg (fun x : Simp (codeASC w) q => (x.1 ⟨k, by omega⟩).val) hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (KqList_nodup w q)).mp hli)
  · intro τ
    let σ : List ℕ := List.ofFn (fun k : Fin (q + 1) => (τ.1 k).val)
    have hmem : σ ∈ KqList w.1 w.2 q := by
      rw [mem_KqList_iff]
      refine ⟨by simp [σ], (pairwise_lt_ofFn_iff _).mpr (fun i j h => τ.1.strictMono h),
        fun v hv => by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv; exact (τ.1 k).isLt, ?_⟩
      obtain ⟨s, hs, hsub⟩ := (Finset.mem_filter.mp τ.2).2.2
      exact ⟨s, hs, fun v hv => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
        exact hsub (τ.1 k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, Subtype.ext (DFunLike.ext _ _ fun k => Fin.ext ?_)⟩
    change ((KqList w.1 w.2 q)[idx])[k.val]'(by
      have := ((mem_KqList_iff w q (KqList w.1 w.2 q)[idx]).mp (List.getElem_mem hidx)).1; omega) = (τ.1 k).val
    simp only [hget, σ, List.getElem_ofFn]

noncomputable def KqEquivSimp (w : TriangulationCode) (q : ℕ) :
    Fin (KqList w.1 w.2 q).length ≃ Simp (codeASC w) q :=
  Equiv.ofBijective (KqToSimp w q) (KqToSimp_bijective w q)

lemma eraseIdx_eq_take_drop {α : Type*} (l : List α) (j : ℕ) :
    l.take j ++ l.drop (j + 1) = l.eraseIdx j := by
  induction l generalizing j with
  | nil => simp
  | cons a as ih =>
    cases j with
    | zero => simp
    | succ j => simp [ih]

lemma eraseIdx_strict_inj {l : List ℕ} (hpw : l.Pairwise (· < ·)) {j₁ j₂ : ℕ}
    (h1 : j₁ < l.length) (h2 : j₂ < l.length) (heq : l.eraseIdx j₁ = l.eraseIdx j₂) :
    j₁ = j₂ := by
  by_contra hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this h2 h1 heq.symm (Ne.symm hne) (by omega)
  have hlen1 : (l.eraseIdx j₁).length = l.length - 1 := List.length_eraseIdx_of_lt h1
  have hlen2 : (l.eraseIdx j₂).length = l.length - 1 := List.length_eraseIdx_of_lt h2
  have hget := congrArg (fun xs : List ℕ => xs[j₁]?) heq
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
  have hv : (l.eraseIdx j₁)[j₁]'(by omega) = (l.eraseIdx j₂)[j₁]'(by omega) := Option.some.inj hget
  rw [List.getElem_eraseIdx_of_ge (by omega) (le_refl _), List.getElem_eraseIdx_of_lt (by omega) hlt] at hv
  have hlt_val : l[j₁]'h1 < l[j₁ + 1]'(by omega) :=
    (List.pairwise_iff_getElem.mp hpw) j₁ (j₁ + 1) h1 (by omega) (by omega)
  exact (ne_of_lt hlt_val) hv.symm

lemma sintToInt_bdryEntry (σ τ : List ℕ) (_hpw : σ.Pairwise (· < ·)) :
    sintToInt (bdryEntry σ τ) =
      ∑ j : Fin σ.length, if σ.eraseIdx j.val = τ then (-1 : ℤ) ^ j.val else 0 := by
  unfold bdryEntry
  have hfold : ∀ (l : List ℕ) (acc : SInt),
      sintToInt (l.foldl (fun a j =>
        if decide (σ.take j ++ σ.drop (j + 1) = τ)
        then sintAdd a (if j % 2 = 0 then sintOne else sintNegOne)
        else a) acc) =
      sintToInt acc + (l.map fun j =>
        if σ.eraseIdx j = τ then (-1 : ℤ) ^ j else 0).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, eraseIdx_eq_take_drop]
      by_cases h : σ.eraseIdx j = τ
      · simp only [h, decide_true, ↓reduceIte, sintToInt_add]
        have hs : sintToInt (if j % 2 = 0 then sintOne else sintNegOne) = (-1 : ℤ) ^ j := by
          by_cases he : j % 2 = 0
          · rw [if_pos he, sintToInt_one, Even.neg_one_pow (Nat.even_iff.mpr he)]
          · rw [if_neg he, sintToInt_negOne, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
        rw [hs]; ring
      · simp [h]
  rw [hfold, sintToInt_zero, zero_add, list_sum_map_range]

def DmatInt (w : TriangulationCode) (q : ℕ) :
    Matrix (Fin (if q = 0 then 1 else (KqList w.1 w.2 (q - 1)).length))
           (Fin (KqList w.1 w.2 q).length) ℤ :=
  fun i j => sintToInt (((Dmat w.1 w.2 q).getD i.val []).getD j.val sintZero)

lemma DmatInt_zero_apply (w : TriangulationCode) (i : Fin 1) (j : Fin (KqList w.1 w.2 0).length) :
    DmatInt w 0 i j = 1 := by
  simp [DmatInt, Dmat, j.isLt, sintToInt_one]

lemma DmatInt_succ_apply (w : TriangulationCode) (q : ℕ)
    (i : Fin (KqList w.1 w.2 q).length) (j : Fin (KqList w.1 w.2 (q + 1)).length) :
    DmatInt w (q + 1) i j =
      ∑ k : Fin (q + 2),
        if simpFace (codeASC w) (KqEquivSimp w (q + 1) j) k = KqEquivSimp w q i
        then (-1 : ℤ) ^ k.val else 0 := by
  set τ := (KqList w.1 w.2 q)[i.val]
  set σ := (KqList w.1 w.2 (q + 1))[j.val]
  have hσ_mem := (mem_KqList_iff w (q + 1) σ).mp (List.getElem_mem _)
  have hτ_mem := (mem_KqList_iff w q τ).mp (List.getElem_mem _)
  have hentry : DmatInt w (q + 1) i j = sintToInt (bdryEntry σ τ) := by
    simp [DmatInt, Dmat, i.isLt, j.isLt, τ, σ]
  rw [hentry, sintToInt_bdryEntry σ τ hσ_mem.2.1]
  have hlen : σ.length = q + 2 := hσ_mem.1
  let e : Fin σ.length ≃ Fin (q + 2) := finCongr hlen
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have hiff : σ.eraseIdx k.val = τ ↔
      simpFace (codeASC w) (KqEquivSimp w (q + 1) j) (e k) = KqEquivSimp w q i := by
    constructor
    · intro heq
      apply Subtype.ext; apply DFunLike.ext; intro t
      apply Fin.ext
      change σ[((e k).succAbove t).val]'(by omega) = τ[t.val]'(by omega)
      have hget := congrArg (fun xs : List ℕ => xs[t.val]?) heq
      have ht1 : t.val < (σ.eraseIdx k.val).length := by rw [List.length_eraseIdx_of_lt k.isLt]; omega
      have ht2 : t.val < τ.length := by omega
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hget
      have hv : (σ.eraseIdx k.val)[t.val]'ht1 = τ[t.val]'ht2 := Option.some.inj hget
      rw [← hv]
      by_cases htk : t.val < k.val
      · have hsu : ((e k).succAbove t).val = t.val := by
          unfold Fin.succAbove; rw [if_pos (show t.castSucc < e k from htk)]; rfl
        rw [List.getElem_eraseIdx_of_lt (by omega) htk]; congr 1
      · have hsu : ((e k).succAbove t).val = t.val + 1 := by
          unfold Fin.succAbove; rw [if_neg (show ¬ t.castSucc < e k from htk)]; rfl
        rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]; congr 1
    · intro heq
      apply List.ext_getElem (by rw [List.length_eraseIdx_of_lt k.isLt]; omega)
      intro t ht1 ht2
      have hval := congrArg (fun x : Simp (codeASC w) q => (x.1 ⟨t, by omega⟩).val) heq
      change σ[((e k).succAbove ⟨t, by omega⟩).val]'(by omega) = τ[t]'ht2 at hval
      rw [← hval]
      by_cases htk : t < k.val
      · have hsu : ((e k).succAbove ⟨t, by omega⟩).val = t := by
          unfold Fin.succAbove; rw [if_pos (show (⟨t, by omega⟩ : Fin (q + 1)).castSucc < e k from htk)]; rfl
        rw [List.getElem_eraseIdx_of_lt (by omega) htk]; congr 1; exact hsu.symm
      · have hsu : ((e k).succAbove ⟨t, by omega⟩).val = t + 1 := by
          unfold Fin.succAbove; rw [if_neg (show ¬ (⟨t, by omega⟩ : Fin (q + 1)).castSucc < e k from htk)]; rfl
        rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]; congr 1; exact hsu.symm
  exact if_congr hiff rfl rfl

noncomputable def chainEquiv (R : Type) [CommRing R] (w : TriangulationCode) (q : ℕ) :
    (SCx R (codeASC w)).X q ≃ₗ[R] (Fin (KqList w.1 w.2 q).length → R) :=
  (Finsupp.domLCongr (KqEquivSimp w q).symm).trans (Finsupp.linearEquivFunOnFinite R R _)

lemma chainEquiv_sbdry (R : Type) [CommRing R] (w : TriangulationCode) (q : ℕ)
    (x : (SCx R (codeASC w)).X (q + 1)) :
    chainEquiv R w q (sbdry R (codeASC w) q x) =
      ((DmatInt w (q + 1)).map (Int.cast : ℤ → R)).mulVec (chainEquiv R w (q + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, Matrix.mulVec_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, map_smul, Matrix.mulVec_smul]
    congr 1
    ext i
    simp only [chainEquiv, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
      Finsupp.domLCongr_apply, sbdry_single, Matrix.mulVec, dotProduct]
    set j : Fin (KqList w.1 w.2 (q + 1)).length := (KqEquivSimp w (q + 1)).symm σ
    have hσj : KqEquivSimp w (q + 1) j = σ := (KqEquivSimp w (q + 1)).apply_symm_apply σ
    have hsingle : ∀ x, (Finsupp.domCongr (KqEquivSimp w (q + 1)).symm (Finsupp.single σ (1 : R))) x =
        Finsupp.single j (1 : R) x := fun x => by
      simp [Finsupp.domCongr_apply, Finsupp.single_apply, j]
    have hrhs : ∑ x : Fin (KqList w.1 w.2 (q + 1)).length,
        (DmatInt w (q + 1)).map (Int.cast : ℤ → R) i x *
        (Finsupp.domCongr (KqEquivSimp w (q + 1)).symm (Finsupp.single σ (1 : R))) x =
        (DmatInt w (q + 1) i j : R) := by
      calc ∑ x : Fin (KqList w.1 w.2 (q + 1)).length,
            (DmatInt w (q + 1)).map (Int.cast : ℤ → R) i x *
            (Finsupp.domCongr (KqEquivSimp w (q + 1)).symm (Finsupp.single σ (1 : R))) x
          = ∑ x : Fin (KqList w.1 w.2 (q + 1)).length,
              (DmatInt w (q + 1) i x : R) * (Finsupp.single j (1 : R) x) :=
            Finset.sum_congr rfl fun x _ => by
              change (DmatInt w (q + 1) i x : R) * _ = _
              rw [hsingle x]
        _ = (DmatInt w (q + 1) i j : R) := by simp [Finsupp.single_apply]
    rw [hrhs, DmatInt_succ_apply, Int.cast_sum]
    change (∑ k : Fin (q + 2), (-1 : R) ^ k.val • Finsupp.single (simpFace (codeASC w) σ k) (1 : R))
        (KqEquivSimp w q i) = _
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hσj]
    split_ifs with h
    · simp [h]
    · simp [h]

noncomputable def simpAug (R : Type) [CommRing R] (w : TriangulationCode) :
    (SCx R (codeASC w)).X 0 →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ => (1 : R))

lemma simpAug_sbdry (R : Type) [CommRing R] (w : TriangulationCode)
    (y : (SCx R (codeASC w)).X 1) : simpAug R w (sbdry R (codeASC w) 0 y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, sbdry_single, Fin.sum_univ_two]; simp [simpAug]

lemma chainEquiv_simpAug (R : Type) [CommRing R] (w : TriangulationCode)
    (x : (SCx R (codeASC w)).X 0) :
    (fun (_ : Fin 1) => simpAug R w x) =
      ((DmatInt w 0).map (Int.cast : ℤ → R)).mulVec (chainEquiv R w 0 x) := by
  ext i
  induction x using Finsupp.induction_linear with
  | zero => simp [Matrix.mulVec]
  | add a b ha hb => simp [map_add, Matrix.mulVec_add, ha, hb]
  | single σ c =>
    rw [show Finsupp.single σ c = c • Finsupp.single σ 1 by simp,
      map_smul, map_smul, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [simpAug, Finsupp.linearCombination_single, one_smul,
      Matrix.mulVec, dotProduct, Matrix.map_apply, DmatInt_zero_apply, Int.cast_one, one_mul]
    set j : Fin (KqList w.1 w.2 0).length := (KqEquivSimp w 0).symm σ
    change (1 : R) = ∑ j' : Fin (KqList w.1 w.2 0).length,
      (Finsupp.equivMapDomain (KqEquivSimp w 0).symm (Finsupp.single σ (1 : R))) j'
    have hsingle : ∀ j', (Finsupp.equivMapDomain (KqEquivSimp w 0).symm (Finsupp.single σ (1 : R))) j' =
        if j' = j then (1 : R) else 0 := fun j' => by
      simp [Finsupp.single_apply, Equiv.eq_symm_apply, j, eq_comm]
    simp_rw [hsingle]; simp

/-! ### 5d. Linking `HasHomology`, `maxRankList`, `minorsGcdList`, and `acFun` -/

lemma getD_incList_eq_emb {a k : ℕ} (i : Fin (incLists a k).length) (u : Fin k) :
    ((incLists a k)[i.val]).getD u.val 0 = (incListEquivEmb a k i u).val := by
  have hlen := ((mem_incLists_iff a k (incLists a k)[i.val]).mp (List.getElem_mem i.isLt)).1
  rw [List.getD_eq_getElem _ _ (by omega)]
  rfl

lemma maxRankList_eq_finrank (w : TriangulationCode) (q : ℕ) :
    let a := if q = 0 then 1 else (KqList w.1 w.2 (q - 1)).length
    let b := (KqList w.1 w.2 q).length
    maxRankList (Dmat w.1 w.2 q) a b =
      Module.finrank ℚ (LinearMap.range ((DmatInt w q).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  intro a b
  have ⟨hmax_le, h_ex⟩ := finrank_eq_max_minor (DmatInt w q)
  set r := Module.finrank ℚ (LinearMap.range ((DmatInt w q).map (Int.cast : ℤ → ℚ)).mulVecLin)
  obtain ⟨I₀, J₀, hdet₀⟩ : ∃ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b), ((DmatInt w q).submatrix I J).det ≠ 0 := h_ex
  have hhas_iff : ∀ k : ℕ,
      anyBool (incLists a k) (fun I =>
        anyBool (incLists b k) (fun J => decide ((detSub (Dmat w.1 w.2 q) I J).2 ≠ 0))) = true ↔
      ∃ (I : Fin k ↪o Fin a) (J : Fin k ↪o Fin b), ((DmatInt w q).submatrix I J).det ≠ 0 := by
    intro k
    simp only [anyBool_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨IL, hIL, JL, hJL, hne⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hIL
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hJL
      refine ⟨incListEquivEmb a k ⟨i, hi⟩, incListEquivEmb b k ⟨j, hj⟩, ?_⟩
      have hdet := sintToInt_detSub_eq_det k
        (fun u v => if h' : u < k ∧ v < k then
          DmatInt w q (incListEquivEmb a k ⟨i, hi⟩ ⟨u, h'.1⟩)
                      (incListEquivEmb b k ⟨j, hj⟩ ⟨v, h'.2⟩) else 0)
        (Dmat w.1 w.2 q) (incLists a k)[i] (incLists b k)[j]
        ((mem_incLists_iff a k _).mp hIL).1 ((mem_incLists_iff b k _).mp hJL).1
        (fun u v => by
          have hu := getD_incList_eq_emb (⟨i, hi⟩ : Fin (incLists a k).length) u
          have hv := getD_incList_eq_emb (⟨j, hj⟩ : Fin (incLists b k).length) v
          simp only [u.isLt, v.isLt, and_self, ↓reduceDIte, DmatInt, hu, hv])
      have hnz : sintToInt (detSub (Dmat w.1 w.2 q) (incLists a k)[i] (incLists b k)[j]) ≠ 0 :=
        (sint_ne_zero_iff _).mpr hne
      rw [hdet] at hnz
      intro h0; apply hnz; convert h0 using 2; ext u v; simp
    · rintro ⟨I, J, hne⟩
      let i := (incListEquivEmb a k).symm I
      let j := (incListEquivEmb b k).symm J
      refine ⟨(incLists a k)[i.val], List.getElem_mem _, (incLists b k)[j.val], List.getElem_mem _, ?_⟩
      rw [← sint_ne_zero_iff]
      have hdet := sintToInt_detSub_eq_det k
        (fun u v => if h : u < k ∧ v < k then DmatInt w q (I ⟨u, h.1⟩) (J ⟨v, h.2⟩) else 0)
        (Dmat w.1 w.2 q) (incLists a k)[i.val] (incLists b k)[j.val]
        ((mem_incLists_iff a k _).mp (List.getElem_mem _)).1
        ((mem_incLists_iff b k _).mp (List.getElem_mem _)).1
        (fun u v => by
          have hi_eq : incListEquivEmb a k i = I := (incListEquivEmb a k).apply_symm_apply I
          have hj_eq : incListEquivEmb b k j = J := (incListEquivEmb b k).apply_symm_apply J
          have hu := getD_incList_eq_emb i u
          have hv := getD_incList_eq_emb j v
          simp only [u.isLt, v.isLt, and_self, ↓reduceDIte, DmatInt, hu, hv, hi_eq, hj_eq])
      rw [hdet]
      convert hne using 2
      ext u v; simp
  have hr_le : r ≤ min a b :=
    le_min (by simpa using Fintype.card_le_of_injective I₀ I₀.injective)
           (by simpa using Fintype.card_le_of_injective J₀ J₀.injective)
  have haux : ∀ k : ℕ,
      let acc := (List.range k).foldl (fun acc t =>
        if anyBool (incLists a t) (fun I =>
             anyBool (incLists b t) (fun J => decide ((detSub (Dmat w.1 w.2 q) I J).2 ≠ 0)))
        then t else acc) 0
      acc ≤ r ∧ (∀ t, t < k → t ≤ r → (t = r → acc = r)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hcond : anyBool (incLists a k) (fun I =>
          anyBool (incLists b k) (fun J => decide ((detSub (Dmat w.1 w.2 q) I J).2 ≠ 0))) = true
      · rw [if_pos hcond]
        obtain ⟨I, J, hdet⟩ := (hhas_iff k).mp hcond
        exact ⟨hmax_le k I J hdet, fun t ht htr ht_eq => by subst ht_eq; exact le_antisymm (hmax_le k I J hdet) (by omega)⟩
      · rw [if_neg hcond]
        refine ⟨ih.1, fun t ht htr ht_eq => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
        · exact ih.2 t hlt htr ht_eq
        · subst ht_eq
          exact (hcond ((hhas_iff r).mpr ⟨I₀, J₀, hdet₀⟩)).elim
  have hfinal := haux (min a b + 1)
  exact le_antisymm hfinal.1 (le_of_eq (hfinal.2 r (by omega) le_rfl rfl).symm)

lemma foldl_gcdNat_dvd_iff {α : Type*} (l : List α) (f : α → ℕ) (acc : ℕ) (g : ℕ) :
    g ∣ l.foldl (fun a x => gcdNat a (f x)) acc ↔ g ∣ acc ∧ ∀ x ∈ l, g ∣ f x := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, gcdNat_eq, ih, Nat.dvd_gcd_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

lemma minorsGcdList_eq_one_iff (w : TriangulationCode) (q r : ℕ) :
    let a := if q = 0 then 1 else (KqList w.1 w.2 (q - 1)).length
    let b := (KqList w.1 w.2 q).length
    minorsGcdList (Dmat w.1 w.2 q) a b r = 1 ↔
      ∀ g : ℕ, (∀ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b),
        g ∣ ((DmatInt w q).submatrix I J).det.natAbs) → g = 1 := by
  intro a b
  have hdvd_all : ∀ g : ℕ, g ∣ minorsGcdList (Dmat w.1 w.2 q) a b r ↔
      ∀ (I : Fin r ↪o Fin a) (J : Fin r ↪o Fin b),
        g ∣ ((DmatInt w q).submatrix I J).det.natAbs := by
    intro g
    have houter : ∀ (ls : List (List ℕ)) (acc : ℕ),
        g ∣ ls.foldl (fun g' IL => (incLists b r).foldl (fun g'' JL =>
            gcdNat g'' (detSub (Dmat w.1 w.2 q) IL JL).2) g') acc ↔
        g ∣ acc ∧ ∀ IL ∈ ls, ∀ JL ∈ incLists b r, g ∣ (detSub (Dmat w.1 w.2 q) IL JL).2 := by
      intro ls; induction ls with
      | nil => intro acc; simp
      | cons IL ls ih =>
        intro acc
        simp only [List.foldl_cons, ih, foldl_gcdNat_dvd_iff, List.mem_cons, forall_eq_or_imp, and_assoc]
    unfold minorsGcdList
    rw [houter (incLists a r) 0]
    simp only [dvd_zero, true_and]
    constructor
    · intro h I J
      let i := (incListEquivEmb a r).symm I
      let j := (incListEquivEmb b r).symm J
      have hsub := h (incLists a r)[i.val] (List.getElem_mem _) (incLists b r)[j.val] (List.getElem_mem _)
      have hdet := sintToInt_detSub_eq_det r
        (fun u v => if h' : u < r ∧ v < r then DmatInt w q (I ⟨u, h'.1⟩) (J ⟨v, h'.2⟩) else 0)
        (Dmat w.1 w.2 q) (incLists a r)[i.val] (incLists b r)[j.val]
        ((mem_incLists_iff a r _).mp (List.getElem_mem _)).1
        ((mem_incLists_iff b r _).mp (List.getElem_mem _)).1
        (fun u v => by
          have hi_eq : incListEquivEmb a r i = I := (incListEquivEmb a r).apply_symm_apply I
          have hj_eq : incListEquivEmb b r j = J := (incListEquivEmb b r).apply_symm_apply J
          have hu := getD_incList_eq_emb i u
          have hv := getD_incList_eq_emb j v
          simp only [u.isLt, v.isLt, and_self, ↓reduceDIte, DmatInt, hu, hv, hi_eq, hj_eq])
      rw [← sint_natAbs, hdet] at hsub
      convert hsub using 3
      ext u v; simp
    · intro h IL hIL JL hJL
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hIL
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hJL
      let I := incListEquivEmb a r ⟨i, hi⟩
      let J := incListEquivEmb b r ⟨j, hj⟩
      have hsub := h I J
      have hdet := sintToInt_detSub_eq_det r
        (fun u v => if h' : u < r ∧ v < r then DmatInt w q (I ⟨u, h'.1⟩) (J ⟨v, h'.2⟩) else 0)
        (Dmat w.1 w.2 q) (incLists a r)[i] (incLists b r)[j]
        ((mem_incLists_iff a r _).mp hIL).1 ((mem_incLists_iff b r _).mp hJL).1
        (fun u v => by
          have hu := getD_incList_eq_emb (⟨i, hi⟩ : Fin (incLists a r).length) u
          have hv := getD_incList_eq_emb (⟨j, hj⟩ : Fin (incLists b r).length) v
          simp only [u.isLt, v.isLt, and_self, ↓reduceDIte, DmatInt, hu, hv, I, J])
      rw [← sint_natAbs, hdet]
      convert hsub using 3
      ext u v; simp
  constructor
  · intro h1 g hg
    exact Nat.eq_one_of_dvd_one (h1 ▸ (hdvd_all g).mpr hg)
  · intro h
    exact h _ ((hdvd_all _).mp dvd_rfl)

/-! ### 5e. Exactness characterization for `HasHomology ℚ` and `HasHomology ℤ` -/

lemma hasHomology_iff_exact (R : Type) [CommRing R] [Nontrivial R] (w : TriangulationCode) :
    HasHomology R (realizedSpace w) {0} ↔
      0 < (KqList w.1 w.2 0).length ∧
      LinearMap.ker ((DmatInt w 0).map (Int.cast : ℤ → R)).mulVecLin =
        LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → R)).mulVecLin ∧
      ∀ q < w.1,
        LinearMap.ker ((DmatInt w (q + 1)).map (Int.cast : ℤ → R)).mulVecLin =
          LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → R)).mulVecLin := by
  have hhom_eq : ∀ q, Nonempty (homology R (realizedSpace w) q ≃ₗ[R] (SCx R (codeASC w)).Hom q) :=
    fun q => ⟨homologyRealizedEquiv R w q⟩
  have hker_zero :
      LinearMap.ker (simpAug R w) = LinearMap.range (sbdry R (codeASC w) 0) ↔
      LinearMap.ker ((DmatInt w 0).map (Int.cast : ℤ → R)).mulVecLin =
        LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → R)).mulVecLin := by
    let e0 := chainEquiv R w 0
    let e1 := chainEquiv R w 1
    constructor
    · intro h; ext v; constructor
      · intro hv
        have hx : simpAug R w (e0.symm v) = 0 := by
          have := congrFun (chainEquiv_simpAug R w (e0.symm v)) ⟨0, by simp⟩
          rw [e0.apply_symm_apply] at this
          exact this.trans (congrFun hv ⟨0, by simp⟩)
        obtain ⟨y, hy⟩ := (Submodule.ext_iff.mp h (e0.symm v)).mp hx
        refine ⟨e1 y, ?_⟩
        change ((DmatInt w (0 + 1)).map (Int.cast : ℤ → R)).mulVec (e1 y) = v
        rw [← chainEquiv_sbdry R w 0 y, hy, e0.apply_symm_apply]
      · rintro ⟨u, rfl⟩
        ext i; change ((DmatInt w 0).map Int.cast).mulVec (((DmatInt w 1).map Int.cast).mulVec u) i = 0
        rw [← e1.apply_symm_apply u, ← chainEquiv_sbdry R w 0 (e1.symm u),
            ← chainEquiv_simpAug R w (sbdry R (codeASC w) 0 (e1.symm u))]
        exact simpAug_sbdry R w (e1.symm u)
    · intro h; ext x; constructor
      · intro hx
        have hv : ((DmatInt w 0).map (Int.cast : ℤ → R)).mulVecLin (e0 x) = 0 := by
          change ((DmatInt w 0).map Int.cast).mulVec (e0 x) = 0
          rw [← chainEquiv_simpAug R w x]; ext _; exact hx
        obtain ⟨u, hu⟩ := (Submodule.ext_iff.mp h (e0 x)).mp hv
        refine ⟨e1.symm u, e0.injective ?_⟩
        rw [chainEquiv_sbdry R w 0 (e1.symm u), e1.apply_symm_apply]; exact hu
      · rintro ⟨y, rfl⟩; exact simpAug_sbdry R w y
  have hker_succ : ∀ q : ℕ,
      LinearMap.ker (sbdry R (codeASC w) q) = LinearMap.range (sbdry R (codeASC w) (q + 1)) ↔
      LinearMap.ker ((DmatInt w (q + 1)).map (Int.cast : ℤ → R)).mulVecLin =
        LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → R)).mulVecLin := by
    intro q
    let eq := chainEquiv R w q
    let eq1 := chainEquiv R w (q + 1)
    let eq2 := chainEquiv R w (q + 2)
    constructor
    · intro h; ext v; constructor
      · intro hv
        have hx : sbdry R (codeASC w) q (eq1.symm v) = 0 := eq.injective (by
          rw [chainEquiv_sbdry R w q (eq1.symm v), eq1.apply_symm_apply, map_zero]; exact hv)
        obtain ⟨y, hy⟩ := (Submodule.ext_iff.mp h (eq1.symm v)).mp hx
        refine ⟨eq2 y, ?_⟩
        change ((DmatInt w (q + 1 + 1)).map (Int.cast : ℤ → R)).mulVec (eq2 y) = v
        rw [← chainEquiv_sbdry R w (q + 1) y, hy, eq1.apply_symm_apply]
      · rintro ⟨u, rfl⟩
        change ((DmatInt w (q + 1)).map Int.cast).mulVec (((DmatInt w (q + 2)).map Int.cast).mulVec u) = 0
        rw [← eq2.apply_symm_apply u, ← chainEquiv_sbdry R w (q + 1) (eq2.symm u),
            ← chainEquiv_sbdry R w q (sbdry R (codeASC w) (q + 1) (eq2.symm u)),
            sbdry_sbdry, map_zero]
        rfl
    · intro h; ext x; constructor
      · intro hx
        have hv : ((DmatInt w (q + 1)).map (Int.cast : ℤ → R)).mulVecLin (eq1 x) = 0 := by
          change ((DmatInt w (q + 1)).map Int.cast).mulVec (eq1 x) = 0
          rw [← chainEquiv_sbdry R w q x, hx, map_zero]
          rfl
        obtain ⟨u, hu⟩ := (Submodule.ext_iff.mp h (eq1 x)).mp hv
        refine ⟨eq2.symm u, eq1.injective ?_⟩
        rw [chainEquiv_sbdry R w (q + 1) (eq2.symm u), eq2.apply_symm_apply]; exact hu
      · rintro ⟨y, rfl⟩; exact sbdry_sbdry R (codeASC w) q y
  constructor
  · intro h
    obtain ⟨eH0⟩ := (h 0).1 (by simp)
    let e0 : (SCx R (codeASC w)).Hom 0 ≃ₗ[R] R := (homologyRealizedEquiv R w 0).symm.trans eH0
    have hm0 : 0 < (KqList w.1 w.2 0).length := by
      by_contra h0
      have hemp : (KqList w.1 w.2 0).length = 0 := by omega
      have : Subsingleton (Fin (KqList w.1 w.2 0).length → R) :=
        subsingleton_iff.mpr fun _ _ => funext fun i => (Nat.not_lt_zero i.val (by have := i.isLt; omega)).elim
      have hsub : Subsingleton ((SCx R (codeASC w)).X 0) :=
        (chainEquiv R w 0).toEquiv.subsingleton
      have hsubH : Subsingleton ((SCx R (codeASC w)).Hom 0) :=
        subsingleton_iff.mpr fun a b => by
          obtain ⟨za, _, rfl⟩ := (SCx R (codeASC w)).mkHom_surj 0 a
          obtain ⟨zb, _, rfl⟩ := (SCx R (codeASC w)).mkHom_surj 0 b
          rw [Subsingleton.elim za zb]
      have hsubR : Subsingleton R := e0.symm.toEquiv.subsingleton
      exact not_subsingleton R hsubR
    -- `simpAug` descends to a surjective `φ : H_0 →ₗ R`; since `φ ∘ e0.symm : R →ₗ R` is surjective,
    -- it is multiplication by a unit, hence injective!
    let φ : (SCx R (codeASC w)).Hom 0 →ₗ[R] R :=
      Submodule.liftQ _ ((simpAug R w).comp ((SCx R (codeASC w)).cycles 0).subtype)
        (by
          rintro ⟨z, _⟩ ⟨y, hy⟩
          have hy' : sbdry R (codeASC w) 0 y = z := hy
          change simpAug R w z = 0; rw [← hy']; exact simpAug_sbdry R w y)
    have hφ_surj : Function.Surjective φ := fun r => by
      let v0 : Simp (codeASC w) 0 := KqEquivSimp w 0 ⟨0, hm0⟩
      refine ⟨(SCx R (codeASC w)).mkHom (Finsupp.single v0 r) trivial, ?_⟩
      change simpAug R w (Finsupp.single v0 r) = r
      simp [simpAug]
    let ψ : R →ₗ[R] R := φ.comp e0.symm.toLinearMap
    have hψ_surj : Function.Surjective ψ := hφ_surj.comp e0.symm.surjective
    obtain ⟨y, hy⟩ := hψ_surj 1
    have hψ_mul : ∀ x : R, ψ x = ψ 1 * x := fun x => by
      have := ψ.map_smul x (1 : R)
      simp only [smul_eq_mul, mul_one] at this
      rw [this, mul_comm]
    have hψ_inj : Function.Injective ψ := fun a b hab => by
      have hy' : ψ 1 * y = 1 := (hψ_mul y).symm.trans hy
      calc a = a * 1 := (mul_one a).symm
        _ = a * (ψ 1 * y) := by rw [hy']
        _ = y * (ψ 1 * a) := by ring
        _ = y * ψ a := by rw [← hψ_mul]
        _ = y * ψ b := by rw [hab]
        _ = y * (ψ 1 * b) := by rw [hψ_mul]
        _ = b * (ψ 1 * y) := by ring
        _ = b := by rw [hy', mul_one]
    have hφ_inj : Function.Injective φ := by
      have heq : φ = ψ.comp e0.toLinearMap := LinearMap.ext fun x => by simp [ψ]
      rw [heq]; exact hψ_inj.comp e0.injective
    have hex0 : LinearMap.ker (simpAug R w) = LinearMap.range (sbdry R (codeASC w) 0) := by
      ext x; constructor
      · intro hx
        have hmk : (SCx R (codeASC w)).mkHom x trivial = 0 :=
          hφ_inj (by change simpAug R w x = 0; exact hx)
        exact (ChCpx.mkHom_eq_zero_iff (SCx R (codeASC w)) x trivial).mp hmk
      · rintro ⟨y, rfl⟩; exact simpAug_sbdry R w y
    refine ⟨hm0, hker_zero.mp hex0, fun q _ => (hker_succ q).mp ?_⟩
    have hsubH : Subsingleton ((SCx R (codeASC w)).Hom (q + 1)) :=
      (homologyRealizedEquiv R w (q + 1)).symm.toEquiv.subsingleton_congr.mpr
        ((h (q + 1)).2 (by simp))
    ext x; constructor
    · intro hx
      have hmk : (SCx R (codeASC w)).mkHom x hx = 0 := Subsingleton.elim _ _
      exact (ChCpx.mkHom_eq_zero_iff (SCx R (codeASC w)) x hx).mp hmk
    · rintro ⟨y, rfl⟩; exact sbdry_sbdry R (codeASC w) q y
  · rintro ⟨hm0, hex0, hexS⟩
    have hex0' := hker_zero.mpr hex0
    intro i; constructor
    · intro hi
      have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
      subst hi0
      let φ : (SCx R (codeASC w)).Hom 0 →ₗ[R] R :=
        Submodule.liftQ _ ((simpAug R w).comp ((SCx R (codeASC w)).cycles 0).subtype)
          (by
            rintro ⟨z, _⟩ ⟨y, hy⟩
            have hy' : sbdry R (codeASC w) 0 y = z := hy
            change simpAug R w z = 0; rw [← hy']; exact simpAug_sbdry R w y)
      have hφ_bij : Function.Bijective φ := by
        constructor
        · rw [injective_iff_map_eq_zero]; intro α hα
          obtain ⟨z, _, rfl⟩ := (SCx R (codeASC w)).mkHom_surj 0 α
          rw [ChCpx.mkHom_eq_zero_iff]
          exact (Submodule.ext_iff.mp hex0' z).mp hα
        · intro r
          let v0 : Simp (codeASC w) 0 := KqEquivSimp w 0 ⟨0, hm0⟩
          refine ⟨(SCx R (codeASC w)).mkHom (Finsupp.single v0 r) trivial, ?_⟩
          change simpAug R w (Finsupp.single v0 r) = r; simp [simpAug]
      exact ⟨(homologyRealizedEquiv R w 0).trans (LinearEquiv.ofBijective φ hφ_bij)⟩
    · intro hi
      have hpos : 0 < i := Nat.pos_of_ne_zero (fun h0 => hi (by simp [h0]))
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hsubH : Subsingleton ((SCx R (codeASC w)).Hom (q + 1)) := by
        refine subsingleton_iff.mpr fun a b => ?_
        suffices ∀ γ : (SCx R (codeASC w)).Hom (q + 1), γ = 0 by rw [this a, this b]
        intro γ
        obtain ⟨z, hz, rfl⟩ := (SCx R (codeASC w)).mkHom_surj (q + 1) γ
        rw [ChCpx.mkHom_eq_zero_iff]
        by_cases hqw : q < w.1
        · exact (Submodule.ext_iff.mp ((hker_succ q).mpr (hexS q hqw)) z).mp hz
        · have hzero : z = 0 := by
            ext σ
            have hle : q + 1 < w.1 := by simpa using Fintype.card_le_of_injective σ.1 σ.1.injective
            omega
          rw [hzero]; exact Submodule.zero_mem _
      exact (homologyRealizedEquiv R w (q + 1)).toEquiv.subsingleton_congr.mpr hsubH

lemma DmatInt_comp_zero (R : Type) [CommRing R] (w : TriangulationCode)
    (u : Fin (KqList w.1 w.2 1).length → R) :
    ((DmatInt w 0).map (Int.cast : ℤ → R)).mulVecLin
      (((DmatInt w 1).map (Int.cast : ℤ → R)).mulVecLin u) = 0 := by
  ext i
  change ((DmatInt w 0).map (Int.cast : ℤ → R)).mulVec
    (((DmatInt w 1).map (Int.cast : ℤ → R)).mulVec u) i = 0
  rw [← (chainEquiv R w 1).apply_symm_apply u, ← chainEquiv_sbdry R w 0 _,
      ← chainEquiv_simpAug R w _, simpAug_sbdry]

lemma DmatInt_comp_succ (R : Type) [CommRing R] (w : TriangulationCode) (q : ℕ)
    (u : Fin (KqList w.1 w.2 (q + 2)).length → R) :
    ((DmatInt w (q + 1)).map (Int.cast : ℤ → R)).mulVecLin
      (((DmatInt w (q + 2)).map (Int.cast : ℤ → R)).mulVecLin u) = 0 := by
  change ((DmatInt w (q + 1)).map (Int.cast : ℤ → R)).mulVec
    (((DmatInt w (q + 2)).map (Int.cast : ℤ → R)).mulVec u) = 0
  rw [← (chainEquiv R w (q + 2)).apply_symm_apply u, ← chainEquiv_sbdry R w (q + 1) _,
      ← chainEquiv_sbdry R w q _, sbdry_sbdry, map_zero]
  rfl

lemma exact_Q_iff (w : TriangulationCode) :
    HasHomology ℚ (realizedSpace w) {0} ↔
      0 < (KqList w.1 w.2 0).length ∧
      Module.finrank ℚ (LinearMap.range ((DmatInt w 0).map (Int.cast : ℤ → ℚ)).mulVecLin) = 1 ∧
      ∀ q < w.1,
        Module.finrank ℚ (LinearMap.range ((DmatInt w (q + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin) +
        Module.finrank ℚ (LinearMap.range ((DmatInt w q).map (Int.cast : ℤ → ℚ)).mulVecLin) =
          (KqList w.1 w.2 q).length := by
  rw [hasHomology_iff_exact ℚ w]
  have hle_ker_zero : LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVecLin ≤
      LinearMap.ker ((DmatInt w 0).map (Int.cast : ℤ → ℚ)).mulVecLin := by
    rintro _ ⟨u, rfl⟩; exact DmatInt_comp_zero ℚ w u
  have hle_ker_succ : ∀ q, LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVecLin ≤
      LinearMap.ker ((DmatInt w (q + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin := by
    intro q; rintro _ ⟨u, rfl⟩; exact DmatInt_comp_succ ℚ w q u
  have hnull : ∀ k,
      Module.finrank ℚ (LinearMap.range ((DmatInt w k).map (Int.cast : ℤ → ℚ)).mulVecLin) +
      Module.finrank ℚ (LinearMap.ker ((DmatInt w k).map (Int.cast : ℤ → ℚ)).mulVecLin) =
        (KqList w.1 w.2 k).length := fun k => by
    have h := LinearMap.finrank_range_add_finrank_ker
      ((DmatInt w k).map (Int.cast : ℤ → ℚ)).mulVecLin
    rw [Module.finrank_fin_fun] at h; exact h
  constructor
  · rintro ⟨hm0, hex0, hexS⟩
    have hr0 : Module.finrank ℚ (LinearMap.range ((DmatInt w 0).map (Int.cast : ℤ → ℚ)).mulVecLin) = 1 := by
      have htop : LinearMap.range ((DmatInt w 0).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ :=
        eq_top_iff.mpr fun v _ => ⟨Pi.single ⟨0, hm0⟩ (v ⟨0, by simp⟩), funext fun i => by
          have hi : i = ⟨0, by simp⟩ := Fin.ext (by
            have hlt : i.val < 1 := by simp
            change i.val = 0; omega)
          rw [hi]
          simp [Matrix.mulVec, dotProduct, DmatInt_zero_apply, Pi.single_apply]⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]; simp
    refine ⟨hm0, hr0, fun q hq => ?_⟩
    cases q with
    | zero =>
      have hn := hnull 0
      rw [hex0] at hn
      rw [add_comm]
      exact (congrArg (_ + ·) (by congr!)).trans hn
    | succ q' =>
      have hn := hnull (q' + 1)
      rw [hexS q' (by omega)] at hn
      have hfr_eq : ∀ a b : ℕ, a = b →
          Module.finrank ℚ (LinearMap.range ((DmatInt w a).map (Int.cast : ℤ → ℚ)).mulVecLin) =
          Module.finrank ℚ (LinearMap.range ((DmatInt w b).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
        rintro a _ rfl; rfl
      rw [add_comm]
      exact (congrArg (_ + ·) (hfr_eq (q' + 1 + 1) (q' + 2) rfl)).trans hn
  · rintro ⟨hm0, _, hr⟩
    refine ⟨hm0, ?_, fun q hq => ?_⟩
    · have hn := hnull 0
      have h0 := hr 0 (by
        by_contra h0; have hw0 : w.1 = 0 := by omega
        obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hm0)
        have hm := (mem_KqList_iff w 0 s0).mp hs0
        obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < s0.length))
        have := hm.2.2.1 v0 hv0
        omega)
      have hfeq : Module.finrank ℚ (LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVecLin) =
          Module.finrank ℚ (LinearMap.ker ((DmatInt w 0).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
        rw [add_comm] at hn
        have : Module.finrank ℚ (LinearMap.range ((DmatInt w (0 + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin) =
               Module.finrank ℚ (LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
          congr!
        omega
      exact (Submodule.eq_of_le_of_finrank_eq (hle_ker_zero) hfeq).symm
    · have hn := hnull (q + 1)
      by_cases hq' : q + 1 < w.1
      · have hstep := hr (q + 1) hq'
        have hfeq : Module.finrank ℚ (LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVecLin) =
            Module.finrank ℚ (LinearMap.ker ((DmatInt w (q + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
          rw [add_comm] at hn
          have : Module.finrank ℚ (LinearMap.range ((DmatInt w (q + 1 + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin) =
                 Module.finrank ℚ (LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
            congr!
          omega
        have hle_eq : ∀ {n : ℕ} (p r : Submodule ℚ (Fin n → ℚ)),
            p ≤ r → Module.finrank ℚ p = Module.finrank ℚ r → p = r :=
          fun _ _ hle hfr => Submodule.eq_of_le_of_finrank_eq hle hfr
        exact (hle_eq _ _ (hle_ker_succ q) hfeq).symm
      · have h0_len : (KqList w.1 w.2 (q + 1)).length = 0 := by
          by_contra hne
          obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hne))
          have hm := (mem_KqList_iff w (q + 1) s0).mp hs0
          have hsub : s0.toFinset ⊆ Finset.range w.1 := fun v hv =>
            Finset.mem_range.mpr (hm.2.2.1 v (List.mem_toFinset.mp hv))
          have hc := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hm.2.1.nodup, hm.1, Finset.card_range] at hc; omega
        have : Subsingleton (Fin (KqList w.1 w.2 (q + 1)).length → ℚ) := by
          rw [h0_len]; infer_instance
        exact Subsingleton.elim _ _

lemma mem_range_rat_of_exact_int {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (Dp : Matrix (Fin c) (Fin a) ℤ)
    (hex : LinearMap.ker Dp.mulVecLin = LinearMap.range D.mulVecLin)
    (y : Fin a → ℚ) (hy : (Dp.map (Int.cast : ℤ → ℚ)).mulVecLin y = 0) :
    y ∈ LinearMap.range (D.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  let d : ℕ := ∏ i : Fin a, (y i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (y i).pos
  let yZ : Fin a → ℤ := fun i => (y i).num * ((d / (y i).den : ℕ) : ℤ)
  have hyZ_cast : ∀ i : Fin a, (yZ i : ℚ) = (d : ℚ) * y i := fun i => by
    have hdvd : (y i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hnum := Rat.mul_den_eq_num (y i)
    have hd_eq : ((d / (y i).den : ℕ) : ℚ) * (y i).den = d := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    simp only [yZ, Int.cast_mul, Int.cast_natCast]
    rw [← hnum]
    calc (y i * (y i).den) * ((d / (y i).den : ℕ) : ℚ)
        = (((d / (y i).den : ℕ) : ℚ) * (y i).den) * y i := by ring
      _ = (d : ℚ) * y i := by rw [hd_eq]
  have hyZ_ker : Dp.mulVecLin yZ = 0 := funext fun k => Int.cast_injective (α := ℚ) (by
    have h1 : ((Dp.mulVec yZ k : ℤ) : ℚ) = (d : ℚ) * ((Dp.map (Int.cast : ℤ → ℚ)).mulVec y k) := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hyZ_cast, Matrix.map_apply]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    change ((Dp.mulVec yZ k : ℤ) : ℚ) = 0
    rw [h1, show (Dp.map (Int.cast : ℤ → ℚ)).mulVec y k = 0 from congrFun hy k, mul_zero])
  obtain ⟨uZ, huZ⟩ := (Submodule.ext_iff.mp hex yZ).mp hyZ_ker
  refine ⟨fun j => (uZ j : ℚ) / (d : ℚ), funext fun i => ?_⟩
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have h1 : ((D.mulVec uZ i : ℤ) : ℚ) = (d : ℚ) * y i := by
    rw [show D.mulVec uZ i = yZ i from congrFun huZ i, hyZ_cast i]
  change ∑ j : Fin b, (D i j : ℚ) * ((uZ j : ℚ) / (d : ℚ)) = y i
  rw [show ∑ j : Fin b, (D i j : ℚ) * ((uZ j : ℚ) / (d : ℚ)) =
      (∑ j : Fin b, (D i j : ℚ) * (uZ j : ℚ)) / (d : ℚ) by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring]
  have hsum_eq : ∑ j : Fin b, (D i j : ℚ) * (uZ j : ℚ) = ((D.mulVec uZ i : ℤ) : ℚ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsum_eq, h1, mul_div_cancel_left₀ _ hd_ne]

lemma acFun_false_iff (w : TriangulationCode) :
    acFun (false, w) = true ↔ HasHomology ℤ (realizedSpace w) {0} := by
  have hm_get : ∀ q ≤ w.1,
      ((List.range (w.1 + 1)).map fun t => (KqList w.1 w.2 t).length).getD q 0 =
        (KqList w.1 w.2 q).length := fun q hq => by
    simp [List.length_map, List.length_range, hq]
  have hr_get : ∀ q ≤ w.1,
      let ms := (List.range (w.1 + 1)).map fun t => (KqList w.1 w.2 t).length
      ((List.range (w.1 + 1)).map fun t =>
        maxRankList (Dmat w.1 w.2 t) (if t = 0 then 1 else ms.getD (t - 1) 0) (ms.getD t 0)).getD q 0 =
      Module.finrank ℚ (LinearMap.range ((DmatInt w q).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
    intro q hq ms
    rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
    have ha : (if q = 0 then 1 else ms.getD (q - 1) 0) =
        if q = 0 then 1 else (KqList w.1 w.2 (q - 1)).length := by
      split_ifs with h0; rfl; exact hm_get (q - 1) (by omega)
    rw [ha, hm_get q hq]
    exact maxRankList_eq_finrank w q
  have hac_iff : acFun (false, w) = true ↔
      HasHomology ℚ (realizedSpace w) {0} ∧
      ∀ k < w.1,
        Module.finrank ℚ (LinearMap.range ((DmatInt w (k + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin) = 0 ∨
        minorsGcdList (Dmat w.1 w.2 (k + 1)) (KqList w.1 w.2 k).length
          (KqList w.1 w.2 (k + 1)).length
          (Module.finrank ℚ (LinearMap.range ((DmatInt w (k + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin)) = 1 := by
    unfold acFun
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, allBool_eq_true_iff,
      List.mem_range, Bool.or_eq_true]
    rw [exact_Q_iff w]
    simp only [hm_get 0 (Nat.zero_le _), hr_get 0 (Nat.zero_le _)]
    constructor
    · rintro ⟨⟨⟨hm0, hr0⟩, hrat⟩, hint⟩
      refine ⟨⟨hm0, hr0, fun q hq => ?_⟩, fun k hk => ?_⟩
      · have := hrat q hq
        rw [hr_get (q + 1) (by omega), hr_get q (by omega), hm_get q (by omega)] at this
        exact this
      · have := hint k hk
        rw [hr_get (k + 1) (by omega), hm_get k (by omega), hm_get (k + 1) (by omega)] at this
        exact this
    · rintro ⟨⟨hm0, hr0, hrat⟩, hint⟩
      refine ⟨⟨⟨hm0, hr0⟩, fun q hq => ?_⟩, fun k hk => ?_⟩
      · rw [hr_get (q + 1) (by omega), hr_get q (by omega), hm_get q (by omega)]
        exact hrat q hq
      · rw [hr_get (k + 1) (by omega), hm_get k (by omega), hm_get (k + 1) (by omega)]
        exact hint k hk
  rw [hac_iff, hasHomology_iff_exact ℤ w]
  have hcast_id : ∀ q, (DmatInt w q).map (Int.cast : ℤ → ℤ) = DmatInt w q := fun q => by
    ext i j; simp
  have hcomp_zero : ∀ u, (DmatInt w 0).mulVec ((DmatInt w 1).mulVec u) = 0 := fun u => by
    have h := DmatInt_comp_zero ℤ w u
    rw [hcast_id 0, hcast_id 1] at h
    exact h
  have hcomp_succ : ∀ q u, (DmatInt w (q + 1)).mulVec ((DmatInt w (q + 2)).mulVec u) = 0 := fun q u => by
    have h := DmatInt_comp_succ ℤ w q u
    rw [hcast_id (q + 1), hcast_id (q + 2)] at h
    exact h
  simp only [hcast_id]
  constructor
  · rintro ⟨hQ, hgcd⟩
    rw [hasHomology_iff_exact ℚ w] at hQ
    obtain ⟨hm0, hQ0, hQS⟩ := hQ
    have hD0_le : LinearMap.range (DmatInt w 1).mulVecLin ≤ LinearMap.ker (DmatInt w 0).mulVecLin := by
      rintro _ ⟨u, rfl⟩; exact hcomp_zero u
    have hDS_le : ∀ q, LinearMap.range (DmatInt w (q + 2)).mulVecLin ≤ LinearMap.ker (DmatInt w (q + 1)).mulVecLin := by
      intro q; rintro _ ⟨u, rfl⟩; exact hcomp_succ q u
    refine ⟨hm0, le_antisymm ?_ hD0_le, fun q hq => le_antisymm ?_ (hDS_le q)⟩
    · intro x hx
      have hxQ : ∃ y, ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVec y = fun i => (x i : ℚ) := by
        have hkx : ((DmatInt w 0).map (Int.cast : ℤ → ℚ)).mulVecLin (fun i => (x i : ℚ)) = 0 := by
          ext i
          have := congrArg (Int.cast : ℤ → ℚ) (congrFun hx i)
          simpa [Matrix.mulVec, dotProduct] using this
        exact (Submodule.ext_iff.mp hQ0 (fun i => (x i : ℚ))).mp hkx
      by_cases hw0 : w.1 = 0
      · have h0_len : (KqList w.1 w.2 0).length = 0 := by
          by_contra hne
          obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hne))
          have hm := (mem_KqList_iff w 0 s0).mp hs0
          obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < s0.length))
          have := hm.2.2.1 v0 hv0; omega
        omega
      · by_cases hr0 : Module.finrank ℚ (LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVecLin) = 0
        · obtain ⟨y, hy⟩ := hxQ
          have h0y : ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVecLin y = 0 := by
            have : Subsingleton (LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVecLin) :=
              Module.finrank_zero_iff.mp hr0
            exact congrArg Subtype.val
              (Subsingleton.elim (⟨_, ⟨y, rfl⟩⟩ : LinearMap.range ((DmatInt w 1).map (Int.cast : ℤ → ℚ)).mulVecLin) 0)
          have hx0 : x = 0 := funext fun i => Int.cast_injective (α := ℚ) (by
            have := congrFun hy i; rw [show ((DmatInt w 1).map Int.cast).mulVec y i = 0 from congrFun h0y i] at this
            simpa using this.symm)
          rw [hx0]; exact Submodule.zero_mem _
        · rcases hgcd 0 (by omega) with hr0' | hmg1
          · exact (hr0 hr0').elim
          · exact mem_range_int_of_minorsGcd_one (DmatInt w 1) x hxQ _ rfl (Nat.pos_of_ne_zero hr0)
              ((minorsGcdList_eq_one_iff w 1 _).mp hmg1)
    · intro x hx
      have hxQ : ∃ y, ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVec y = fun i => (x i : ℚ) := by
        have hkx : ((DmatInt w (q + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin (fun i => (x i : ℚ)) = 0 := by
          funext i
          have hi : (DmatInt w (q + 1)).mulVec x i = 0 := congrFun hx i
          change ∑ j, ((DmatInt w (q + 1) i j : ℤ) : ℚ) * (x j : ℚ) = 0
          rw [show ∑ j, ((DmatInt w (q + 1) i j : ℤ) : ℚ) * (x j : ℚ) =
              (((DmatInt w (q + 1)).mulVec x i : ℤ) : ℚ) by simp [Matrix.mulVec, dotProduct], hi, Int.cast_zero]
        exact (Submodule.ext_iff.mp (hQS q hq) (fun i => (x i : ℚ))).mp hkx
      by_cases hq1 : q + 1 < w.1
      · by_cases hr0 : Module.finrank ℚ (LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVecLin) = 0
        · obtain ⟨y, hy⟩ := hxQ
          have h0y : ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVecLin y = 0 := by
            have : Subsingleton (LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVecLin) :=
              Module.finrank_zero_iff.mp hr0
            exact congrArg Subtype.val
              (Subsingleton.elim (⟨_, ⟨y, rfl⟩⟩ : LinearMap.range ((DmatInt w (q + 2)).map (Int.cast : ℤ → ℚ)).mulVecLin) 0)
          have hx0 : x = 0 := funext fun i => Int.cast_injective (α := ℚ) (by
            have := congrFun hy i; rw [show ((DmatInt w (q + 2)).map Int.cast).mulVec y i = 0 from congrFun h0y i] at this
            simpa using this.symm)
          rw [hx0]; exact Submodule.zero_mem _
        · rcases hgcd (q + 1) hq1 with hr0' | hmg1
          · exact (hr0 hr0').elim
          · exact mem_range_int_of_minorsGcd_one (DmatInt w (q + 2)) x hxQ _ rfl (Nat.pos_of_ne_zero hr0)
              ((minorsGcdList_eq_one_iff w (q + 2) _).mp hmg1)
      · have h0_len : (KqList w.1 w.2 (q + 1)).length = 0 := by
          by_contra hne
          obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hne))
          have hm := (mem_KqList_iff w (q + 1) s0).mp hs0
          have hsub : s0.toFinset ⊆ Finset.range w.1 := fun v hv =>
            Finset.mem_range.mpr (hm.2.2.1 v (List.mem_toFinset.mp hv))
          have hc := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hm.2.1.nodup, hm.1, Finset.card_range] at hc; omega
        have hx0 : x = 0 := funext fun i => (Nat.not_lt_zero i.val (by rw [← h0_len]; exact i.isLt)).elim
        rw [hx0]; exact Submodule.zero_mem _
  · rintro ⟨hm0, hex0, hexS⟩
    have hQ : HasHomology ℚ (realizedSpace w) {0} := by
      rw [hasHomology_iff_exact ℚ w]
      refine ⟨hm0, ?_, fun q hq => ?_⟩
      · ext y; constructor
        · exact mem_range_rat_of_exact_int (DmatInt w 1) (DmatInt w 0) hex0 y
        · rintro ⟨u, rfl⟩; exact DmatInt_comp_zero ℚ w u
      · ext y; constructor
        · exact mem_range_rat_of_exact_int (DmatInt w (q + 2)) (DmatInt w (q + 1)) (hexS q hq) y
        · rintro ⟨u, rfl⟩; exact DmatInt_comp_succ ℚ w q u
    refine ⟨hQ, fun k hk => ?_⟩
    by_cases hr0 : Module.finrank ℚ (LinearMap.range ((DmatInt w (k + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin) = 0
    · exact Or.inl hr0
    · right
      refine (minorsGcdList_eq_one_iff w (k + 1)
        (Module.finrank ℚ (LinearMap.range ((DmatInt w (k + 1)).map (Int.cast : ℤ → ℚ)).mulVecLin))).mpr ?_
      intro g hg
      cases k with
      | zero =>
        exact minorsGcd_one_of_exact_int (DmatInt w 0) (DmatInt w 1)
          (fun x hx => (Submodule.ext_iff.mp hex0 x).mp hx) hcomp_zero _ rfl g hg
      | succ k' =>
        exact minorsGcd_one_of_exact_int (DmatInt w (k' + 1)) (DmatInt w (k' + 2))
          (fun x hx => (Submodule.ext_iff.mp (hexS k' (by omega)) x).mp hx) (hcomp_succ k') _ rfl g hg

lemma acFun_true_iff (w : TriangulationCode) :
    acFun (true, w) = true ↔ HasHomology ℚ (realizedSpace w) {0} := by
  have hm_get : ∀ q ≤ w.1,
      ((List.range (w.1 + 1)).map fun t => (KqList w.1 w.2 t).length).getD q 0 =
        (KqList w.1 w.2 q).length := fun q hq => by
    simp [List.length_map, List.length_range, hq]
  have hr_get : ∀ q ≤ w.1,
      let ms := (List.range (w.1 + 1)).map fun t => (KqList w.1 w.2 t).length
      ((List.range (w.1 + 1)).map fun t =>
        maxRankList (Dmat w.1 w.2 t) (if t = 0 then 1 else ms.getD (t - 1) 0) (ms.getD t 0)).getD q 0 =
      Module.finrank ℚ (LinearMap.range ((DmatInt w q).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
    intro q hq ms
    rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
    have ha : (if q = 0 then 1 else ms.getD (q - 1) 0) =
        if q = 0 then 1 else (KqList w.1 w.2 (q - 1)).length := by
      split_ifs with h0; rfl; exact hm_get (q - 1) (by omega)
    rw [ha, hm_get q hq]
    exact maxRankList_eq_finrank w q
  unfold acFun
  simp only [Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    allBool_eq_true_iff, List.mem_range]
  rw [exact_Q_iff w]
  simp only [hm_get 0 (Nat.zero_le _), hr_get 0 (Nat.zero_le _)]
  constructor
  · rintro ⟨⟨hm0, hr0⟩, hrat⟩
    refine ⟨hm0, hr0, fun q hq => ?_⟩
    have := hrat q hq
    rw [hr_get (q + 1) (by omega), hr_get q (by omega), hm_get q (by omega)] at this
    exact this
  · rintro ⟨hm0, hr0, hrat⟩
    refine ⟨⟨hm0, hr0⟩, fun q hq => ?_⟩
    rw [hr_get (q + 1) (by omega), hr_get q (by omega), hm_get q (by omega)]
    exact hrat q hq

end H3Bridge

theorem OMA.solution : OMA.R_opg_which_homology_3_spheres_bound_homology_4_balls_R1.H3 :=
  ⟨AlgSec.acFun, AlgSec.primrec_acFun.to_comp,
   H3Bridge.acFun_false_iff, H3Bridge.acFun_true_iff⟩
