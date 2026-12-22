import OMAStatements.S_mo_323719
import Mathlib

-- Problem: mo-323719
-- Upstream: https://mathoverflow.net/questions/323719
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux323719
open OMA.S_mo_323719

theorem allEq {m : ℕ} (a b : Fin (m + 1) →o Fin 1) : a = b :=
  OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)

def symF {V W : Type} (φ ψ : V → W) {n : ℕ} (v : Fin (n + 1) → V)
    (α : Fin (n + 1) →o Fin 2) : Fin (n + 1) → W :=
  fun i => if α i = 0 then φ (v i) else ψ (v i)

theorem symF_zero {V W : Type} (φ ψ : V → W) {n : ℕ} (v : Fin (n + 1) → V) :
    symF φ ψ v (constZero n) = fun i => φ (v i) :=
  funext fun _ => if_pos rfl

theorem symF_one {V W : Type} (φ ψ : V → W) {n : ℕ} (v : Fin (n + 1) → V) :
    symF φ ψ v (constOne n) = fun i => ψ (v i) :=
  funext fun i => if_neg (fun h => absurd (congrArg Fin.val h) Nat.one_ne_zero)

theorem img_sub {V W : Type} [DecidableEq V] [DecidableEq W] (φ ψ : V → W) {n : ℕ}
    (v : Fin (n + 1) → V) (α : Fin (n + 1) →o Fin 2) :
    Finset.univ.image (symF φ ψ v α) ⊆
      (Finset.univ.image v).image φ ∪ (Finset.univ.image v).image ψ := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  show (if α i = 0 then φ (v i) else ψ (v i)) ∈ _
  split_ifs
  · exact Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

def symH {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hc : AreContiguous φ ψ) :
    SSetHom (ssetProd (symSSet K) (deltaSimplex 1)) (symSSet L) where
  app n p := ⟨symF φ.toFun ψ.toFun p.1.1 p.2,
    L.down_closed (hc _ p.1.2) (img_sub φ.toFun ψ.toFun p.1.1 p.2)
      (Finset.univ_nonempty.image _)⟩
  naturality _ _ := Subtype.ext rfl

theorem contig_core {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L)
    (H : SSetHom (ssetProd (symSSet K) (deltaSimplex 1)) (symSSet L))
    (h0 : ∀ n (x : (symSSet K).obj n), H.app n (x, constZero n) = (symSSetMap φ).app n x)
    (h1 : ∀ n (x : (symSSet K).obj n), H.app n (x, constOne n) = (symSSetMap ψ).app n x)
    (σ : Finset V) (hσ : K.simplices σ) (k : ℕ) (g : Fin (k + 1) → V)
    (hg : ∀ j, g j ∈ σ) (hgs : ∀ y ∈ σ, ∃ j, g j = y) :
    L.simplices (σ.image φ.toFun ∪ σ.image ψ.toFun) := by
  let v : Fin (2 * k + 1 + 1) → V := fun i => g ⟨i.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hvK : K.simplices (Finset.univ.image v) :=
    K.down_closed hσ (by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hg _) (Finset.univ_nonempty.image _)
  let α : Fin (2 * k + 1 + 1) →o Fin 2 := ⟨fun i => if i.val ≤ k then 0 else 1, by
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · decide
    · omega
    · exact le_rfl⟩
  let θ0 : Fin (k + 1) →o Fin (2 * k + 1 + 1) :=
    ⟨fun j => ⟨j.val, by have := j.isLt; omega⟩, fun a b h => (show a.val ≤ b.val from h)⟩
  let θ1 : Fin (k + 1) →o Fin (2 * k + 1 + 1) :=
    ⟨fun j => ⟨j.val + (k + 1), by have := j.isLt; omega⟩,
      fun a b h => Nat.add_le_add_right (show a.val ≤ b.val from h) _⟩
  let x : (symSSet K).obj (2 * k + 1) := ⟨v, hvK⟩
  let w := H.app (2 * k + 1) (x, α)
  have hα0 : α.comp θ0 = constZero k := OrderHom.ext _ _ (funext fun j => by
    have := j.isLt
    show (if j.val ≤ k then (0 : Fin 2) else 1) = 0
    rw [if_pos (by omega)])
  have hα1 : α.comp θ1 = constOne k := OrderHom.ext _ _ (funext fun j => by
    show (if j.val + (k + 1) ≤ k then (0 : Fin 2) else 1) = 1
    rw [if_neg (by omega)])
  have key0 : ∀ j, w.1 (θ0 j) = φ.toFun (g j) := by
    intro j
    have hn := H.naturality θ0 (x, α)
    have hp : (ssetProd (symSSet K) (deltaSimplex 1)).map θ0 (x, α) =
        ((symSSet K).map θ0 x, constZero k) := Prod.ext rfl hα0
    rw [hp] at hn
    have hn2 := (h0 k ((symSSet K).map θ0 x)).symm.trans hn
    have e : w.1 (θ0 j) = φ.toFun (v (θ0 j)) :=
      (congrArg (fun z : (symSSet L).obj k => z.1 j) hn2).symm
    rw [e]
    exact congrArg φ.toFun (congrArg g (Fin.ext (Nat.mod_eq_of_lt j.isLt)))
  have key1 : ∀ j, w.1 (θ1 j) = ψ.toFun (g j) := by
    intro j
    have hn := H.naturality θ1 (x, α)
    have hp : (ssetProd (symSSet K) (deltaSimplex 1)).map θ1 (x, α) =
        ((symSSet K).map θ1 x, constOne k) := Prod.ext rfl hα1
    rw [hp] at hn
    have hn2 := (h1 k ((symSSet K).map θ1 x)).symm.trans hn
    have e : w.1 (θ1 j) = ψ.toFun (v (θ1 j)) :=
      (congrArg (fun z : (symSSet L).obj k => z.1 j) hn2).symm
    rw [e]
    refine congrArg ψ.toFun (congrArg g (Fin.ext ?_))
    show (j.val + (k + 1)) % (k + 1) = j.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  refine L.down_closed w.2 ?_
    (((K.nonempty_of_mem hσ).image _).mono Finset.subset_union_left)
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, rfl⟩ := hgs z hz
    exact Finset.mem_image.mpr ⟨θ0 j, Finset.mem_univ _, key0 j⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, rfl⟩ := hgs z hz
    exact Finset.mem_image.mpr ⟨θ1 j, Finset.mem_univ _, key1 j⟩

theorem bridge {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) :
    AreContiguous φ ψ ↔ ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) := by
  constructor
  · intro hc
    exact ⟨symH φ ψ hc, fun _ x => Subtype.ext (symF_zero φ.toFun ψ.toFun x.1),
      fun _ x => Subtype.ext (symF_one φ.toFun ψ.toFun x.1)⟩
  · rintro ⟨H, h0, h1⟩ σ hσ
    obtain ⟨x0, hx0⟩ := K.nonempty_of_mem hσ
    let g : Fin (σ.card + 1) → V := fun j =>
      if h : j.val < σ.card then (σ.equivFin.symm ⟨j.val, h⟩).1 else x0
    refine contig_core φ ψ H h0 h1 σ hσ σ.card g ?_ ?_
    · intro j
      dsimp only [g]
      split_ifs
      · exact (σ.equivFin.symm _).2
      · exact hx0
    · intro y hy
      refine ⟨⟨(σ.equivFin ⟨y, hy⟩).val, Nat.lt_succ_of_lt (σ.equivFin ⟨y, hy⟩).isLt⟩, ?_⟩
      simp [g]

def ordF {V W : Type} [LinearOrder V] [LinearOrder W] (φ ψ : V → W)
    (hφ : Monotone φ) (hψ : Monotone ψ) (hle : ∀ v, φ v ≤ ψ v) {n : ℕ}
    (v : Fin (n + 1) →o V) (α : Fin (n + 1) →o Fin 2) : Fin (n + 1) →o W :=
  ⟨symF φ ψ v α, by
    intro a b hab
    have hv := v.monotone hab
    have hα := α.monotone hab
    show (if α a = 0 then φ (v a) else ψ (v a)) ≤ (if α b = 0 then φ (v b) else ψ (v b))
    split_ifs with h1 h2 h2
    · exact hφ hv
    · exact (hφ hv).trans (hle _)
    · rw [h2] at hα
      exact absurd (Fin.le_zero_iff.mp hα) h1
    · exact hψ hv⟩

def ordH {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun)
    (hle : ∀ v, φ.toFun v ≤ ψ.toFun v)
    (hL : ∀ n (v : Fin (n + 1) →o V) (α : Fin (n + 1) →o Fin 2),
      K.simplices (Finset.univ.image v) →
        L.simplices (Finset.univ.image (symF φ.toFun ψ.toFun v α))) :
    SSetHom (ssetProd (ordSSet K) (deltaSimplex 1)) (ordSSet L) where
  app n p := ⟨ordF φ.toFun ψ.toFun hφ hψ hle p.1.1 p.2, hL n p.1.1 p.2 p.1.2⟩
  naturality _ _ := Subtype.ext rfl

theorem ordHom {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun)
    (hle : ∀ v, φ.toFun v ≤ ψ.toFun v)
    (hL : ∀ n (v : Fin (n + 1) →o V) (α : Fin (n + 1) →o Fin 2),
      K.simplices (Finset.univ.image v) →
        L.simplices (Finset.univ.image (symF φ.toFun ψ.toFun v α))) :
    ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ) :=
  ⟨ordH φ ψ hφ hψ hle hL,
    fun _ x => Subtype.ext (OrderHom.ext _ _ (symF_zero φ.toFun ψ.toFun x.1)),
    fun _ x => Subtype.ext (OrderHom.ext _ _ (symF_one φ.toFun ψ.toFun x.1))⟩

def K2 : SimplicialComplex (Fin 2) := ⟨fun σ => σ.Nonempty, fun h => h, fun _ _ h => h⟩

def L4 : SimplicialComplex (Fin 4) :=
  ⟨fun σ => σ.Nonempty ∧ (σ ⊆ {0, 1, 3} ∨ σ ⊆ {0, 2, 3}), fun h => h.1,
    fun h hs hne => ⟨hne, h.2.imp (fun h' => hs.trans h') (fun h' => hs.trans h')⟩⟩

def f4 (v : Fin 2) : Fin 4 := ⟨2 * v.val, by omega⟩
def g4 (v : Fin 2) : Fin 4 := ⟨2 * v.val + 1, by omega⟩

theorem f4mem : ∀ x : Fin 2, f4 x = 0 ∨ f4 x = 2 := by decide
theorem g4mem : ∀ x : Fin 2, g4 x = 1 ∨ g4 x = 3 := by decide

def φ4 : SimplicialMap K2 L4 := ⟨f4, fun {σ} h => ⟨h.image _, Or.inr (by
  intro y hy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  rcases f4mem x with e | e <;> rw [e] <;> simp)⟩⟩

def ψ4 : SimplicialMap K2 L4 := ⟨g4, fun {σ} h => ⟨h.image _, Or.inl (by
  intro y hy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  rcases g4mem x with e | e <;> rw [e] <;> simp)⟩⟩

theorem φ4m : Monotone φ4.toFun := by
  intro a b
  revert a b
  decide

theorem ψ4m : Monotone ψ4.toFun := by
  intro a b
  revert a b
  decide

def G4 (a b : Fin 2) : Fin 4 := if a = 0 then f4 b else g4 b

theorem G4keyD : ∀ a1 a2 b1 b2 : Fin 2, (a1 ≤ a2 ∧ b1 ≤ b2 ∨ a2 ≤ a1 ∧ b2 ≤ b1) →
    G4 a2 b2 = 2 → G4 a1 b1 = 0 ∨ G4 a1 b1 = 2 ∨ G4 a1 b1 = 3 := by decide

theorem G4keyD' : ∀ a b : Fin 2, G4 a b ≠ 2 → G4 a b = 0 ∨ G4 a b = 1 ∨ G4 a b = 3 := by
  decide

theorem G4key (a1 a2 b1 b2 : Fin 2) (h : a1 ≤ a2 ∧ b1 ≤ b2 ∨ a2 ≤ a1 ∧ b2 ≤ b1)
    (h2 : G4 a2 b2 = 2) : G4 a1 b1 ∈ ({0, 2, 3} : Finset (Fin 4)) := by
  rcases G4keyD a1 a2 b1 b2 h h2 with e | e | e <;> rw [e] <;> simp

theorem G4key' (a b : Fin 2) (h : G4 a b ≠ 2) : G4 a b ∈ ({0, 1, 3} : Finset (Fin 4)) := by
  rcases G4keyD' a b h with e | e | e <;> rw [e] <;> simp

theorem ex2b : ∃ (K : SimplicialComplex (Fin 2)) (L : SimplicialComplex (Fin 4))
        (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun),
        (∀ v : Fin 2, φ.toFun v ≤ ψ.toFun v) ∧
        ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ) ∧
        ¬ AreContiguous φ ψ := by
  have hle : ∀ v : Fin 2, φ4.toFun v ≤ ψ4.toFun v := by decide
  refine ⟨K2, L4, φ4, ψ4, φ4m, ψ4m, hle, ordHom φ4 ψ4 φ4m ψ4m hle ?_, ?_⟩
  · intro n v α _
    refine ⟨Finset.univ_nonempty.image _, ?_⟩
    by_cases h2 : (2 : Fin 4) ∈ Finset.univ.image (symF φ4.toFun ψ4.toFun v α)
    · right
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      have hord : (α i ≤ α j ∧ v i ≤ v j) ∨ (α j ≤ α i ∧ v j ≤ v i) := by
        rcases le_total i j with h | h
        · exact Or.inl ⟨α.monotone h, v.monotone h⟩
        · exact Or.inr ⟨α.monotone h, v.monotone h⟩
      exact G4key _ _ _ _ hord hj
    · left
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact G4key' _ _ (fun h => h2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
  · intro h
    obtain ⟨_, h'⟩ := h Finset.univ ⟨0, Finset.mem_univ _⟩
    have m1 : (1 : Fin 4) ∈ Finset.univ.image φ4.toFun ∪ Finset.univ.image ψ4.toFun :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem ψ4.toFun (Finset.mem_univ 0))
    have m2 : (2 : Fin 4) ∈ Finset.univ.image φ4.toFun ∪ Finset.univ.image ψ4.toFun :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem φ4.toFun (Finset.mem_univ 1))
    rcases h' with h' | h'
    · have := h' m2
      simp at this
    · have := h' m1
      simp at this

def K1 : SimplicialComplex (Fin 1) := ⟨fun σ => σ.Nonempty, fun h => h, fun _ _ h => h⟩

def L3 : SimplicialComplex (Fin 3) :=
  ⟨fun σ => σ.Nonempty ∧ ¬ ((0 : Fin 3) ∈ σ ∧ (2 : Fin 3) ∈ σ), fun h => h.1,
    fun h hs hne => ⟨hne, fun ⟨a, b⟩ => h.2 ⟨hs a, hs b⟩⟩⟩

def cst (c : Fin 3) : SimplicialMap K1 L3 := ⟨fun _ => c, fun {σ} h => ⟨h.image _, by
  rintro ⟨h0, h2⟩
  obtain ⟨_, _, e0⟩ := Finset.mem_image.mp h0
  obtain ⟨_, _, e2⟩ := Finset.mem_image.mp h2
  exact absurd (e0.symm.trans e2) (by decide)⟩⟩

theorem ex4b : ∃ (K : SimplicialComplex (Fin 1)) (L : SimplicialComplex (Fin 3))
        (φ ψ χ : SimplicialMap K L),
        ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) ∧
        ElemSimplicialHomotopy (symSSetMap ψ) (symSSetMap χ) ∧
        ¬ ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap χ) := by
  refine ⟨K1, L3, cst 0, cst 1, cst 2, (bridge _ _).1 ?_, (bridge _ _).1 ?_,
    fun h => ?_⟩
  · intro σ hσ
    refine ⟨((show σ.Nonempty from hσ).image _).mono Finset.subset_union_left,
      fun ⟨_, h2⟩ => ?_⟩
    rcases Finset.mem_union.mp h2 with h | h
    · obtain ⟨_, _, e⟩ := Finset.mem_image.mp h
      exact absurd (show (0 : Fin 3) = 2 from e) (by decide)
    · obtain ⟨_, _, e⟩ := Finset.mem_image.mp h
      exact absurd (show (1 : Fin 3) = 2 from e) (by decide)
  · intro σ hσ
    refine ⟨((show σ.Nonempty from hσ).image _).mono Finset.subset_union_left,
      fun ⟨h0, _⟩ => ?_⟩
    rcases Finset.mem_union.mp h0 with h | h
    · obtain ⟨_, _, e⟩ := Finset.mem_image.mp h
      exact absurd (show (1 : Fin 3) = 0 from e) (by decide)
    · obtain ⟨_, _, e⟩ := Finset.mem_image.mp h
      exact absurd (show (2 : Fin 3) = 0 from e) (by decide)
  · have hc := (bridge _ _).2 h
    obtain ⟨_, hh⟩ := hc Finset.univ ⟨0, Finset.mem_univ _⟩
    exact hh ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))⟩

def reflH {X Y : OMA.S_mo_323719.SSet} (f : SSetHom X Y) : SSetHom (ssetProd X (deltaSimplex 1)) Y :=
  ⟨fun n p => f.app n p.1, fun θ p => f.naturality θ p.1⟩

theorem reflE {X Y : OMA.S_mo_323719.SSet} (f : SSetHom X Y) : ElemSimplicialHomotopy f f :=
  ⟨reflH f, fun _ _ => rfl, fun _ _ => rfl⟩

def c01 (b : Fin 2) : SSetHom (deltaSimplex 0) (deltaSimplex 1) :=
  ⟨fun n _ => (⟨fun _ => b, fun _ _ _ => le_rfl⟩ : Fin (n + 1) →o Fin 2), fun _ _ => rfl⟩

def x1 : Fin 2 →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

theorem ex3b : ∃ f g : SSetHom (deltaSimplex 0) (deltaSimplex 1),
    ElemSimplicialHomotopy f g ∧ ¬ ElemSimplicialHomotopy g f := by
  refine ⟨c01 0, c01 1, ⟨⟨fun n p => p.2, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨H, h0, h1⟩
  let w : Fin 2 →o Fin 2 := H.app 1 (x1, OrderHom.id)
  have e0 : w 0 = 1 :=
    congrArg (fun z : Fin 1 →o Fin 2 => z 0)
      ((H.naturality (constZero 0) (x1, OrderHom.id)).symm.trans (h0 0 _))
  have e1 : w 1 = 0 :=
    congrArg (fun z : Fin 1 →o Fin 2 => z 0)
      ((H.naturality (constOne 0) (x1, OrderHom.id)).symm.trans (h1 0 _))
  have hm := w.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e0, e1] at hm
  exact absurd hm (by decide)

def vtx (c : Fin 3) : SSetHom (deltaSimplex 0) horn21 :=
  ⟨fun n _ => ⟨(⟨fun _ => c, fun _ _ _ => le_rfl⟩ : Fin (n + 1) →o Fin 3),
    fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => absurd (h1.symm.trans h2) (by decide)⟩,
    fun _ _ => Subtype.ext rfl⟩

def edgeF (a b : Fin 3) (hab : a ≤ b) {n : ℕ} (α : Fin (n + 1) →o Fin 2) :
    Fin (n + 1) →o Fin 3 :=
  ⟨fun i => if α i = 0 then a else b, by
    intro i j hij
    have hα := α.monotone hij
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hab
    · rw [h2] at hα
      exact absurd (Fin.le_zero_iff.mp hα) h1
    · exact le_rfl⟩

theorem edgeF_or (a b : Fin 3) (hab : a ≤ b) {n : ℕ} (α : Fin (n + 1) →o Fin 2)
    (i : Fin (n + 1)) : edgeF a b hab α i = a ∨ edgeF a b hab α i = b := by
  show (if α i = 0 then a else b) = a ∨ (if α i = 0 then a else b) = b
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

def hornE (a b : Fin 3) (hab : a ≤ b)
    (hn : ∀ x y : Fin 3, (x = a ∨ x = b) → (y = a ∨ y = b) → x = 0 → y = 2 → False) :
    SSetHom (ssetProd (deltaSimplex 0) (deltaSimplex 1)) horn21 :=
  ⟨fun n p => ⟨edgeF a b hab p.2, fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ =>
    hn _ _ (edgeF_or a b hab _ i) (edgeF_or a b hab _ j) hi hj⟩,
    fun _ _ => Subtype.ext rfl⟩

theorem hornHom (a b : Fin 3) (hab : a ≤ b)
    (hn : ∀ x y : Fin 3, (x = a ∨ x = b) → (y = a ∨ y = b) → x = 0 → y = 2 → False) :
    ElemSimplicialHomotopy (vtx a) (vtx b) :=
  ⟨hornE a b hab hn,
    fun n _ => Subtype.ext (OrderHom.ext _ _ (funext fun i => by
      show (if (constZero n) i = 0 then a else b) = a
      exact if_pos rfl)),
    fun n _ => Subtype.ext (OrderHom.ext _ _ (funext fun i => by
      show (if (constOne n) i = 0 then a else b) = b
      exact if_neg (fun h => absurd (congrArg Fin.val h) Nat.one_ne_zero)))⟩

theorem ex3c : ∃ f g h : SSetHom (deltaSimplex 0) horn21,
    ElemSimplicialHomotopy f g ∧ ElemSimplicialHomotopy g h ∧
    ¬ ElemSimplicialHomotopy f h := by
  refine ⟨vtx 0, vtx 1, vtx 2, hornHom 0 1 (by decide) (by decide),
    hornHom 1 2 (by decide) (by decide), ?_⟩
  rintro ⟨H, h0, h1⟩
  have e0 : (H.app 1 (x1, OrderHom.id)).1 0 = 0 :=
    congrArg (fun z : horn21.obj 0 => z.1 0)
      ((H.naturality (constZero 0) (x1, OrderHom.id)).symm.trans (h0 0 _))
  have e1 : (H.app 1 (x1, OrderHom.id)).1 1 = 2 :=
    congrArg (fun z : horn21.obj 0 => z.1 0)
      ((H.naturality (constOne 0) (x1, OrderHom.id)).symm.trans (h1 0 _))
  exact (H.app 1 (x1, OrderHom.id)).2 ⟨⟨0, e0⟩, ⟨1, e1⟩⟩

def Edge (Y : OMA.S_mo_323719.SSet) (f g : SSetHom (deltaSimplex 0) Y) : Prop :=
  ∃ e : Y.obj 1, Y.map (constZero 0) e = f.app 0 OrderHom.id ∧
    Y.map (constOne 0) e = g.app 0 OrderHom.id

theorem vert {Y : OMA.S_mo_323719.SSet} (f : SSetHom (deltaSimplex 0) Y) (n : ℕ)
    (x : (deltaSimplex 0).obj n) :
    f.app n x = Y.map (x : Fin (n + 1) →o Fin (0 + 1)) (f.app 0 OrderHom.id) :=
  f.naturality (x : Fin (n + 1) →o Fin (0 + 1)) OrderHom.id

def edgeH (Y : OMA.S_mo_323719.SSet) (e : Y.obj 1) : SSetHom (ssetProd (deltaSimplex 0) (deltaSimplex 1)) Y :=
  ⟨fun n p => Y.map (p.2 : Fin (n + 1) →o Fin (1 + 1)) e,
    fun θ p => Y.map_comp θ (p.2 : Fin _ →o Fin (1 + 1)) e⟩

theorem H_of_edge {Y : OMA.S_mo_323719.SSet} {f g : SSetHom (deltaSimplex 0) Y} (h : Edge Y f g) :
    ElemSimplicialHomotopy f g := by
  obtain ⟨e, he0, he1⟩ := h
  refine ⟨edgeH Y e, fun n x => ?_, fun n x => ?_⟩
  · calc Y.map (constZero n) e
          = Y.map ((constZero 0).comp (x : Fin (n + 1) →o Fin (0 + 1))) e := rfl
      _ = Y.map (x : Fin (n + 1) →o Fin (0 + 1)) (Y.map (constZero 0) e) := Y.map_comp _ _ _
      _ = Y.map (x : Fin (n + 1) →o Fin (0 + 1)) (f.app 0 OrderHom.id) := by rw [he0]
      _ = f.app n x := (vert f n x).symm
  · calc Y.map (constOne n) e
          = Y.map ((constOne 0).comp (x : Fin (n + 1) →o Fin (0 + 1))) e := rfl
      _ = Y.map (x : Fin (n + 1) →o Fin (0 + 1)) (Y.map (constOne 0) e) := Y.map_comp _ _ _
      _ = Y.map (x : Fin (n + 1) →o Fin (0 + 1)) (g.app 0 OrderHom.id) := by rw [he1]
      _ = g.app n x := (vert g n x).symm

theorem edge_of_H {Y : OMA.S_mo_323719.SSet} {f g : SSetHom (deltaSimplex 0) Y}
    (h : ElemSimplicialHomotopy f g) : Edge Y f g := by
  obtain ⟨H, h0, h1⟩ := h
  refine ⟨H.app 1 (x1, OrderHom.id), ?_, ?_⟩
  · exact (H.naturality _ _).symm.trans ((h0 0 _).trans (congrArg (f.app 0) (allEq _ _)))
  · exact (H.naturality _ _).symm.trans ((h1 0 _).trans (congrArg (g.app 0) (allEq _ _)))

theorem mm (Y : OMA.S_mo_323719.SSet) (d d' : Fin 2 →o Fin 3) (c c' : Fin 1 →o Fin 2)
    (h : d.comp c = d'.comp c') (σ : Y.obj 2) :
    Y.map c (Y.map d σ) = Y.map c' (Y.map d' σ) := by
  rw [← Y.map_comp, ← Y.map_comp, h]

theorem cA : face2_0.comp (constZero 0) = face2_2.comp (constOne 0) :=
  OrderHom.ext _ _ (funext fun _ => rfl)
theorem cB : face2_0.comp (constOne 0) = face2_1.comp (constOne 0) :=
  OrderHom.ext _ _ (funext fun _ => rfl)
theorem cC : face2_1.comp (constZero 0) = face2_2.comp (constZero 0) :=
  OrderHom.ext _ _ (funext fun _ => rfl)

theorem kan (Y : OMA.S_mo_323719.SSet) (hY : SatisfiesKan2 Y) :
      (∀ f : SSetHom (deltaSimplex 0) Y, ElemSimplicialHomotopy f f) ∧
      (∀ f g : SSetHom (deltaSimplex 0) Y,
        ElemSimplicialHomotopy f g → ElemSimplicialHomotopy g f) ∧
      (∀ f g h : SSetHom (deltaSimplex 0) Y,
        ElemSimplicialHomotopy f g → ElemSimplicialHomotopy g h →
          ElemSimplicialHomotopy f h) := by
  refine ⟨fun f => reflE f, fun f g hfg => ?_, fun f g h hfg hgh => ?_⟩
  · obtain ⟨e, he0, he1⟩ := edge_of_H hfg
    obtain ⟨s, hs0, hs1⟩ := edge_of_H (reflE f)
    obtain ⟨σ, hσ1, hσ2⟩ := hY.1 s e (hs0.trans he0.symm)
    refine H_of_edge ⟨Y.map face2_0 σ, ?_, ?_⟩
    · rw [mm Y _ _ _ _ cA, hσ2, he1]
    · rw [mm Y _ _ _ _ cB, hσ1, hs1]
  · obtain ⟨e, he0, he1⟩ := edge_of_H hfg
    obtain ⟨e', he'0, he'1⟩ := edge_of_H hgh
    obtain ⟨σ, hσ0, hσ2⟩ := hY.2 e' e (he'0.trans he1.symm)
    refine H_of_edge ⟨Y.map face2_1 σ, ?_, ?_⟩
    · rw [mm Y _ _ _ _ cC, hσ2, he0]
    · rw [mm Y _ _ _ _ cB.symm, hσ0, he'1]

end OMA.Aux323719

theorem OMA.solution : type_of% @OMA.S_mo_323719.main := by
  refine ⟨fun V W _ _ K L φ ψ => OMA.Aux323719.bridge φ ψ,
    ⟨fun V W _ _ K L φ ψ hφ hψ hle hc => OMA.Aux323719.ordHom φ ψ hφ hψ hle
      (fun n v α hv => L.down_closed (hc _ hv) (OMA.Aux323719.img_sub _ _ _ _)
        (Finset.univ_nonempty.image _)), OMA.Aux323719.ex2b⟩,
    ⟨fun X Y f => OMA.Aux323719.reflE f, OMA.Aux323719.ex3b, OMA.Aux323719.ex3c⟩,
    ⟨fun V W _ _ K L φ ψ h => (OMA.Aux323719.bridge ψ φ).1 (fun σ hσ => by
      have := ((OMA.Aux323719.bridge φ ψ).2 h) σ hσ
      rwa [Finset.union_comm] at this), OMA.Aux323719.ex4b⟩,
    fun Y hY => OMA.Aux323719.kan Y hY⟩
