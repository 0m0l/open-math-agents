import OMAStatements.S_mo_445343
import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.Topology.Order

open OMA.S_mo_445343
open CategoryTheory

namespace OMA.P_mo_445343

universe u v w
variable {C : Type u} [Category.{v} C] {X : C} {J : GrothendieckTopology C}

def constPath (J : GrothendieckTopology C) (X : C) (a : ℕ → Bool) : Path J X where
  bit i b := if a i = b then ⊤ else J.close ⊥
  closed i b Y f h := by
    by_cases hEq : a i = b <;> simp only [hEq, if_pos, if_neg] at h ⊢
    · exact Sieve.top_apply f
    · exact J.close_isClosed _ f h
  total i := by cases h : a i <;> simp [h, J.top_mem]
  disjoint i Y f h₀ h₁ := by
    cases h : a i
    · simpa [h, GrothendieckTopology.close, GrothendieckTopology.covers_iff,
        Sieve.pullback_bot] using h₁
    · simpa [h, GrothendieckTopology.close, GrothendieckTopology.covers_iff,
        Sieve.pullback_bot] using h₀

lemma constant_hit (Φ : GrothendieckTopology.Point.{w} J) (x : Φ.fiber.obj X)
    (B : Word → Sieve X) (hB : IsBar J B) (a : ℕ → Bool) :
    ∃ n : ℕ, ∃ (Y : C) (f : Y ⟶ X), B (pathPrefix a n) f ∧
      ∃ y : Φ.fiber.obj Y, Φ.fiber.map f y = x := by
  have h := hB (𝟙 X) (constPath J X a)
  obtain ⟨Y, f, hf, y, hy⟩ := Φ.jointly_surjective _ h x
  obtain ⟨⟨n, s⟩, hs, ha⟩ := hf
  have he : ∀ i : Fin n, a i.val = s i := by
    intro i
    by_contra hn
    have hbad : J.Covers (⊥ : Sieve X) f := by
      simpa [constPath, hn, GrothendieckTopology.close] using ha i
    have hbot : (⊥ : Sieve Y) ∈ J Y := by
      simpa [GrothendieckTopology.covers_iff, Sieve.pullback_bot] using hbad
    obtain ⟨Z, g, hg, z, hz⟩ := Φ.jointly_surjective _ hbot y
    exact (Sieve.bot_apply g).mp hg
  have heq : s = fun i : Fin n => a i.val := funext fun i => (he i).symm
  subst s
  refine ⟨n, Y, f, ?_, y, hy⟩
  simpa [pathPrefix, Sieve.pullback_apply] using hs

lemma common (Φ : GrothendieckTopology.Point.{w} J) (x : Φ.fiber.obj X)
    {ι : Type*} (S : ι → Sieve X) (t : Finset ι)
    (h : ∀ i ∈ t, ∃ (Y : C) (f : Y ⟶ X), S i f ∧
        ∃ y : Φ.fiber.obj Y, Φ.fiber.map f y = x) :
    ∃ (Y : C) (f : Y ⟶ X), (∀ i ∈ t, S i f) ∧
      ∃ y : Φ.fiber.obj Y, Φ.fiber.map f y = x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨X, 𝟙 X, by simp, x, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨Y, f, hf, y, hy⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨Z, g, hg, z, hz⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    let F := Φ.fiber
    let f' : F.elementsMk Y y ⟶ F.elementsMk X x := ⟨f, hy⟩
    let g' : F.elementsMk Z z ⟶ F.elementsMk X x := ⟨g, hz⟩
    obtain ⟨W, p, q, hpq⟩ := IsCofiltered.cospan f' g'
    have he : p.val ≫ f = q.val ≫ g := congrArg Subtype.val hpq
    refine ⟨W.1, p.val ≫ f, ?_, W.2, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (S _).downward_closed hf p.val
      · rw [he]
        exact (S j).downward_closed (hg j hj) q.val
    · change F.map (p.val ≫ f) W.2 = x
      simpa [p.property] using hy

lemma point_finite (Φ : GrothendieckTopology.Point.{w} J) (x : Φ.fiber.obj X)
    (B : Word → Sieve X) (hB : IsBar J B) :
    ∃ (Y : C) (f : Y ⟶ X), finiteSubcover B f ∧
      ∃ y : Φ.fiber.obj Y, Φ.fiber.map f y = x := by
  classical
  choose n hn using constant_hit Φ x B hB
  let U (a : ℕ → Bool) : Set (ℕ → Bool) :=
    ⋂ i : Fin (n a), (fun b : ℕ → Bool => b i.val) ⁻¹' {a i.val}
  have hopen (a : ℕ → Bool) : IsOpen (U a) :=
    isOpen_iInter_of_finite fun i =>
      (isOpen_discrete {a i.val}).preimage (continuous_apply i.val)
  have hself (a : ℕ → Bool) : a ∈ U a := by simp [U]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun a _ => Set.mem_iUnion.mpr ⟨a, hself a⟩)
  obtain ⟨Y, f, hf, y, hy⟩ := common Φ x (fun a => B (pathPrefix a (n a))) t
    (fun a _ => hn a)
  let N := t.sup n
  refine ⟨Y, f, ⟨N, ?_⟩, y, hy⟩
  intro a
  let b : ℕ → Bool := fun i => if h : i < N then a ⟨i, h⟩ else false
  obtain ⟨c, hc, hbc⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ b))
  have hle : n c ≤ N := Finset.le_sup hc
  let m : Fin (N + 1) := ⟨n c, Nat.lt_succ_of_le hle⟩
  refine ⟨m, ?_⟩
  have he : shortPrefix a m = pathPrefix c (n c) := by
    have hh (i : Fin (n c)) : b i.val = c i.val :=
      Set.mem_singleton_iff.mp (Set.mem_iInter.mp hbc i)
    unfold shortPrefix pathPrefix
    congr 1
    funext i
    have hi : i.val < N := Nat.lt_of_lt_of_le i.isLt hle
    simpa [b, hi, m] using hh i
  rw [he]
  exact hf c hc

end OMA.P_mo_445343

open OMA.P_mo_445343

theorem OMA.solution : type_of% @OMA.S_mo_445343.main := by
  intro C _ X J hJ B hB
  classical
  obtain ⟨P, hsmall, hP⟩ := hJ.exists_objectProperty
  obtain ⟨I, Y, f, he⟩ := (finiteSubcover B).exists_eq_ofArrows
  rw [he, hP.jointly_reflect_ofArrows_mem]
  intro Φ x
  obtain ⟨Z, g, hg, z, hz⟩ := point_finite Φ.obj x B hB
  rw [he] at hg
  obtain ⟨i, k, rfl⟩ := Sieve.ofArrows.exists hg
  exact ⟨i, Φ.obj.fiber.map k z, by simpa using hz⟩
