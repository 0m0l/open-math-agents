import OMAStatements.S_mo_384759
import Mathlib

/-!
# Proof: Small categories as a pullback of graphs and simplicial sets (`mo-384759`)

We prove all five assertions of `OMA.S_mo_384759.main`:
1. `pathToSimplex` is bijective on objects and faithful.
2. `pathNerve` is full and faithful.
3. `X.IsStrictSegal` holds iff `restrictPath.obj X` is isomorphic to `pathNerve.obj G`
   for some graph `G`.
4. `nerveFunctor` factors through `SegalSSet` as an equivalence `Cat.{u, u} ≌ SegalSSet.{u}`,
   building `SegalObj X` directly from `SSet.StrictSegal.ofIsStrictSegal X`.
5. `catToPullback : Cat.{u, u} ⥤ SegalPullback.{u}` is an equivalence, combining (2)–(4).
-/

namespace OMA_mo_384759_proof

universe u

open CategoryTheory Opposite Simplicial SimplexCategory OMA.S_mo_384759

/-! ### Part 1: `pathToSimplex` -/

lemma pathToSimplex_bijective : Function.Bijective pathToSimplex.obj := by
  refine ⟨?_, ?_⟩
  · intro m n h
    cases m; cases n
    congr 1
    exact congrArg SimplexCategory.len h
  · intro d
    exact ⟨⟨d.len⟩, rfl⟩

lemma pathToSimplex_faithful : pathToSimplex.Faithful where
  map_injective {m n} f g h := by
    change PathHom m n at f g
    cases f with | mk fo fh =>
    cases g with | mk go gh =>
    have h0 := congrArg (fun (φ : ⦋m.len⦌ ⟶ ⦋n.len⦌) => (φ.toOrderHom 0).val) h
    dsimp [pathToSimplex] at h0
    have hoff : fo = go := by change fo + 0 = go + 0 at h0; omega
    subst hoff; rfl

/-! ### Part 2: `pathNerve` is full and faithful -/

lemma graphPath_ext {G : GraphCat.{u}} {n : ℕ} {p q : GraphPath G n}
    (hv : ∀ i, p.vertex i = q.vertex i) (ha : ∀ i, p.arrow i = q.arrow i) : p = q := by
  cases p; cases q; dsimp at hv ha
  have hv' : _ = _ := funext hv; have ha' : _ = _ := funext ha
  subst hv'; subst ha'; rfl

def constPath0 (G : GraphCat.{u}) (v : G.V) : GraphPath G 0 where
  vertex _ := v
  arrow i := i.elim0
  arrow_src i := i.elim0
  arrow_tgt i := i.elim0

def edgePath1 (G : GraphCat.{u}) (e : G.E) : GraphPath G 1 where
  vertex i := if i.val = 0 then G.src e else G.tgt e
  arrow _ := e
  arrow_src i := by have := Fin.eq_zero i; subst this; simp
  arrow_tgt i := by have := Fin.eq_zero i; subst this; simp

def offsetHom {m n : PathCat} (k : ℕ) (hk : k + m.len ≤ n.len) : m ⟶ n :=
  ⟨k, hk⟩

lemma pathNerve_faithful : pathNerve.{u}.Faithful where
  map_injective {G H} φ ψ h := by
    change GraphHom G H at φ ψ
    have hV : φ.mapV = ψ.mapV := by
      funext v
      have hv := congrArg (fun α : pathNerve.obj G ⟶ pathNerve.obj H =>
        ((α.app (op ⟨0⟩)) (constPath0 G v)).vertex 0) h
      exact hv
    have hE : φ.mapE = ψ.mapE := by
      funext e
      have he := congrArg (fun α : pathNerve.obj G ⟶ pathNerve.obj H =>
        ((α.app (op ⟨1⟩)) (edgePath1 G e)).arrow 0) h
      exact he
    cases φ; cases ψ; dsimp at hV hE; subst hV; subst hE; rfl

lemma pathNerve_full : pathNerve.{u}.Full where
  map_surjective {G H} α := by
    let φ : G ⟶ H :=
      { mapV := fun v => (α.app (op ⟨0⟩) (constPath0 G v)).vertex 0
        mapE := fun e => (α.app (op ⟨1⟩) (edgePath1 G e)).arrow 0
        map_src := fun e => by
          have hsrc := (α.app (op ⟨1⟩) (edgePath1 G e)).arrow_src 0
          rw [hsrc]
          have hnat := congrArg (fun (f : (pathNerve.obj G).obj (op ⟨1⟩) ⟶
              (pathNerve.obj H).obj (op ⟨0⟩)) => (f (edgePath1 G e)).vertex 0)
            (α.naturality (offsetHom (m := ⟨0⟩) (n := ⟨1⟩) 0 (by dsimp; omega)).op)
          have h1 : graphPathMap (offsetHom (m := ⟨0⟩) (n := ⟨1⟩) 0 (by dsimp; omega)) (edgePath1 G e) =
              constPath0 G (G.src e) := by
            apply graphPath_ext
            · intro i; have := Fin.eq_zero i; subst this; simp [graphPathMap, offsetHom, edgePath1, constPath0]
            · intro i; exact i.elim0
          have hnat' : (α.app (op ⟨0⟩) (constPath0 G (G.src e))).vertex 0 =
              (α.app (op ⟨1⟩) (edgePath1 G e)).vertex 0 := by
            have hL : α.app (op ⟨0⟩) (graphPathMap (offsetHom (m := ⟨0⟩) (n := ⟨1⟩) 0 (by dsimp; omega))
                (edgePath1 G e)) = α.app (op ⟨0⟩) (constPath0 G (G.src e)) :=
              congrArg (α.app (op ⟨0⟩)) h1
            exact (congrArg (fun q => q.vertex 0) hL.symm).trans hnat
          exact hnat'.symm
        map_tgt := fun e => by
          have htgt := (α.app (op ⟨1⟩) (edgePath1 G e)).arrow_tgt 0
          rw [htgt]
          have hnat := congrArg (fun (f : (pathNerve.obj G).obj (op ⟨1⟩) ⟶
              (pathNerve.obj H).obj (op ⟨0⟩)) => (f (edgePath1 G e)).vertex 0)
            (α.naturality (offsetHom (m := ⟨0⟩) (n := ⟨1⟩) 1 (by dsimp; omega)).op)
          have h1 : graphPathMap (offsetHom (m := ⟨0⟩) (n := ⟨1⟩) 1 (by dsimp; omega)) (edgePath1 G e) =
              constPath0 G (G.tgt e) := by
            apply graphPath_ext
            · intro i; have := Fin.eq_zero i; subst this; simp [graphPathMap, offsetHom, edgePath1, constPath0]
            · intro i; exact i.elim0
          have hnat' : (α.app (op ⟨0⟩) (constPath0 G (G.tgt e))).vertex 0 =
              (α.app (op ⟨1⟩) (edgePath1 G e)).vertex 1 := by
            have hL : α.app (op ⟨0⟩) (graphPathMap (offsetHom (m := ⟨0⟩) (n := ⟨1⟩) 1 (by dsimp; omega))
                (edgePath1 G e)) = α.app (op ⟨0⟩) (constPath0 G (G.tgt e)) :=
              congrArg (α.app (op ⟨0⟩)) h1
            exact (congrArg (fun q => q.vertex 0) hL.symm).trans hnat
          exact hnat'.symm }
    refine ⟨φ, ?_⟩
    apply NatTrans.ext; funext m; ext p
    rcases m with ⟨k⟩
    dsimp only [pathNerve]
    have hv : ∀ i : Fin (k.len + 1),
        ((pathNerve.map φ).app (op k) p).vertex i = (α.app (op k) p).vertex i := by
      intro i
      have hnat := congrArg (fun (f : (pathNerve.obj G).obj (op k) ⟶
          (pathNerve.obj H).obj (op ⟨0⟩)) => (f p).vertex 0)
        (α.naturality (offsetHom (m := ⟨0⟩) (n := k) i.val (by dsimp; have := i.isLt; omega)).op)
      have hgp : graphPathMap (offsetHom (m := ⟨0⟩) (n := k) i.val
          (by dsimp; have := i.isLt; omega)) p = constPath0 G (p.vertex i) := by
        apply graphPath_ext
        · intro j; have := Fin.eq_zero j; subst this; simp [graphPathMap, offsetHom, constPath0]
        · intro j; exact j.elim0
      have hL : α.app (op ⟨0⟩) (graphPathMap (offsetHom (m := ⟨0⟩) (n := k) i.val
          (by dsimp; have := i.isLt; omega)) p) = α.app (op ⟨0⟩) (constPath0 G (p.vertex i)) :=
        congrArg (α.app (op ⟨0⟩)) hgp
      exact (congrArg (fun q => q.vertex 0) hL.symm).trans hnat
    have ha : ∀ i : Fin k.len,
        ((pathNerve.map φ).app (op k) p).arrow i = (α.app (op k) p).arrow i := by
      intro i
      have hnat := congrArg (fun (f : (pathNerve.obj G).obj (op k) ⟶
          (pathNerve.obj H).obj (op ⟨1⟩)) => (f p).arrow 0)
        (α.naturality (offsetHom (m := ⟨1⟩) (n := k) i.val (by dsimp; have := i.isLt; omega)).op)
      have hgp : graphPathMap (offsetHom (m := ⟨1⟩) (n := k) i.val
          (by dsimp; have := i.isLt; omega)) p = edgePath1 G (p.arrow i) := by
        apply graphPath_ext
        · intro j; fin_cases j
          · change p.vertex ⟨i.val + 0, _⟩ = G.src (p.arrow i)
            exact (congrArg p.vertex (Fin.ext (Nat.add_zero i.val))).trans (p.arrow_src i).symm
          · change p.vertex ⟨i.val + 1, _⟩ = G.tgt (p.arrow i)
            exact (p.arrow_tgt i).symm
        · intro j; have := Fin.eq_zero j; subst this; rfl
      have hL : α.app (op ⟨1⟩) (graphPathMap (offsetHom (m := ⟨1⟩) (n := k) i.val
          (by dsimp; have := i.isLt; omega)) p) = α.app (op ⟨1⟩) (edgePath1 G (p.arrow i)) :=
        congrArg (α.app (op ⟨1⟩)) hgp
      exact (congrArg (fun q => q.arrow 0) hL.symm).trans hnat
    exact graphPath_ext hv ha

/-! ### Part 3: Strict Segal iff essential image of `pathNerve` -/

def graphOfSSet (X : SSet.{u}) : GraphCat.{u} where
  V := X _⦋0⦌
  E := X _⦋1⦌
  src e := X.δ 1 e
  tgt e := X.δ 0 e

def ssetPathEquivGraphPath (X : SSet.{u}) (n : ℕ) :
    X.Path n ≃ GraphPath (graphOfSSet X) n where
  toFun p :=
    { vertex := p.vertex
      arrow := p.arrow
      arrow_src := fun i => p.arrow_src i
      arrow_tgt := fun i => p.arrow_tgt i }
  invFun p :=
    { vertex := p.vertex
      arrow := p.arrow
      arrow_src := fun i => p.arrow_src i
      arrow_tgt := fun i => p.arrow_tgt i }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

def spineNat (X : SSet.{u}) : restrictPath.{u}.obj X ⟶ pathNerve.{u}.obj (graphOfSSet X) where
  app m := TypeCat.ofHom fun x => ssetPathEquivGraphPath X m.unop.len (X.spine m.unop.len x)
  naturality {m n} f := by
    ext x
    dsimp only [restrictPath, pathNerve, Functor.whiskeringLeft_obj_obj] at x ⊢
    have hcomp_v : ∀ i : Fin (n.unop.len + 1),
        SimplexCategory.const ⦋0⦌ ⦋n.unop.len⦌ i ≫ pathToSimplex.map f.unop =
          SimplexCategory.const ⦋0⦌ ⦋m.unop.len⦌
            ⟨f.unop.off + i.val, by change f.unop.off + i.val < m.unop.len + 1; have := f.unop.hle; have := i.isLt; omega⟩ := by
      intro i; ext j : 3; apply Fin.ext; dsimp [pathToSimplex, SimplexCategory.const]; rfl
    have hcomp_a : ∀ i : Fin n.unop.len,
        SimplexCategory.mkOfSucc i ≫ pathToSimplex.map f.unop =
          SimplexCategory.mkOfSucc
            ⟨f.unop.off + i.val, by have := f.unop.hle; have := i.isLt; omega⟩ := by
      intro i; ext j : 3
      fin_cases j
      · apply Fin.ext; change f.unop.off + i.val = f.unop.off + i.val; rfl
      · apply Fin.ext; change f.unop.off + (i.val + 1) = f.unop.off + i.val + 1; omega
    apply graphPath_ext
    · intro i
      change X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len⦌ i).op
          (X.map (pathToSimplex.map f.unop).op x) =
        X.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len⦌
          ⟨f.unop.off + i.val, by change f.unop.off + i.val < m.unop.len + 1; have := f.unop.hle; have := i.isLt; omega⟩).op x
      exact (Functor.map_comp_apply X (pathToSimplex.map f.unop).op (SimplexCategory.const ⦋0⦌ ⦋n.unop.len⦌ i).op x).symm.trans
        (congrArg (fun g : ⦋0⦌ ⟶ ⦋m.unop.len⦌ => X.map g.op x) (hcomp_v i))
    · intro i
      change X.map (SimplexCategory.mkOfSucc i).op
          (X.map (pathToSimplex.map f.unop).op x) =
        X.map (SimplexCategory.mkOfSucc
          ⟨f.unop.off + i.val, by have := f.unop.hle; have := i.isLt; omega⟩).op x
      exact (Functor.map_comp_apply X (pathToSimplex.map f.unop).op (SimplexCategory.mkOfSucc i).op x).symm.trans
        (congrArg (fun g : ⦋1⦌ ⟶ ⦋m.unop.len⦌ => X.map g.op x) (hcomp_a i))

lemma strictSegal_iff_essImage (X : SSet.{u}) :
    X.IsStrictSegal ↔
      ∃ G : GraphCat.{u}, Nonempty (restrictPath.{u}.obj X ≅ pathNerve.{u}.obj G) := by
  constructor
  · intro hX
    refine ⟨graphOfSSet X, ⟨NatIso.ofComponents (fun m =>
      Equiv.toIso ((Equiv.ofBijective _ (hX.segal m.unop.len)).trans
        (ssetPathEquivGraphPath X m.unop.len))) fun {m n} f => (spineNat X).naturality f⟩⟩
  · rintro ⟨G, ⟨α⟩⟩
    refine ⟨fun n => ?_⟩
    let φV : G.V ≃ X _⦋0⦌ :=
      { toFun := fun v => α.inv.app (op ⟨0⟩) (constPath0 G v)
        invFun := fun x => (α.hom.app (op ⟨0⟩) x).vertex 0
        left_inv := fun v => by
          have h := congrArg (fun (f : (pathNerve.obj G).obj (op ⟨0⟩) ⟶
              (pathNerve.obj G).obj (op ⟨0⟩)) => (f (constPath0 G v)).vertex 0)
            (α.inv_hom_id_app (op ⟨0⟩))
          exact h
        right_inv := fun x => by
          have h0 : constPath0 G ((α.hom.app (op ⟨0⟩) x).vertex 0) = α.hom.app (op ⟨0⟩) x := by
            apply graphPath_ext
            · intro i; have := Fin.eq_zero i; subst this; rfl
            · intro i; exact i.elim0
          dsimp only
          rw [h0]
          exact congrArg (fun (f : (restrictPath.obj X).obj (op ⟨0⟩) ⟶
              (restrictPath.obj X).obj (op ⟨0⟩)) => f x) (α.hom_inv_id_app (op ⟨0⟩)) }
    let φE : G.E ≃ X _⦋1⦌ :=
      { toFun := fun e => α.inv.app (op ⟨1⟩) (edgePath1 G e)
        invFun := fun e => (α.hom.app (op ⟨1⟩) e).arrow 0
        left_inv := fun e => by
          have h := congrArg (fun (f : (pathNerve.obj G).obj (op ⟨1⟩) ⟶
              (pathNerve.obj G).obj (op ⟨1⟩)) => (f (edgePath1 G e)).arrow 0)
            (α.inv_hom_id_app (op ⟨1⟩))
          exact h
        right_inv := fun e => by
          have h1 : edgePath1 G ((α.hom.app (op ⟨1⟩) e).arrow 0) = α.hom.app (op ⟨1⟩) e := by
            apply graphPath_ext
            · intro i; fin_cases i
              · exact (α.hom.app (op ⟨1⟩) e).arrow_src 0
              · exact (α.hom.app (op ⟨1⟩) e).arrow_tgt 0
            · intro i; have := Fin.eq_zero i; subst this; rfl
          dsimp only
          rw [h1]
          exact congrArg (fun (f : (restrictPath.obj X).obj (op ⟨1⟩) ⟶
              (restrictPath.obj X).obj (op ⟨1⟩)) => f e) (α.hom_inv_id_app (op ⟨1⟩)) }
    have hmap_v : ∀ (k : ℕ) (x : X _⦋k⦌) (i : Fin (k + 1)),
        (α.hom.app (op ⟨k⟩) x).vertex i = φV.symm (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op x) := by
      intro k x i
      have hnat := congrArg (fun (f : (restrictPath.obj X).obj (op ⟨k⟩) ⟶
          (pathNerve.obj G).obj (op ⟨0⟩)) => (f x).vertex 0)
        (α.hom.naturality (offsetHom (m := ⟨0⟩) (n := ⟨k⟩) i.val (by dsimp; have := i.isLt; omega)).op)
      have hpm : pathToSimplex.map (offsetHom (m := ⟨0⟩) (n := ⟨k⟩) i.val
          (by dsimp; have := i.isLt; omega)) = SimplexCategory.const ⦋0⦌ ⦋k⦌ i := by
        ext j : 3; apply Fin.ext; change i.val + j.val = i.val
        have hj : j.val = 0 := congrArg Fin.val (Fin.eq_zero (j : Fin 1))
        omega
      change (α.hom.app (op ⟨0⟩) (X.map (pathToSimplex.map (offsetHom (m := ⟨0⟩) (n := ⟨k⟩) i.val
          (by dsimp; have := i.isLt; omega))).op x)).vertex 0 =
        (α.hom.app (op ⟨k⟩) x).vertex ⟨i.val + 0, by show i.val + 0 < k + 1; omega⟩ at hnat
      rw [hpm] at hnat
      exact hnat.symm
    have hmap_a : ∀ (k : ℕ) (x : X _⦋k⦌) (i : Fin k),
        (α.hom.app (op ⟨k⟩) x).arrow i = φE.symm (X.map (SimplexCategory.mkOfSucc i).op x) := by
      intro k x i
      have hnat := congrArg (fun (f : (restrictPath.obj X).obj (op ⟨k⟩) ⟶
          (pathNerve.obj G).obj (op ⟨1⟩)) => (f x).arrow 0)
        (α.hom.naturality (offsetHom (m := ⟨1⟩) (n := ⟨k⟩) i.val (by dsimp; have := i.isLt; omega)).op)
      have hpm : pathToSimplex.map (offsetHom (m := ⟨1⟩) (n := ⟨k⟩) i.val
          (by dsimp; have := i.isLt; omega)) = SimplexCategory.mkOfSucc i := by
        ext j : 3
        fin_cases j
        · apply Fin.ext; change i.val + 0 = i.val; omega
        · apply Fin.ext; change i.val + 1 = i.val + 1; rfl
      change (α.hom.app (op ⟨1⟩) (X.map (pathToSimplex.map (offsetHom (m := ⟨1⟩) (n := ⟨k⟩) i.val
          (by dsimp; have := i.isLt; omega))).op x)).arrow 0 =
        (α.hom.app (op ⟨k⟩) x).arrow ⟨i.val + 0, by show i.val + 0 < k; omega⟩ at hnat
      rw [hpm] at hnat
      exact hnat.symm
    have hsrc_φ : ∀ e : G.E, X.δ 1 (φE e) = φV (G.src e) := by
      intro e
      have h := hmap_v 1 (φE e) 0
      have h1 : (α.hom.app (op ⟨1⟩) (φE e)) = edgePath1 G e :=
        congrArg (fun (f : (pathNerve.obj G).obj (op ⟨1⟩) ⟶
            (pathNerve.obj G).obj (op ⟨1⟩)) => f (edgePath1 G e))
          (α.inv_hom_id_app (op ⟨1⟩))
      rw [h1] at h
      have hv0 : (edgePath1 G e).vertex 0 = G.src e := by simp [edgePath1]
      rw [hv0] at h
      have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
        ext j : 3; fin_cases j; rfl
      rw [hδ] at h
      exact φV.symm.injective (by simpa [SimplicialObject.δ] using h.symm)
    have htgt_φ : ∀ e : G.E, X.δ 0 (φE e) = φV (G.tgt e) := by
      intro e
      have h := hmap_v 1 (φE e) 1
      have h1 : (α.hom.app (op ⟨1⟩) (φE e)) = edgePath1 G e :=
        congrArg (fun (f : (pathNerve.obj G).obj (op ⟨1⟩) ⟶
            (pathNerve.obj G).obj (op ⟨1⟩)) => f (edgePath1 G e))
          (α.inv_hom_id_app (op ⟨1⟩))
      rw [h1] at h
      have hv1 : (edgePath1 G e).vertex 1 = G.tgt e := by simp [edgePath1]
      rw [hv1] at h
      have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
        ext j : 3; fin_cases j; rfl
      rw [hδ] at h
      exact φV.symm.injective (by simpa [SimplicialObject.δ] using h.symm)
    let ψ : X.Path n ≃ GraphPath G n :=
      { toFun := fun p =>
          { vertex := fun i => φV.symm (p.vertex i)
            arrow := fun i => φE.symm (p.arrow i)
            arrow_src := fun i => φV.injective <| by
              rw [Equiv.apply_symm_apply, ← hsrc_φ, Equiv.apply_symm_apply]
              exact p.arrow_src i
            arrow_tgt := fun i => φV.injective <| by
              rw [Equiv.apply_symm_apply, ← htgt_φ, Equiv.apply_symm_apply]
              exact p.arrow_tgt i }
        invFun := fun q =>
          { vertex := fun i => φV (q.vertex i)
            arrow := fun i => φE (q.arrow i)
            arrow_src := fun i => (hsrc_φ (q.arrow i)).trans (congrArg φV (q.arrow_src i))
            arrow_tgt := fun i => (htgt_φ (q.arrow i)).trans (congrArg φV (q.arrow_tgt i)) }
        left_inv := fun p => by apply SSet.Path.ext <;> funext i <;> simp [φV, φE]
        right_inv := fun q => by apply graphPath_ext <;> intro i <;> exact Equiv.symm_apply_apply _ _ }
    have hcomp : ψ ∘ X.spine n = α.hom.app (op ⟨n⟩) := by
      funext x
      have hv : (ψ (X.spine n x)).vertex = (α.hom.app (op ⟨n⟩) x).vertex := by
        funext i; exact (hmap_v n x i).symm
      have ha : (ψ (X.spine n x)).arrow = (α.hom.app (op ⟨n⟩) x).arrow := by
        funext i; exact (hmap_a n x i).symm
      exact graphPath_ext (fun i => (hmap_v n x i).symm) (fun i => (hmap_a n x i).symm)
    have hbij : Function.Bijective (ψ ∘ X.spine n) := by
      rw [hcomp]
      exact (asIso (α.hom.app (op ⟨n⟩))).toEquiv.bijective
    exact ⟨fun a b hab => hbij.1 (congrArg ψ hab), fun p => let ⟨x, hx⟩ := hbij.2 (ψ p); ⟨x, ψ.injective hx⟩⟩

/-! ### Part 4: `Cat.{u, u} ≌ SegalSSet.{u}` -/

lemma nerve_isStrictSegal (C : Cat.{u, u}) : (nerveFunctor.obj C).IsStrictSegal := by
  rw [strictSegal_iff_essImage]
  exact ⟨forgetToGraph.obj C, ⟨(pathNerveForgetIso.app C).symm⟩⟩

abbrev catToSegalSSet : Cat.{u, u} ⥤ SegalSSet.{u} :=
  ObjectProperty.lift (fun X : SSet.{u} => X.IsStrictSegal) nerveFunctor nerve_isStrictSegal

structure SegalObj (X : SSet.{u}) : Type u where
  val : X _⦋0⦌

def segalPath2 {X : SSet.{u}} {x y z : X _⦋0⦌}
    (f : X _⦋1⦌) (hfx : X.δ 1 f = x) (hfy : X.δ 0 f = y)
    (g : X _⦋1⦌) (hgy : X.δ 1 g = y) (hgz : X.δ 0 g = z) : X.Path 2 where
  vertex i := match i.val with
    | 0 => x
    | 1 => y
    | _ => z
  arrow i := if i.val = 0 then f else g
  arrow_src i := by
    fin_cases i
    · exact hfx
    · exact hgy
  arrow_tgt i := by
    fin_cases i
    · exact hfy
    · exact hgz

def segalPath3 {X : SSet.{u}} {x y z w : X _⦋0⦌}
    (f : X _⦋1⦌) (hfx : X.δ 1 f = x) (hfy : X.δ 0 f = y)
    (g : X _⦋1⦌) (hgy : X.δ 1 g = y) (hgz : X.δ 0 g = z)
    (h : X _⦋1⦌) (hhz : X.δ 1 h = z) (hhw : X.δ 0 h = w) : X.Path 3 where
  vertex i := match i.val with
    | 0 => x
    | 1 => y
    | 2 => z
    | _ => w
  arrow i := match i.val with
    | 0 => f
    | 1 => g
    | _ => h
  arrow_src i := by
    fin_cases i
    · exact hfx
    · exact hgy
    · exact hhz
  arrow_tgt i := by
    fin_cases i
    · exact hfy
    · exact hgz
    · exact hhw

lemma spineToDiagonal_src {X : SSet.{u}} (sx : SSet.StrictSegal X) {n : ℕ} (p : X.Path n) :
    X.δ 1 (sx.spineToDiagonal p) = p.vertex 0 := by
  have h1 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.diag n =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by ext j : 3; fin_cases j; rfl
  change X.map (SimplexCategory.δ (1 : Fin 2)).op
    (X.map (SimplexCategory.diag n).op (sx.spineToSimplex p)) = p.vertex 0
  rw [← Functor.map_comp_apply, ← op_comp, h1, sx.spineToSimplex_vertex]

lemma spineToDiagonal_tgt {X : SSet.{u}} (sx : SSet.StrictSegal X) {n : ℕ} (p : X.Path n) :
    X.δ 0 (sx.spineToDiagonal p) = p.vertex (Fin.last n) := by
  have h1 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.diag n =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n) := by ext j : 3; fin_cases j; rfl
  change X.map (SimplexCategory.δ (0 : Fin 2)).op
    (X.map (SimplexCategory.diag n).op (sx.spineToSimplex p)) = p.vertex (Fin.last n)
  rw [← Functor.map_comp_apply, ← op_comp, h1, sx.spineToSimplex_vertex]

noncomputable instance instCategorySegalObj (X : SSet.{u}) [X.IsStrictSegal] :
    Category (SegalObj X) :=
  let sx := SSet.StrictSegal.ofIsStrictSegal X
  { Hom x y := { f : X _⦋1⦌ // X.δ 1 f = x.val ∧ X.δ 0 f = y.val }
    id x :=
      ⟨X.σ 0 x.val,
        by simpa using congrArg (fun φ => φ x.val) (X.δ_comp_σ_succ (n := 0) (i := (0 : Fin 1))),
        by simpa using congrArg (fun φ => φ x.val) (X.δ_comp_σ_self (n := 0) (i := (0 : Fin 1)))⟩
    comp {x y z} f g :=
      let p := segalPath2 f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2
      ⟨sx.spineToDiagonal p,
        spineToDiagonal_src sx p,
        spineToDiagonal_tgt sx p⟩
    id_comp {x y} f := by
      apply Subtype.ext
      let p := segalPath2 (X.σ 0 x.val)
        (by simpa using congrArg (fun φ => φ x.val) (X.δ_comp_σ_succ (n := 0) (i := (0 : Fin 1))))
        (by simpa using congrArg (fun φ => φ x.val) (X.δ_comp_σ_self (n := 0) (i := (0 : Fin 1))))
        f.1 f.2.1 f.2.2
      have hsp : sx.spineToSimplex p = X.σ 0 f.1 := by
        apply sx.spineInjective; apply SSet.Path.ext'; intro i
        dsimp only [SSet.StrictSegal.spineEquiv, Equiv.coe_fn_mk,
          SSet.StrictSegal.spine_spineToSimplex_apply, SSet.spine_arrow]
        fin_cases i
        · have hfac : SimplexCategory.mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2) =
              SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
            ext j : 3; fin_cases j <;> rfl
          have h1 : X.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op (X.σ 0 f.1) =
              X.σ 0 (X.δ 1 f.1) := by
            change X.map (SimplexCategory.mkOfSucc 0).op (X.map (SimplexCategory.σ 0).op f.1) =
              X.map (SimplexCategory.σ 0).op (X.map (SimplexCategory.δ 1).op f.1)
            rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp, hfac]
          rw [sx.spineToSimplex_arrow]
          exact (congrArg (X.σ 0) f.2.1.symm).trans h1.symm
        · have hfac : SimplexCategory.mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2) =
              𝟙 ⦋1⦌ := by
            ext j : 3; fin_cases j <;> rfl
          have h1 : X.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op (X.σ 0 f.1) = f.1 := by
            change X.map (SimplexCategory.mkOfSucc 1).op (X.map (SimplexCategory.σ 0).op f.1) = f.1
            rw [← Functor.map_comp_apply, ← op_comp, hfac]; simp
          rw [sx.spineToSimplex_arrow]
          exact h1.symm
      change X.map (SimplexCategory.diag 2).op (sx.spineToSimplex p) = f.1
      rw [hsp]
      have hdiag : SimplexCategory.diag 2 = SimplexCategory.δ (1 : Fin 3) := by
        ext j : 3; fin_cases j <;> rfl
      rw [hdiag]
      have := congrArg (fun φ => φ f.1) (X.δ_comp_σ_succ (n := 1) (i := (0 : Fin 2)))
      simpa [SimplicialObject.δ] using this
    comp_id {x y} f := by
      apply Subtype.ext
      let p := segalPath2 f.1 f.2.1 f.2.2 (X.σ 0 y.val)
        (by simpa using congrArg (fun φ => φ y.val) (X.δ_comp_σ_succ (n := 0) (i := (0 : Fin 1))))
        (by simpa using congrArg (fun φ => φ y.val) (X.δ_comp_σ_self (n := 0) (i := (0 : Fin 1))))
      have hsp : sx.spineToSimplex p = X.σ 1 f.1 := by
        apply sx.spineInjective; apply SSet.Path.ext'; intro i
        dsimp only [SSet.StrictSegal.spineEquiv, Equiv.coe_fn_mk,
          SSet.StrictSegal.spine_spineToSimplex_apply, SSet.spine_arrow]
        fin_cases i
        · have hfac : SimplexCategory.mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2) =
              𝟙 ⦋1⦌ := by
            ext j : 3; fin_cases j <;> rfl
          have h1 : X.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op (X.σ 1 f.1) = f.1 := by
            change X.map (SimplexCategory.mkOfSucc 0).op (X.map (SimplexCategory.σ 1).op f.1) = f.1
            rw [← Functor.map_comp_apply, ← op_comp, hfac]; simp
          rw [sx.spineToSimplex_arrow]
          exact h1.symm
        · have hfac : SimplexCategory.mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2) =
              SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
            ext j : 3; fin_cases j <;> rfl
          have h1 : X.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op (X.σ 1 f.1) =
              X.σ 0 (X.δ 0 f.1) := by
            change X.map (SimplexCategory.mkOfSucc 1).op (X.map (SimplexCategory.σ 1).op f.1) =
              X.map (SimplexCategory.σ 0).op (X.map (SimplexCategory.δ 0).op f.1)
            rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp, hfac]
          rw [sx.spineToSimplex_arrow]
          exact (congrArg (X.σ 0) f.2.2.symm).trans h1.symm
      change X.map (SimplexCategory.diag 2).op (sx.spineToSimplex p) = f.1
      rw [hsp]
      have hdiag : SimplexCategory.diag 2 = SimplexCategory.δ (1 : Fin 3) := by
        ext j : 3; fin_cases j <;> rfl
      rw [hdiag]
      have := congrArg (fun φ => φ f.1) (X.δ_comp_σ_self (n := 1) (i := (1 : Fin 2)))
      simpa [SimplicialObject.δ] using this
    assoc {x y z w} f g h := by
      apply Subtype.ext
      let p3 := segalPath3 f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2 h.1 h.2.1 h.2.2
      let σ3 := sx.spineToSimplex p3
      let pfg := segalPath2 f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2
      let pgh := segalPath2 g.1 g.2.1 g.2.2 h.1 h.2.1 h.2.2
      have hδ1 : X.δ 1 σ3 = sx.spineToSimplex
          (segalPath2 (sx.spineToDiagonal pfg)
            (spineToDiagonal_src sx pfg) (spineToDiagonal_tgt sx pfg) h.1 h.2.1 h.2.2) := by
        apply sx.spineInjective; apply SSet.Path.ext'; intro i
        change (X.spine 2 (X.δ 1 σ3)).arrow i =
          (X.spine 2 (sx.spineToSimplex (segalPath2 (sx.spineToDiagonal pfg) _ _ h.1 _ _))).arrow i
        rw [sx.spine_spineToSimplex_apply]
        fin_cases i
        · have heq := sx.spine_δ_arrow_eq p3 (i := (0 : Fin 2)) (j := (1 : Fin 4)) rfl
          have hpath : p3.interval (0 : Fin 4).val 2 (by decide) =
              segalPath2 f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2 := by
            apply SSet.Path.ext'; intro j; match j with | 0 => rfl | 1 => rfl
          exact heq.trans (congrArg sx.spineToDiagonal hpath)
        · exact sx.spine_δ_arrow_gt p3 (i := (1 : Fin 2)) (j := (1 : Fin 4)) (by decide)
      have hδ2 : X.δ 2 σ3 = sx.spineToSimplex
          (segalPath2 f.1 f.2.1 f.2.2 (sx.spineToDiagonal pgh)
            (spineToDiagonal_src sx pgh) (spineToDiagonal_tgt sx pgh)) := by
        apply sx.spineInjective; apply SSet.Path.ext'; intro i
        change (X.spine 2 (X.δ 2 σ3)).arrow i =
          (X.spine 2 (sx.spineToSimplex (segalPath2 f.1 _ _ (sx.spineToDiagonal pgh) _ _))).arrow i
        rw [sx.spine_spineToSimplex_apply]
        fin_cases i
        · exact sx.spine_δ_arrow_lt p3 (i := (0 : Fin 2)) (j := (2 : Fin 4)) (by decide)
        · have heq := sx.spine_δ_arrow_eq p3 (i := (1 : Fin 2)) (j := (2 : Fin 4)) rfl
          have hpath : p3.interval (1 : Fin 4).val 2 (by decide) =
              segalPath2 g.1 g.2.1 g.2.2 h.1 h.2.1 h.2.2 := by
            apply SSet.Path.ext'; intro j; match j with | 0 => rfl | 1 => rfl
          exact heq.trans (congrArg sx.spineToDiagonal hpath)
      have hdg : SimplexCategory.diag 2 = SimplexCategory.δ (1 : Fin 3) := by
        ext j : 3; fin_cases j <;> rfl
      have hsimp : SimplicialObject.diagonal X (X.δ 1 σ3) = SimplicialObject.diagonal X (X.δ 2 σ3) := by
        change X.map (SimplexCategory.diag 2).op (X.δ 1 σ3) = X.map (SimplexCategory.diag 2).op (X.δ 2 σ3)
        rw [hdg]
        change X.δ 1 (X.δ 1 σ3) = X.δ 1 (X.δ 2 σ3)
        have hdd := (congrArg (fun φ => φ σ3) (X.δ_comp_δ (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl)).symm
        simp only [types_comp_apply] at hdd
        rw [show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
            show (Fin.succ (1 : Fin 3) : Fin 4) = 2 from rfl] at hdd
        exact hdd
      change SimplicialObject.diagonal X (sx.spineToSimplex _) =
        SimplicialObject.diagonal X (sx.spineToSimplex _)
      exact (congrArg (SimplicialObject.diagonal X) hδ1.symm).trans (hsimp.trans (congrArg (SimplicialObject.diagonal X) hδ2)) }

noncomputable def pathToArrows {X : SSet.{u}} [X.IsStrictSegal] {n : ℕ} (p : X.Path n) :
    ComposableArrows (SegalObj X) n :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => ⟨p.vertex i⟩) fun i =>
    ⟨p.arrow i, p.arrow_src i, p.arrow_tgt i⟩

lemma spineToDiagonal_zero {X : SSet.{u}} (sx : SSet.StrictSegal X) (p : X.Path 0) :
    sx.spineToDiagonal p = X.σ 0 (p.vertex 0) := by
  have h1 : SimplexCategory.diag 0 = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 := by
    ext j : 3; fin_cases j <;> rfl
  change X.map (SimplexCategory.diag 0).op (sx.spineToSimplex p) = X.σ 0 (p.vertex 0)
  rw [h1, op_comp, Functor.map_comp_apply, sx.spineToSimplex_vertex]
  rfl

def segalHom {X : SSet.{u}} [X.IsStrictSegal] (x y : X _⦋0⦌) (f : X _⦋1⦌)
    (h1 : X.δ 1 f = x) (h2 : X.δ 0 f = y) : (⟨x⟩ : SegalObj X) ⟶ ⟨y⟩ :=
  ⟨f, h1, h2⟩

lemma spineToDiagonal_cons {X : SSet.{u}} [X.IsStrictSegal] {n : ℕ} (p : X.Path (n + 1)) :
    let sx := SSet.StrictSegal.ofIsStrictSegal X
    sx.spineToDiagonal p =
      (segalHom (p.vertex 0) (p.vertex ⟨1, by omega⟩) (p.arrow 0) (p.arrow_src 0) (p.arrow_tgt 0) ≫
        segalHom (p.vertex ⟨1, by omega⟩) (p.vertex (Fin.last (n + 1)))
          (sx.spineToDiagonal (p.interval 1 n (by omega)))
          (spineToDiagonal_src sx _)
          ((spineToDiagonal_tgt sx (p.interval 1 n (by omega))).trans
            (congrArg p.vertex (Fin.ext (by change 1 + n = n + 1; omega))))).1 := by
  intro sx
  let θ : ⦋2⦌ ⟶ ⦋n + 1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun i => if i.val = 0 then 0 else if i.val = 1 then ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ else Fin.last (n + 1),
        by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def, Fin.last] <;> omega⟩
  let q := segalPath2 (p.arrow 0) (p.arrow_src 0) (p.arrow_tgt 0)
    (sx.spineToDiagonal (p.interval 1 n (by omega)))
    (spineToDiagonal_src sx _)
    ((spineToDiagonal_tgt sx (p.interval 1 n (by omega))).trans
      (congrArg p.vertex (Fin.ext (show 1 + (Fin.last n).val = (Fin.last (n + 1)).val by dsimp [Fin.last]; omega))))
  have hsp : X.map θ.op (sx.spineToSimplex p) = sx.spineToSimplex q := by
    apply sx.spineInjective; apply SSet.Path.ext'; intro i
    dsimp only [SSet.StrictSegal.spineEquiv, Equiv.coe_fn_mk,
      SSet.StrictSegal.spine_spineToSimplex_apply, SSet.spine_arrow]
    fin_cases i
    · have hf : SimplexCategory.mkOfSucc (0 : Fin 2) ≫ θ = SimplexCategory.mkOfSucc (0 : Fin (n + 1)) := by
        ext j : 3; fin_cases j <;> rfl
      have h0 : X.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op (X.map θ.op (sx.spineToSimplex p)) =
          p.arrow 0 :=
        (Functor.map_comp_apply X θ.op (SimplexCategory.mkOfSucc (0 : Fin 2)).op (sx.spineToSimplex p)).symm.trans
          ((congrArg (fun g : ⦋1⦌ ⟶ ⦋n + 1⦌ => X.map g.op (sx.spineToSimplex p)) hf).trans
            (sx.spineToSimplex_arrow 0 p))
      exact h0.trans (sx.spineToSimplex_arrow (0 : Fin 2) q).symm
    · have hf : SimplexCategory.mkOfSucc (1 : Fin 2) ≫ θ =
          SimplexCategory.intervalEdge 1 n (by omega) := by
        ext j : 3
        fin_cases j
        · apply Fin.ext; change (θ.toOrderHom 1).val = 1; rfl
        · apply Fin.ext; change n + 1 = 1 + n; omega
      have h1 : X.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op (X.map θ.op (sx.spineToSimplex p)) =
          sx.spineToDiagonal (p.interval 1 n (by omega)) :=
        (Functor.map_comp_apply X θ.op (SimplexCategory.mkOfSucc (1 : Fin 2)).op (sx.spineToSimplex p)).symm.trans
          ((congrArg (fun g : ⦋1⦌ ⟶ ⦋n + 1⦌ => X.map g.op (sx.spineToSimplex p)) hf).trans
            (sx.spineToSimplex_edge p 1 n (by omega)))
      exact h1.trans (sx.spineToSimplex_arrow (1 : Fin 2) q).symm
  have hdg2 : SimplexCategory.diag 2 = SimplexCategory.δ (1 : Fin 3) := by
    ext j : 3; fin_cases j <;> rfl
  have hdiag : SimplexCategory.diag 2 ≫ θ = SimplexCategory.diag (n + 1) := by
    rw [hdg2]; ext j : 3; fin_cases j <;> rfl
  have hres : SimplicialObject.diagonal X (sx.spineToSimplex p) =
      SimplicialObject.diagonal X (sx.spineToSimplex q) := by
    rw [← hsp]
    change X.map (SimplexCategory.diag (n + 1)).op (sx.spineToSimplex p) =
      X.map (SimplexCategory.diag 2).op (X.map θ.op (sx.spineToSimplex p))
    rw [← Functor.map_comp_apply, ← op_comp, hdiag]
  exact hres

lemma pathToArrows_map' {X : SSet.{u}} [X.IsStrictSegal] {n : ℕ} (p : X.Path n) :
    let sx := SSet.StrictSegal.ofIsStrictSegal X
    ∀ (l a : ℕ) (hal : a + l ≤ n),
      (pathToArrows p).map' a (a + l) =
      (⟨sx.spineToDiagonal (p.interval a l hal),
        spineToDiagonal_src sx _,
        (spineToDiagonal_tgt sx (p.interval a l hal)).trans (congrArg p.vertex (Fin.ext (by change a + l = a + l; rfl)))⟩ :
        (⟨p.vertex ⟨a, by omega⟩⟩ : SegalObj X) ⟶ ⟨p.vertex ⟨a + l, by omega⟩⟩) := by
  intro sx l
  induction l with
  | zero =>
    intro a hal
    apply Subtype.ext
    rw [show (pathToArrows p).map' a (a + 0) (by omega) (by omega) = 𝟙 _ from by
      change (pathToArrows p).map (𝟙 _) = 𝟙 _; exact (pathToArrows p).map_id _]
    exact (spineToDiagonal_zero sx (p.interval a 0 hal)).symm
  | succ l ih =>
    intro a hal
    have hsplit : (pathToArrows p).map' a (a + (l + 1)) (by omega) (by omega) =
        (pathToArrows p).map' a (a + 1) ≫ (pathToArrows p).map' (a + 1) ((a + 1) + l) ≫
          eqToHom (congrArg (pathToArrows p).obj (Fin.ext (by change a + 1 + l = a + (l + 1); omega))) := by
      dsimp only [ComposableArrows.map']
      rw [← Category.assoc, ← (pathToArrows p).map_comp]
      have h : ∀ (x y : Fin (n + 1)) (hxy : x = y) (g : (pathToArrows p).obj ⟨a, by omega⟩ ⟶ (pathToArrows p).obj x)
          (h1 : (⟨a, by omega⟩ : Fin (n + 1)) ≤ x) (h2 : (⟨a, by omega⟩ : Fin (n + 1)) ≤ y),
          g = (pathToArrows p).map (homOfLE h1) →
          (pathToArrows p).map (homOfLE h2) = g ≫ eqToHom (congrArg (pathToArrows p).obj hxy) := by
        rintro x _ rfl _ _ _ rfl; simp
      exact h _ _ (Fin.ext (by change a + 1 + l = a + (l + 1); omega)) _ _ _ rfl
    rw [hsplit, ih (a + 1) (by omega)]
    have hstep1 : (pathToArrows p).map' a (a + 1) (by omega) (by omega) =
        (⟨p.arrow ⟨a, by omega⟩, p.arrow_src _, p.arrow_tgt _⟩ :
          (⟨p.vertex ⟨a, by omega⟩⟩ : SegalObj X) ⟶ ⟨p.vertex ⟨a + 1, by omega⟩⟩) :=
      ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ a (by omega)
    rw [hstep1]
    have hcons := spineToDiagonal_cons (p.interval a (l + 1) hal)
    have hsub : (p.interval a (l + 1) hal).interval 1 l (by omega) =
        p.interval (a + 1) l (by omega) := by
      apply SSet.Path.ext
      · funext j; exact congrArg p.vertex (Fin.ext (by dsimp [SSet.Path.interval]; omega))
      · funext j; exact congrArg p.arrow (Fin.ext (by dsimp [SSet.Path.interval]; omega))
    have heq_rhs : ∀ {x y z w : SegalObj X} (f : x ⟶ y) (g : y ⟶ z) (hzw : z = w),
        (f ≫ g ≫ eqToHom hzw).1 = (f ≫ g).1 := by
      rintro _ _ _ _ f g rfl; exact congrArg (fun k => (f ≫ k).1) (Category.comp_id g)
    apply Subtype.ext
    have hval := heq_rhs
      (f := (⟨p.arrow ⟨a, by omega⟩, p.arrow_src _, p.arrow_tgt _⟩ :
        (pathToArrows p).obj ⟨a, by omega⟩ ⟶ (pathToArrows p).obj ⟨a + 1, by omega⟩))
      (g := (⟨sx.spineToDiagonal (p.interval (a + 1) l (by omega)), spineToDiagonal_src sx _,
        (spineToDiagonal_tgt sx (p.interval (a + 1) l (by omega))).trans
          (congrArg p.vertex (Fin.ext (by change a + 1 + l = a + 1 + l; rfl)))⟩ :
        (pathToArrows p).obj ⟨a + 1, by omega⟩ ⟶ (pathToArrows p).obj ⟨a + 1 + l, by omega⟩))
      (congrArg (pathToArrows p).obj (show (⟨a + 1 + l, by omega⟩ : Fin (n + 1)) = ⟨a + (l + 1), by omega⟩ from Fin.ext (show a + 1 + l = a + (l + 1) by omega)))
    have hv0 : (p.interval a (l + 1) hal).vertex 0 = p.vertex ⟨a, by omega⟩ :=
      congrArg p.vertex (Fin.ext (by dsimp [SSet.Path.interval]))
    have hv1 : (p.interval a (l + 1) hal).vertex ⟨1, by omega⟩ = p.vertex ⟨a + 1, by omega⟩ :=
      congrArg p.vertex (Fin.ext (by show a + 1 = a + 1; rfl))
    have hv2 : (p.interval a (l + 1) hal).vertex (Fin.last (l + 1)) = p.vertex ⟨a + 1 + l, by omega⟩ :=
      congrArg p.vertex (Fin.ext (by dsimp [SSet.Path.interval, Fin.last]; omega))
    have ha0 : (p.interval a (l + 1) hal).arrow 0 = p.arrow ⟨a, by omega⟩ :=
      congrArg p.arrow (Fin.ext (by dsimp [SSet.Path.interval]))
    have hcomp_val : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : SegalObj X}
        (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
        (f₁ : x₁ ⟶ y₁) (g₁ : y₁ ⟶ z₁) (f₂ : x₂ ⟶ y₂) (g₂ : y₂ ⟶ z₂),
        f₁.1 = f₂.1 → g₁.1 = g₂.1 → (f₁ ≫ g₁).1 = (f₂ ≫ g₂).1 := by
      rintro _ _ _ _ _ _ rfl rfl rfl f₁ g₁ f₂ g₂ hf hg
      rw [Subtype.ext hf, Subtype.ext hg]
    have hcons' : sx.spineToDiagonal (p.interval a (l + 1) hal) =
        (segalHom (p.vertex ⟨a, by omega⟩) (p.vertex ⟨a + 1, by omega⟩) (p.arrow ⟨a, by omega⟩) (p.arrow_src _) (p.arrow_tgt _) ≫
          segalHom (p.vertex ⟨a + 1, by omega⟩) (p.vertex ⟨a + 1 + l, by omega⟩)
            (sx.spineToDiagonal (p.interval (a + 1) l (by omega)))
            (spineToDiagonal_src sx _)
            ((spineToDiagonal_tgt sx (p.interval (a + 1) l (by omega))).trans
              (congrArg p.vertex (Fin.ext (by change a + 1 + l = a + 1 + l; rfl))))).1 :=
      hcons.trans (hcomp_val (congrArg SegalObj.mk hv0) (congrArg SegalObj.mk hv1) (congrArg SegalObj.mk hv2)
        _ _ _ _ ha0 (congrArg sx.spineToDiagonal hsub))
    exact hval.trans hcons'.symm

noncomputable def nerveSegalIso (X : SSet.{u}) [X.IsStrictSegal] :
    nerve (SegalObj X) ≅ X :=
  let sx := SSet.StrictSegal.ofIsStrictSegal X
  NatIso.ofComponents
    (fun d => Equiv.toIso
      { toFun := fun F =>
          sx.spineToSimplex
            { vertex := fun i => (F.obj i).val
              arrow := fun i => (F.map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).1
              arrow_src := fun i => (F.map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.1
              arrow_tgt := fun i => (F.map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.2 }
        invFun := fun x => pathToArrows (X.spine d.unop.len x)
        left_inv := fun F => by
          refine ComposableArrows.ext (fun i => by
            dsimp only [pathToArrows]
            exact congrArg (fun q => (⟨q.vertex i⟩ : SegalObj X)) (sx.spine_spineToSimplex_apply _)) fun i hi => ?_
          let pF : X.Path d.unop.len :=
            { vertex := fun j => (F.obj j).val
              arrow := fun j => (F.map' j.val (j.val + 1) (by omega) (by exact Nat.succ_le_of_lt j.isLt)).1
              arrow_src := fun j => (F.map' j.val (j.val + 1) (by omega) (by exact Nat.succ_le_of_lt j.isLt)).2.1
              arrow_tgt := fun j => (F.map' j.val (j.val + 1) (by omega) (by exact Nat.succ_le_of_lt j.isLt)).2.2 }
          let qF := X.spine d.unop.len (sx.spineToSimplex pF)
          have h1 := ComposableArrows.mkOfObjOfMapSucc_map_succ
            (fun j => (⟨qF.vertex j⟩ : SegalObj X))
            (fun j => (⟨qF.arrow j, qF.arrow_src j, qF.arrow_tgt j⟩ :
              (⟨qF.vertex j.castSucc⟩ : SegalObj X) ⟶ ⟨qF.vertex j.succ⟩))
            i hi
          have heq_lr : ∀ {x y x' y' : SegalObj X} (hL : x = x') (hR : y' = y) (f : x' ⟶ y'),
              (eqToHom hL ≫ f ≫ eqToHom hR).1 = f.1 := by
            rintro _ _ _ _ rfl rfl f; simp
          dsimp only
          change (pathToArrows qF).map' i (i + 1) _ hi = _
          rw [show (pathToArrows qF).map' i (i + 1) _ hi = _ from h1]
          apply Subtype.ext
          rw [heq_lr]
          exact congrArg (fun r => r.arrow ⟨i, hi⟩) (sx.spine_spineToSimplex_apply pF)
        right_inv := fun x => by
          have hp :
              ({ vertex := fun i => ((pathToArrows (X.spine d.unop.len x)).obj i).val
                 arrow := fun i => ((pathToArrows (X.spine d.unop.len x)).map' i.val (i.val + 1)).1
                 arrow_src := fun i => ((pathToArrows (X.spine d.unop.len x)).map' i.val (i.val + 1)).2.1
                 arrow_tgt := fun i => ((pathToArrows (X.spine d.unop.len x)).map' i.val (i.val + 1)).2.2 } :
                X.Path d.unop.len) = X.spine d.unop.len x := by
            apply SSet.Path.ext
            · funext i; rfl
            · funext i
              exact congrArg Subtype.val
                (show (pathToArrows (X.spine d.unop.len x)).map' i.val (i.val + 1) = _ from ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt)
          dsimp only
          rw [hp, sx.spineToSimplex_spine_apply] })
    (fun {m n} θ => by
      ext F
      change sx.spineToSimplex
          { vertex := fun i => (F.obj (θ.unop.toOrderHom i)).val
            arrow := fun i => ((((nerve (SegalObj X)).map θ) F).map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).1
            arrow_src := fun i => ((((nerve (SegalObj X)).map θ) F).map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.1
            arrow_tgt := fun i => ((((nerve (SegalObj X)).map θ) F).map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.2 } =
        X.map θ (sx.spineToSimplex
          { vertex := fun i => (F.obj i).val
            arrow := fun i => (F.map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).1
            arrow_src := fun i => (F.map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.1
            arrow_tgt := fun i => (F.map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.2 })
      apply sx.spineInjective
      change X.spine n.unop.len _ = X.spine n.unop.len _
      let pF : X.Path m.unop.len :=
        { vertex := fun j => (F.obj j).val
          arrow := fun j => (F.map' j.val (j.val + 1) (by omega) (by exact Nat.succ_le_of_lt j.isLt)).1
          arrow_src := fun j => (F.map' j.val (j.val + 1) (by omega) (by exact Nat.succ_le_of_lt j.isLt)).2.1
          arrow_tgt := fun j => (F.map' j.val (j.val + 1) (by omega) (by exact Nat.succ_le_of_lt j.isLt)).2.2 }
      have hsrc_v : ∀ i : Fin (n.unop.len + 1),
          (X.spine n.unop.len (X.map θ (sx.spineToSimplex pF))).vertex i =
          (F.obj (θ.unop.toOrderHom i)).val := by
        intro i
        have hc : SimplexCategory.const ⦋0⦌ ⦋n.unop.len⦌ i ≫ θ.unop =
            SimplexCategory.const ⦋0⦌ ⦋m.unop.len⦌ (θ.unop.toOrderHom i) := by
          ext j : 3; rfl
        exact (Functor.map_comp_apply X θ (SimplexCategory.const ⦋0⦌ ⦋n.unop.len⦌ i).op (sx.spineToSimplex pF)).symm.trans
          ((congrArg (fun g : ⦋0⦌ ⟶ ⦋m.unop.len⦌ => X.map g.op (sx.spineToSimplex pF)) hc).trans
            (by simpa [pF] using sx.spineToSimplex_vertex (θ.unop.toOrderHom i) pF))
      have hsrc_a : ∀ i : Fin n.unop.len,
          (X.spine n.unop.len (X.map θ (sx.spineToSimplex pF))).arrow i =
          (F.map' (θ.unop.toOrderHom i.castSucc).val (θ.unop.toOrderHom i.succ).val
            (θ.unop.toOrderHom.monotone (Fin.castSucc_le_succ i))
            (Nat.le_of_lt_succ (θ.unop.toOrderHom i.succ).isLt)).1 := by
        intro i
        let a := (θ.unop.toOrderHom i.castSucc).val
        let b := (θ.unop.toOrderHom i.succ).val
        have hab : a ≤ b := θ.unop.toOrderHom.monotone (Fin.castSucc_le_succ i)
        have hblt : b ≤ m.unop.len := Nat.le_of_lt_succ (θ.unop.toOrderHom i.succ).isLt
        have hcomp : SimplexCategory.mkOfSucc i ≫ θ.unop =
            SimplexCategory.intervalEdge a (b - a) (by change a + (b - a) ≤ m.unop.len; omega) := by
          ext j : 3
          fin_cases j
          · apply Fin.ext; change a = a; rfl
          · apply Fin.ext; change b = a + (b - a); omega
        have hstep : (X.spine n.unop.len (X.map θ (sx.spineToSimplex pF))).arrow i =
            sx.spineToDiagonal (pF.interval a (b - a) (by omega)) :=
          (Functor.map_comp_apply X θ (SimplexCategory.mkOfSucc i).op (sx.spineToSimplex pF)).symm.trans
            ((congrArg (fun g : ⦋1⦌ ⟶ ⦋m.unop.len⦌ => X.map g.op (sx.spineToSimplex pF)) hcomp).trans
              (sx.spineToSimplex_edge pF a (b - a) (by omega)))
        have hpa := pathToArrows_map' pF (b - a) a (by omega)
        have hFeq : pathToArrows pF = F := by
          refine ComposableArrows.ext (fun _ => rfl) fun j hj => ?_
          have hm := ComposableArrows.mkOfObjOfMapSucc_map_succ
            (fun k => (⟨pF.vertex k⟩ : SegalObj X))
            (fun k => (⟨pF.arrow k, pF.arrow_src k, pF.arrow_tgt k⟩ :
              (⟨pF.vertex k.castSucc⟩ : SegalObj X) ⟶ ⟨pF.vertex k.succ⟩))
            j hj
          have heq_lr : ∀ {x y x' y' : SegalObj X} (hL : x = x') (hR : y' = y) (f : x' ⟶ y'),
              (eqToHom hL ≫ f ≫ eqToHom hR).1 = f.1 := by
            rintro _ _ _ _ rfl rfl f; simp
          change (pathToArrows pF).map' j (j + 1) _ hj = _
          rw [show (pathToArrows pF).map' j (j + 1) _ hj = _ from hm]
          apply Subtype.ext
          exact (heq_lr _ _ _).symm
        have hmap_val : ∀ (G₁ G₂ : ComposableArrows (SegalObj X) m.unop.len) (b₁ b₂ : ℕ),
            G₁ = G₂ → b₁ = b₂ → (h1 : a ≤ b₁) → (h2 : b₁ ≤ m.unop.len) → (h3 : a ≤ b₂) → (h4 : b₂ ≤ m.unop.len) →
            (G₁.map' a b₁ h1 h2).1 = (G₂.map' a b₂ h3 h4).1 := by
          rintro _ _ _ _ rfl rfl _ _ _ _; rfl
        have hval : sx.spineToDiagonal (pF.interval a (b - a) (by omega)) =
            (F.map' a b hab hblt).1 :=
          (congrArg Subtype.val hpa).symm.trans
            (hmap_val (pathToArrows pF) F (a + (b - a)) b hFeq (by omega)
              (by omega) (by omega) hab hblt)
        exact hstep.trans hval
      let pθ : X.Path n.unop.len :=
        { vertex := fun i => (F.obj (θ.unop.toOrderHom i)).val
          arrow := fun i => ((((nerve (SegalObj X)).map θ) F).map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).1
          arrow_src := fun i => ((((nerve (SegalObj X)).map θ) F).map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.1
          arrow_tgt := fun i => ((((nerve (SegalObj X)).map θ) F).map' i.val (i.val + 1) (by omega) (by exact Nat.succ_le_of_lt i.isLt)).2.2 }
      apply SSet.Path.ext
      · funext i
        exact (congrArg (fun q => q.vertex i) (sx.spine_spineToSimplex_apply pθ)).trans (hsrc_v i).symm
      · funext i
        exact (congrArg (fun q => q.arrow i) (sx.spine_spineToSimplex_apply pθ)).trans (hsrc_a i).symm)

lemma catToSegalSSet_isEquivalence : catToSegalSSet.{u}.IsEquivalence := by
  have : catToSegalSSet.{u}.Faithful :=
    ⟨fun {C D} F G h => nerveFunctor.map_injective (congrArg (ObjectProperty.ι _).map h)⟩
  have : catToSegalSSet.{u}.Full :=
    ⟨fun {C D} α => by
      obtain ⟨F, hF⟩ := nerveFunctor.map_surjective ((ObjectProperty.ι _).map α)
      exact ⟨F, ObjectProperty.hom_ext _ hF⟩⟩
  have : catToSegalSSet.{u}.EssSurj :=
    ⟨fun Y => by
      have : Y.obj.IsStrictSegal := Y.property
      refine ⟨Cat.of (SegalObj Y.obj), ⟨ObjectProperty.isoMk _ (nerveSegalIso Y.obj)⟩⟩⟩
  exact {}

/-! ### Part 5: `catToPullback` is an equivalence -/

lemma catToPullback_isEquivalence : catToPullback.{u}.IsEquivalence := by
  have : pathNerve.{u}.Full := pathNerve_full
  have : pathNerve.{u}.Faithful := pathNerve_faithful
  haveI : catToPullback.{u}.Faithful :=
    ⟨fun {C D} F G h => nerveFunctor.map_injective (congrArg SegalPullbackHom.mapX h)⟩
  haveI : catToPullback.{u}.Full :=
    ⟨fun {C D} φ => by
      obtain ⟨F, hF⟩ := nerveFunctor.map_surjective φ.mapX
      have hG : forgetToGraph.map F = φ.mapG := by
        apply pathNerve.map_injective
        have h1 : pathNerve.map (forgetToGraph.map F) ≫ (pathNerveForgetIso.app D).hom =
            (pathNerveForgetIso.app C).hom ≫ restrictPath.map (nerveFunctor.map F) :=
          pathNerveForgetIso.hom.naturality F
        have h2 : pathNerve.map φ.mapG ≫ (pathNerveForgetIso.app D).hom =
            (pathNerveForgetIso.app C).hom ≫ restrictPath.map φ.mapX := φ.comm
        rw [hF] at h1
        exact (cancel_mono (pathNerveForgetIso.app D).hom).mp (h1.trans h2.symm)
      refine ⟨F, ?_⟩
      change SegalPullbackHom (catToPullback.obj C) (catToPullback.obj D) at φ
      cases φ with
      | mk mG mX hc =>
        dsimp at hF hG
        subst hF; subst hG; rfl⟩
  haveI : catToPullback.{u}.EssSurj :=
    ⟨fun P => by
      have : P.sset.IsStrictSegal :=
        (strictSegal_iff_essImage P.sset).mpr ⟨P.graph, ⟨P.iso.symm⟩⟩
      let C : Cat.{u, u} := Cat.of (SegalObj P.sset)
      let eX : nerveFunctor.obj C ≅ P.sset := nerveSegalIso P.sset
      let isoPN : pathNerve.obj (forgetToGraph.obj C) ≅ pathNerve.obj P.graph :=
        pathNerveForgetIso.app C ≪≫ restrictPath.mapIso eX ≪≫ P.iso.symm
      let eG : forgetToGraph.obj C ≅ P.graph :=
        (Functor.FullyFaithful.ofFullyFaithful pathNerve.{u}).preimageIso isoPN
      have hcomm_hom :
          pathNerve.map eG.hom ≫ P.iso.hom =
            (pathNerveForgetIso.app C).hom ≫ restrictPath.map eX.hom := by
        have h := (Functor.FullyFaithful.ofFullyFaithful pathNerve.{u}).map_preimage isoPN.hom
        change pathNerve.map ((Functor.FullyFaithful.ofFullyFaithful pathNerve.{u}).preimage isoPN.hom) ≫ P.iso.hom = _
        rw [h]
        simp [isoPN]
      have hcomm_inv :
          pathNerve.map eG.inv ≫ (pathNerveForgetIso.app C).hom =
            P.iso.hom ≫ restrictPath.map eX.inv := by
        have h := congrArg (fun α => pathNerve.map eG.inv ≫ α ≫ restrictPath.map eX.inv) hcomm_hom
        dsimp at h
        simp only [← Category.assoc, ← Functor.map_comp, eG.inv_hom_id, Functor.map_id,
          Category.id_comp] at h
        simp only [Category.assoc, ← Functor.map_comp, eX.hom_inv_id, Functor.map_id,
          Category.comp_id] at h
        exact h.symm
      exact ⟨C, ⟨{ hom := ⟨eG.hom, eX.hom, hcomm_hom⟩
                   inv := ⟨eG.inv, eX.inv, hcomm_inv⟩
                   hom_inv_id := by
                     have hext : ∀ (a b : SegalPullbackHom (catToPullback.obj C) (catToPullback.obj C)),
                         a.mapG = b.mapG → a.mapX = b.mapX → a = b := by
                       rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl; rfl
                     exact hext _ _ eG.hom_inv_id eX.hom_inv_id
                   inv_hom_id := by
                     have hext : ∀ (a b : SegalPullbackHom P P),
                         a.mapG = b.mapG → a.mapX = b.mapX → a = b := by
                       rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl; rfl
                     exact hext _ _ eG.inv_hom_id eX.inv_hom_id }⟩⟩⟩
  exact {}

end OMA_mo_384759_proof

theorem OMA.solution : type_of% @OMA.S_mo_384759.main :=
  ⟨⟨OMA_mo_384759_proof.pathToSimplex_bijective,
    OMA_mo_384759_proof.pathToSimplex_faithful⟩,
   ⟨OMA_mo_384759_proof.pathNerve_full,
    OMA_mo_384759_proof.pathNerve_faithful⟩,
   OMA_mo_384759_proof.strictSegal_iff_essImage,
   ⟨OMA_mo_384759_proof.catToSegalSSet, rfl,
    OMA_mo_384759_proof.catToSegalSSet_isEquivalence⟩,
   OMA_mo_384759_proof.catToPullback_isEquivalence⟩
