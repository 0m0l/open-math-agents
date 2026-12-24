import OMAStatements.S_mo_322890
import Mathlib

open OMA.S_mo_322890

namespace OMA.P_mo_322890

noncomputable def mkModel {d : Nat} {K : OMA.S_mo_322890.SSet} (i : SSetHom (boundarySimplex d) K)
    (p : SSetHom K (standardSimplex d))
    (hp : ∀ n x, p.app n (i.app n x) = (boundaryInclMap d).app n x) : SubdivModel d := by
  classical
  have hinj : ∀ n, Function.Injective (i.app n) := by
    intro n x y h
    apply Subtype.ext
    have hh := congrArg (p.app n) h
    rw [hp, hp] at hh
    exact hh
  have hb : ∀ n (y : K.obj n),
      (if ∃ x, i.app n x = y then false else true) = false → ∃ x, i.app n x = y := by
    intro n y h
    by_cases H : ∃ x, i.app n x = y
    · exact H
    · simp [H] at h
  refine {
    space := K
    boundaryIncl := i
    approx := p
    approx_boundary := hp
    isInterior := fun n y => if ∃ x, i.app n x = y then false else true
    isInterior_boundary := ?_
    toBoundary := fun n y h => Classical.choose (hb n y h)
    boundaryIncl_toBoundary := ?_
    toBoundary_boundaryIncl := ?_ }
  · intro n x
    simp
  · intro n y h
    exact Classical.choose_spec (hb n y h)
  · intro n x
    apply hinj n
    exact Classical.choose_spec (hb n (i.app n x) (by simp))

lemma stepExists : ∃ K L : OMA.S_mo_322890.SSet, Nonempty (LocalSubdivStep K L) := by
  let S := standardSimplex 0
  let B := boundarySimplex 0
  let i := boundaryInclMap 0
  let M := mkModel i (ssetId S) (fun _ _ => rfl)
  have hP : IsLocalSubdivPushout B (ssetId B) M S i (ssetId S) := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro Z u v h
    exact ⟨v, h, fun _ _ => rfl, fun w _ hw => hw⟩
  refine ⟨S, S, ⟨?_⟩⟩
  exact { dim := 0, base := B, attach := ssetId B, model := M,
          stdModel := M, stdModel_is_std := rfl, inlK := i, inrK := ssetId S,
          pushoutK := hP, inlL := i, inrL := ssetId S, pushoutL := hP,
          approx := ssetId S, approx_fixes_base := fun _ _ => rfl }

lemma finerHom {K L : OMA.S_mo_322890.SSet} (h : IsFiner K L) : Nonempty (SSetHom K L) := by
  induction h with
  | refl L => exact ⟨ssetId L⟩
  | iso e => exact ⟨e.toHom⟩
  | step s => exact ⟨s.approx⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨f⟩ := ih₁
    obtain ⟨g⟩ := ih₂
    exact ⟨⟨fun n x => g.app n (f.app n x), fun α x => by rw [f.naturality, g.naturality]⟩⟩

lemma cone (C : OrderedSimpComplex) (a : C.V) (ht : ∀ v, C.le v a)
    (ha : C.IsFace (fun _ : Fin 1 => a))
    (hf : ∀ n (f g : Fin (n+1) → C.V), C.IsFace f →
      (∀ i, g i = f i ∨ g i = a) → C.IsFace g) :
    IsSimpliciallyContractible (nerve C) := by
  let v : (nerve C).obj 0 := ⟨fun _ => a, fun _ _ _ => C.le_refl a, ha⟩
  refine ⟨v, ⟨{ hom := { app := ?_, naturality := ?_ }, at_zero := ?_, at_one := ?_ }⟩⟩
  · intro n p
    let g := fun i => if (p.2.toFun i).val = 0 then p.1.val i else a
    refine ⟨g, ?_, hf n p.1.val g p.1.property.2 ?_⟩
    · intro i j hij
      have h := p.2.monotone i j hij
      change C.le (g i) (g j)
      dsimp [g]
      split_ifs with hi hj hj
      · exact p.1.property.1 i j hij
      · exact ht _
      · omega
      · exact C.le_refl _
    · intro i
      dsimp [g]
      split_ifs <;> simp
  · intro m n α x
    rfl
  · intro n x
    rfl
  · intro n x
    rfl

def eEmb (i : Fin 2) : EdgeVert := if i = 0 then .v0 else .v1
def sEmb (i : Fin 3) : Star2Vert := if i = 0 then .v0 else if i = 1 then .v1 else .v2
def eProj : EdgeVert → Fin 2 | .v0 => 0 | _ => 1
def sProj : Star2Vert → Fin 3 | .v0 => 0 | .v1 => 1 | _ => 2
def tProj : EdgeInTriVert → Fin 3 | .v0 => 0 | .v1 => 1 | .vm => 1 | .v2 => 2
def tEmb : EdgeVert → EdgeInTriVert | .v0 => .v0 | .v1 => .v1 | .vm => .vm
def bProj : Bary2Vert → Fin 3
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s01 => 1 | _ => 2

def edgeP : CombSubdivMap edgeSubdivComplex (stdComplex 1) :=
  ⟨eProj, by intro u v; cases u <;> cases v <;> simp [edgeSubdivComplex, edgeVertRank, eProj, stdComplex], fun _ _ => trivial⟩
def starP : CombSubdivMap star2SubdivComplex (stdComplex 2) :=
  ⟨sProj, by intro u v; cases u <;> cases v <;> simp [star2SubdivComplex, star2VertRank, sProj, stdComplex], fun _ _ => trivial⟩
def triP : CombSubdivMap edgeInTriComplex (stdComplex 2) :=
  ⟨tProj, by intro u v; cases u <;> cases v <;> simp [edgeInTriComplex, edgeInTriRank, tProj, stdComplex], fun _ _ => trivial⟩
def baryP : CombSubdivMap barycentricSd2Complex (stdComplex 2) :=
  ⟨bProj, by intro u v; cases u <;> cases v <;> simp [barycentricSd2Complex, bary2Le, bProj, stdComplex], fun _ _ => trivial⟩
def triJ : CombSubdivMap edgeSubdivComplex edgeInTriComplex := by
  refine ⟨tEmb, ?_, ?_⟩
  · intro u v; cases u <;> cases v <;> simp [edgeSubdivComplex, edgeInTriComplex, edgeVertRank, edgeInTriRank, tEmb]
  · intro n f h
    change (∀ i, f i = .v0 ∨ f i = .vm) ∨ (∀ i, f i = .v1 ∨ f i = .vm) at h
    change (∀ i, tEmb (f i) ≠ .v1) ∨ (∀ i, tEmb (f i) ≠ .v0)
    rcases h with h | h
    · left; intro i; rcases h i with hi | hi <;> simp [hi, tEmb]
    · right; intro i; rcases h i with hi | hi <;> simp [hi, tEmb]

def inclHom {d : Nat} {C : OrderedSimpComplex} (e : Fin (d+1) → C.V)
    (hm : ∀ i j, i.val ≤ j.val → C.le (e i) (e j))
    (hf : ∀ n (x : (boundarySimplex d).obj n), C.IsFace (fun i => e (x.val.toFun i))) :
    SSetHom (boundarySimplex d) (nerve C) :=
  ⟨fun n x => ⟨fun i => e (x.val.toFun i), fun i j h => hm _ _ (x.val.monotone i j h), hf n x⟩,
   fun _ _ => rfl⟩

def projHom {d : Nat} {C : OrderedSimpComplex} (p : CombSubdivMap C (stdComplex d)) :
    SSetHom (nerve C) (standardSimplex d) :=
  ⟨fun _ x => ⟨fun i => p.onVert (x.val i), fun i j h => p.mono _ _ (x.property.1 i j h)⟩,
   fun _ _ => rfl⟩

def edgeI : SSetHom (boundarySimplex 1) (nerve edgeSubdivComplex) := by
  refine inclHom eEmb ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [edgeSubdivComplex, edgeVertRank, eEmb]
  · intro n x
    obtain ⟨j, hj⟩ := x.property
    change (∀ i, eEmb (x.val.toFun i) = .v0 ∨ eEmb (x.val.toFun i) = .vm) ∨
      (∀ i, eEmb (x.val.toFun i) = .v1 ∨ eEmb (x.val.toFun i) = .vm)
    fin_cases j
    · right; intro i
      have h : x.val.toFun i ≠ 0 := hj i
      exact Or.inl (by simp [eEmb, h])
    · left; intro i
      have h : x.val.toFun i = 0 := by
        have hh := hj i
        generalize eq : x.val.toFun i = v at hh ⊢
        fin_cases v <;> simp_all
      simp [eEmb, h]

def starI : SSetHom (boundarySimplex 2) (nerve star2SubdivComplex) := by
  refine inclHom sEmb ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [star2SubdivComplex, star2VertRank, sEmb]
  · intro n x
    obtain ⟨j, hj⟩ := x.property
    change (∀ i, sEmb (x.val.toFun i) ≠ .v2) ∨ (∀ i, sEmb (x.val.toFun i) ≠ .v1) ∨
      (∀ i, sEmb (x.val.toFun i) ≠ .v0)
    fin_cases j
    · right; right; intro i
      have hh := hj i
      generalize eq : x.val.toFun i = v at hh ⊢
      fin_cases v <;> simp_all [sEmb] <;> intro hc <;> cases hc
    · right; left; intro i
      have hh := hj i
      generalize eq : x.val.toFun i = v at hh ⊢
      fin_cases v <;> simp_all [sEmb] <;> intro hc <;> cases hc
    · left; intro i
      have hh := hj i
      generalize eq : x.val.toFun i = v at hh ⊢
      fin_cases v <;> simp_all [sEmb] <;> intro hc <;> cases hc

lemma monoExt {n d : Nat} {a b : MonoMap n d} (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  cases h
  rfl

noncomputable def edgeM : SubdivModel 1 :=
  mkModel edgeI (projHom edgeP) (by
    intro n x
    apply monoExt
    funext i
    change eProj (eEmb (x.val.toFun i)) = x.val.toFun i
    generalize eq : x.val.toFun i = v
    fin_cases v <;> rfl)

noncomputable def starM : SubdivModel 2 :=
  mkModel starI (projHom starP) (by
    intro n x
    apply monoExt
    funext i
    change sProj (sEmb (x.val.toFun i)) = x.val.toFun i
    generalize eq : x.val.toFun i = v
    fin_cases v <;> rfl)

lemma edgeCone : IsSimpliciallyContractible (nerve edgeSubdivComplex) := by
  apply cone _ EdgeVert.vm
  · intro v; cases v <;> simp [edgeSubdivComplex, edgeVertRank]
  · exact Or.inl (fun _ => Or.inr rfl)
  · intro n f g h hg
    change (∀ i, f i = .v0 ∨ f i = .vm) ∨ (∀ i, f i = .v1 ∨ f i = .vm) at h
    change (∀ i, g i = .v0 ∨ g i = .vm) ∨ (∀ i, g i = .v1 ∨ g i = .vm)
    rcases h with h | h
    · left; intro i; rcases hg i with hi | hi; exact hi ▸ h i; exact Or.inr hi
    · right; intro i; rcases hg i with hi | hi; exact hi ▸ h i; exact Or.inr hi

lemma starCone : IsSimpliciallyContractible (nerve star2SubdivComplex) := by
  apply cone _ Star2Vert.vc
  · intro v; cases v <;> simp [star2SubdivComplex, star2VertRank]
  · exact Or.inl (fun _ => by intro h; cases h)
  · intro n f g h hg
    change (∀ i, f i ≠ .v2) ∨ (∀ i, f i ≠ .v1) ∨ (∀ i, f i ≠ .v0) at h
    change (∀ i, g i ≠ .v2) ∨ (∀ i, g i ≠ .v1) ∨ (∀ i, g i ≠ .v0)
    rcases h with h | h | h
    · left; intro i; rcases hg i with hi | hi; exact hi ▸ h i; rw [hi]; intro hc; cases hc
    · right; left; intro i; rcases hg i with hi | hi; exact hi ▸ h i; rw [hi]; intro hc; cases hc
    · right; right; intro i; rcases hg i with hi | hi; exact hi ▸ h i; rw [hi]; intro hc; cases hc

lemma triCone : IsSimpliciallyContractible (nerve edgeInTriComplex) := by
  apply cone _ EdgeInTriVert.v2
  · intro v; cases v <;> simp [edgeInTriComplex, edgeInTriRank]
  · exact Or.inl (fun _ => by intro h; cases h)
  · intro n f g h hg
    change (∀ i, f i ≠ .v1) ∨ (∀ i, f i ≠ .v0) at h
    change (∀ i, g i ≠ .v1) ∨ (∀ i, g i ≠ .v0)
    rcases h with h | h
    · left; intro i; rcases hg i with hi | hi; exact hi ▸ h i; rw [hi]; intro hc; cases hc
    · right; intro i; rcases hg i with hi | hi; exact hi ▸ h i; rw [hi]; intro hc; cases hc

def point (d : Nat) (i : Fin (d+1)) : MonoMap 0 d := ⟨fun _ => i, fun _ _ _ => Nat.le_refl _⟩

lemma vertices {d : Nat} {C : OrderedSimpComplex} (s : SSetHom (standardSimplex d) (nerve C))
    (i : Fin (d+1)) : (s.app d (monoId d)).val i = (s.app 0 (point d i)).val 0 := by
  exact congrArg (fun x : (nerve C).obj 0 => x.val 0) (s.naturality (point d i) (monoId d)).symm

lemma noEdge : ¬ ∃ s : SSetHom (standardSimplex 1) edgeM.space,
    ∀ n x, s.app n ((boundaryInclMap 1).app n x) = edgeM.boundaryIncl.app n x := by
  rintro ⟨s, h⟩
  let x0 : (boundarySimplex 1).obj 0 := ⟨point 1 0, ⟨1, fun _ => by change (0 : Fin 2) ≠ 1; decide⟩⟩
  let x1 : (boundarySimplex 1).obj 0 := ⟨point 1 1, ⟨0, fun _ => by change (1 : Fin 2) ≠ 0; decide⟩⟩
  have h0 := congrArg (fun x : (nerve edgeSubdivComplex).obj 0 => x.val 0) (h 0 x0)
  have h1 := congrArg (fun x : (nerve edgeSubdivComplex).obj 0 => x.val 0) (h 0 x1)
  change (s.app 0 (point 1 0)).val 0 = EdgeVert.v0 at h0
  change (s.app 0 (point 1 1)).val 0 = EdgeVert.v1 at h1
  let w := s.app 1 (monoId 1)
  have h0' : w.val 0 = EdgeVert.v0 := (vertices s 0).trans h0
  have h1' : w.val 1 = EdgeVert.v1 := (vertices s 1).trans h1
  have hw := w.property.2
  change (∀ i, w.val i = .v0 ∨ w.val i = .vm) ∨ (∀ i, w.val i = .v1 ∨ w.val i = .vm) at hw
  rcases hw with hw | hw
  · simpa [h1'] using hw 1
  · simpa [h0'] using hw 0

lemma noBary : ¬ ∃ f : Star2Vert → Bary2Vert, ∃ g : Bary2Vert → Star2Vert,
    ∀ b, f (g b) = b := by
  rintro ⟨f,g,h⟩
  let e : Fin 5 → Bary2Vert := ![.s0,.s1,.s2,.s01,.s02]
  have he : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  let r : Star2Vert → Fin 4 := fun v => ⟨star2VertRank v, by cases v <;> decide⟩
  have hr : Function.Injective r := by
    intro i j; cases i <;> cases j <;> decide
  have hg : Function.Injective g := Function.LeftInverse.injective h
  have hh := Fintype.card_le_of_injective (fun i => r (g (e i))) (hr.comp (hg.comp he))
  simpa using hh

def starEdge (a b : Star2Vert) (h : star2SubdivComplex.le a b)
    (hf : star2SubdivComplex.IsFace (fun i : Fin 2 => if i = 0 then a else b)) :
    (nerve star2SubdivComplex).obj 1 :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> first | exact h | apply star2SubdivComplex.le_refl, hf⟩

lemma hitTrue (m d : Nat) (f : Fin (m+1) → Fin (d+1)) (j : Fin (d+1))
    (k : Nat) (hk : k ≤ m+1) :
    finHitFrom m d f j k = true ↔ ∃ i, i.val < k ∧ f i = j := by
  induction k with
  | zero => simp [finHitFrom]
  | succ k ih =>
    have hk' : k < m+1 := by omega
    rw [finHitFrom, dif_pos hk']
    by_cases he : f ⟨k,hk'⟩ = j
    · simp [he]
      exact ⟨⟨k,hk'⟩, Nat.le_refl _, he⟩
    · have hv : (f ⟨k,hk'⟩).val ≠ j.val := fun h => he (Fin.ext h)
      simp only [beq_iff_eq, hv, if_false]
      rw [ih (by omega)]
      constructor
      · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        refine ⟨i, ?_, h⟩
        by_contra H
        have hi' : i = ⟨k,hk'⟩ := Fin.ext (by change i.val = k; omega)
        exact he (hi' ▸ h)

lemma allTrue (m d : Nat) (f : Fin (m+1) → Fin (d+1)) (k : Nat) (hk : k ≤ d+1) :
    allHitBelow m d f k = true ↔ ∀ j : Fin (d+1), j.val < k → ∃ i, f i = j := by
  induction k with
  | zero => simp [allHitBelow]
  | succ k ih =>
    have hk' : k < d+1 := by omega
    rw [allHitBelow, dif_pos hk', Bool.and_eq_true, hitTrue _ _ _ _ _ (Nat.le_refl _), ih (by omega)]
    constructor
    · rintro ⟨h, h'⟩ j hj
      by_cases H : j.val < k
      · exact h' j H
      · have e : j = ⟨k,hk'⟩ := Fin.ext (by change j.val = k; omega)
        obtain ⟨i, _, hi⟩ := h
        exact ⟨i, e.symm ▸ hi⟩
    · intro h
      obtain ⟨i, hi⟩ := h ⟨k,hk'⟩ (Nat.lt_succ_self _)
      exact ⟨⟨i, i.isLt, hi⟩, fun j hj => h j (by omega)⟩

end OMA.P_mo_322890

open OMA.P_mo_322890

theorem OMA.solution : type_of% @OMA.S_mo_322890.main := by
  refine ⟨⟨fun _ _ _ _ => stepExists, fun L => ⟨IsFiner.refl L⟩,
    ?_, fun _ _ h => finerHom h⟩, ?_, ?_, ?_⟩
  · rintro K M L ⟨h⟩ ⟨h'⟩; exact ⟨IsFiner.trans h h'⟩
  · refine ⟨⟨edgeM, rfl, edgeCone, noEdge⟩, starM, rfl, starCone, noBary, ?_⟩
    let e01 := starEdge .v0 .v1 (by simp [star2SubdivComplex, star2VertRank]) (Or.inl (fun i => by fin_cases i <;> intro h <;> cases h))
    let e02 := starEdge .v0 .v2 (by simp [star2SubdivComplex, star2VertRank]) (Or.inr (Or.inl (fun i => by fin_cases i <;> intro h <;> cases h)))
    let e12 := starEdge .v1 .v2 (by simp [star2SubdivComplex, star2VertRank]) (Or.inr (Or.inr (fun i => by fin_cases i <;> intro h <;> cases h)))
    refine ⟨e01,e02,e12, ?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> intro h <;> cases h
  · refine ⟨triCone, ⟨triP, triJ, rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
    rintro ⟨f,h0,h1,h2⟩
    have ha := (vertices f 0).trans h0
    have hb := (vertices f 1).trans h1
    have hw := (f.app 2 (monoId 2)).property.2
    change (∀ i, (f.app 2 (monoId 2)).val i ≠ .v1) ∨
      (∀ i, (f.app 2 (monoId 2)).val i ≠ .v0) at hw
    rcases hw with hw | hw
    · exact hw 1 hb
    · exact hw 0 ha
  · refine ⟨⟨edgeP,rfl,rfl,fun _ => rfl⟩, ⟨starP,rfl,rfl,rfl,fun _ => rfl⟩,
      ⟨baryP,rfl,rfl,rfl,fun _ => rfl⟩, ?_⟩
    intro d n a
    classical
    have h := allTrue n d a.toFun (d+1) (Nat.le_refl _)
    unfold isSurjBool
    simp only [Fin.isLt, true_implies] at h
    rw [← Bool.not_eq_true, h]
    push_neg
    rfl
