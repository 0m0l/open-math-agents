import OMAStatements.S_mo_364205
import Mathlib

open OMA.S_mo_364205

namespace BMProof

abbrev groupOf {G : Type} (B : AbGroup G) : AddCommGroup G := by
  letI : Zero G := ⟨B.zero⟩
  letI : Add G := ⟨B.add⟩
  letI : Neg G := ⟨B.neg⟩
  exact { AddGroup.ofLeftAxioms B.add_assoc B.zero_add B.add_left_neg with
    add_comm := B.add_comm }

lemma total {I G : Type} (B : AbGroup G) (f : I → G) (L : List I)
    (hn : L.Nodup) (hs : ∀ i, i ∉ L → f i = B.zero) :
    letI := groupOf B
    listSum B L f = ∑ᶠ i, f i := by
  classical
  let _ := groupOf B
  have sub : Function.support f ⊆ (L.toFinset : Set I) := by
    intro i hi
    exact List.mem_toFinset.mpr (by_contra fun h => hi (hs i h))
  rw [finsum_eq_sum_of_support_subset f sub]
  clear sub hs
  induction L with
  | nil => exact (Finset.sum_empty.symm : (0 : G) = ∑ i ∈ (∅ : Finset I), f i)
  | cons i l ih =>
    obtain ⟨h, hd⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h), listSum, ih hd]
    rfl

variable (D : BrauerReciprocityData) (S : BrauerManinSystem D)

def value (P : AdelicPt D S) (A : S.BrVt) (v : D.Place) :=
  (D.inv v).toFun (S.eval v A (P.1 v))

lemma orth (P : AdelicPt D S) (A : S.BrVt) :
    letI := groupOf D.QmodZ
    BrauerOrthogonal D S A P ↔ (∑ᶠ v, value D S P A v) = 0 := by
  let _ := groupOf D.QmodZ
  constructor
  · intro h
    obtain ⟨l, hn, hs⟩ := S.eval_fin_supp A P
    exact (total D.QmodZ (value D S P A) l hn hs).symm.trans (h l hn hs)
  · intro h l hn hs
    exact (total D.QmodZ (value D S P A) l hn hs).trans h

lemma finiteVal (P : AdelicPt D S) (A : S.BrVt) :
    letI := groupOf D.QmodZ
    Function.HasFiniteSupport (value D S P A) := by
  let _ := groupOf D.QmodZ
  obtain ⟨l, _, hs⟩ := S.eval_fin_supp A P
  exact l.finite_toSet.subset fun i hi => by_contra fun h => hi (hs i h)

lemma globalOrth (P : AdelicPt D S) (A : S.BrVt) (a : D.BrKt)
    (e : ∀ v, S.eval v A (P.1 v) = (D.loc v).toFun a) :
    BrauerOrthogonal D S A P := by
  let _ := groupOf D.QmodZ
  obtain ⟨l, hn, hs, hz⟩ := D.global_reciprocity a
  apply (orth D S P A).2
  simp only [value, e]
  exact (total D.QmodZ _ l hn hs).symm.trans hz

lemma first : part1_brauer_manin_fundamentals := by
  intro D S
  have rat : ∀ p, InBrauerManinSet D S (diagAdelic D S p) := by
    intro p A
    obtain ⟨a, h⟩ := S.eval_rat A p
    exact globalOrth D S _ A a h
  have c : ∀ P A, IsConstantBrauer D S A → BrauerOrthogonal D S A P := by
    rintro P _ ⟨a, rfl⟩
    exact globalOrth D S P _ a fun v => S.eval_const v a _
  refine ⟨rat, fun h p => h _ (rat p), c, ?_, fun h P A => c P A (h A)⟩
  intro P A B hc
  let _ := groupOf D.QmodZ
  let C := S.BrV.sub A B
  have hC := (orth D S P C).1 (c P C hc)
  have eq : value D S P A = fun v => value D S P C v + value D S P B v := by
    have e : S.BrV.add C B = A := by
      unfold C AbGroup.sub
      rw [S.BrV.add_assoc, S.BrV.add_left_neg, S.BrV.add_comm, S.BrV.zero_add]
    funext v
    conv => lhs; rw [← e]
    unfold value
    rw [S.eval_add, (D.inv v).map_add]
    rfl
  rw [orth, orth, eq, finsum_add_distrib (finiteVal D S P C) (finiteVal D S P B),
    hC, zero_add]

lemma second : part2_strict_inclusion_vs_rational := by
  intro D S proper allC v w P Q ne inj sep
  let _ := D.decPlace
  let R : AdelicPt D S :=
    ⟨fun i => if i = v then S.embed i P else S.embed i Q, proper _⟩
  refine ⟨R, (first D S).2.2.2.2 allC R, ?_⟩
  intro T h
  have coord (i : D.Place) :
      S.embed i T = if i = v then S.embed i P else S.embed i Q :=
    congrArg (fun X : AdelicPt D S => X.1 i) h
  have e := inj T P (by simpa using coord v)
  subst T
  exact sep (by simpa [Ne.symm ne] using coord w)

def Z : AbGroup ℤ :=
  ⟨0, (· + ·), Neg.neg, add_assoc, zero_add, neg_add_cancel, add_comm⟩

def places : BrauerReciprocityData where
  Place := Bool
  decPlace := inferInstance
  BrKt := ℤ
  BrK := Z
  BrKv := fun _ => ℤ
  BrKvGrp := fun _ => Z
  QZt := ℤ
  QmodZ := Z
  loc := fun _ => ⟨fun _ => 0, fun _ _ => rfl⟩
  inv := fun _ => ⟨id, fun _ _ => rfl⟩
  global_reciprocity := fun _ => ⟨[], List.nodup_nil, fun _ _ => rfl, rfl⟩

def coords (p : PythagoreanTriple) : ℚ × ℚ :=
  ((p.x : ℚ) / p.z, (p.y : ℚ) / p.z)

def conic : BrauerManinSystem places where
  RatPt := Set.range coords
  LocPt := fun _ => Set.range coords
  embed := fun _ => id
  isAdelic := fun _ => True
  diag_adelic := fun _ => trivial
  BrVt := ℤ
  BrV := Z
  constMap := ⟨id, fun _ _ => rfl⟩
  eval := fun _ _ _ => (0 : ℤ)
  eval_add := fun _ _ _ _ => rfl
  eval_const := fun _ _ _ => rfl
  eval_rat := fun _ _ => ⟨(0 : ℤ), fun _ => rfl⟩
  eval_fin_supp := fun _ _ => ⟨[], List.nodup_nil, fun _ _ => rfl⟩

def point (p : PythagoreanTriple) : Set.range coords := ⟨coords p, p, rfl⟩

lemma third : part3_concrete_quadric := by
  have hc : ∀ A, IsConstantBrauer places conic A := fun A => ⟨A, rfl⟩
  refine ⟨places, conic, point, ?_, ?_, ⟨(1 : ℤ), Int.one_ne_zero⟩, hc,
    (first places conic).2.2.2.2 hc, ?_⟩
  · intro p q
    have hp : (p.z : ℚ) ≠ 0 := by exact_mod_cast p.z_ne_zero
    have hq : (q.z : ℚ) ≠ 0 := by exact_mod_cast q.z_ne_zero
    change point p = point q ↔ _
    simp only [point, Subtype.mk.injEq, coords, Prod.mk.injEq, div_eq_div_iff hp hq]
    norm_cast
  · rintro ⟨r, p, rfl⟩
    exact ⟨p, rfl⟩
  · let p : PythagoreanTriple := ⟨1, 0, 1, by decide, by decide⟩
    let q : PythagoreanTriple := ⟨0, 1, 1, by decide, by decide⟩
    apply second places conic (fun _ => trivial) hc false true (point p) (point q)
      Bool.false_ne_true (fun _ _ h => h)
    change point p ≠ point q
    intro h
    have e : (coords p).1 = (coords q).1 := congrArg (fun x : Set.range coords => x.val.1) h
    norm_num [coords, p, q] at e

def blocked : BrauerManinSystem places where
  RatPt := Empty
  LocPt := fun _ => Unit
  embed := fun _ => Empty.elim
  isAdelic := fun _ => True
  diag_adelic := fun _ => trivial
  BrVt := ℤ
  BrV := Z
  constMap := ⟨fun _ => 0, fun _ _ => rfl⟩
  eval := fun (v : Bool) a _ => if v then a else (0 : ℤ)
  eval_add := by intro v a b x; cases v <;> rfl
  eval_const := by intro v a x; cases v <;> rfl
  eval_rat := fun _ p => Empty.elim p
  eval_fin_supp := by
    intro a P
    refine ⟨[true], List.nodup_singleton _, ?_⟩
    intro v h
    cases v
    · rfl
    · exact False.elim (h (List.mem_singleton_self _))

lemma fourth : part4_nontrivial_brauer_obstruction := by
  refine ⟨places, blocked, ⟨⟨fun _ => (), trivial⟩⟩, ⟨(1 : ℤ), ?_⟩, ?_, Empty.elim⟩
  · rintro ⟨a, h⟩
    exact Int.one_ne_zero h.symm
  · intro P h
    apply Int.one_ne_zero
    exact h (1 : ℤ) [true] (List.nodup_singleton _) (by
      intro v hv
      cases v
      · rfl
      · exact False.elim (hv (List.mem_singleton_self _)))

end BMProof

theorem OMA.solution : type_of% @OMA.S_mo_364205.main :=
  ⟨BMProof.first, BMProof.second, BMProof.third, BMProof.fourth⟩
