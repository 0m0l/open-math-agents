import OMAStatements.S_mo_498297
import Mathlib.Tactic
import Mathlib.Algebra.Ring.MinimalAxioms

open OMA.S_mo_498297

namespace OMA.P_mo_498297

lemma dynExt {D : DynkinDiagram} {f g : DynkinAut D}
    (h : f.toFun = g.toFun) : f = g := by
  have hi : f.invFun = g.invFun := funext fun v => by
    calc
      f.invFun v = f.invFun (g.toFun (g.invFun v)) := by rw [g.right_inv]
      _ = g.invFun v := by rw [← h, f.left_inv]
  cases f
  cases g
  cases h
  cases hi
  rfl

lemma satExt {S : SatakeDiagram} {f g : SatakeAut S}
    (h : f.toDynkin = g.toDynkin) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma groupLaws (S : SatakeDiagram) (f : SatakeAut S) :
    satakeAutComp (satakeAutId S) f = f ∧
    satakeAutComp f (satakeAutId S) = f ∧
    satakeAutComp f (satakeAutInv f) = satakeAutId S ∧
    satakeAutComp (satakeAutInv f) f = satakeAutId S :=
  ⟨satExt (dynExt rfl), satExt (dynExt rfl),
    satExt (dynExt (funext f.toDynkin.right_inv)),
    satExt (dynExt (funext f.toDynkin.left_inv))⟩

def starCartan {n : ℕ} (u v : Fin n) : ℤ :=
  if u = v then 2 else if u.val = 0 ∨ v.val = 0 then -1 else 0

def star (n : ℕ) : DynkinDiagram := ⟨Fin n, starCartan⟩

def table4 (a b c e : Fin 4) : Fin 4 → Fin 4 := ![a,b,c,e]

def table3 (a b c : Fin 3) : Fin 3 → Fin 3 := ![a,b,c]

def mkAut {n : ℕ} (p q : Fin n → Fin n) (hl : ∀ i, q (p i) = i)
    (hr : ∀ i, p (q i) = i)
    (hc : ∀ i j, (star n).cartan (p i) (p j) = (star n).cartan i j) :
    DynkinAut (star n) := ⟨p, q, hl, hr, hc⟩

def p4 (i : Fin 6) : Fin 4 → Fin 4 :=
  (![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3],
     ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1]] : Fin 6 → Fin 4 → Fin 4) i

def d4 (i : Fin 6) : DynkinAut (star 4) :=
  mkAut (p4 i) (p4 ((![0, 1, 2, 4, 3, 5] : Fin 6 → Fin 6) i))
    ((by decide +kernel : ∀ i j, p4 ((![0, 1, 2, 4, 3, 5] : Fin 6 → Fin 6) i) (p4 i j) = j) i)
    ((by decide +kernel : ∀ i j, p4 i (p4 ((![0, 1, 2, 4, 3, 5] : Fin 6 → Fin 6) i) j) = j) i)
    ((by decide +kernel : ∀ i u v, starCartan (p4 i u) (p4 i v) = starCartan u v) i)

lemma d4Ne {i j : Fin 6} (h : i ≠ j) : d4 i ≠ d4 j := by
  have test : ∀ i j : Fin 6, i ≠ j → ∃ v, p4 i v ≠ p4 j v := by decide +kernel
  obtain ⟨v, hv⟩ := test i j h
  exact fun e => hv (congrArg (fun d : DynkinAut (star 4) => d.toFun v) e)

set_option maxHeartbeats 1000000 in
lemma d4All (d : DynkinAut (star 4)) : ∃ i, d = d4 i := by
  have test : ∀ a b c e : Fin 4, (∀ u v, table4 a b c e u = table4 a b c e v → u = v) →
      (∀ u v, starCartan (table4 a b c e u) (table4 a b c e v) = starCartan u v) →
      ∃ i, ∀ v, table4 a b c e v = p4 i v := by decide +kernel
  have hp : table4 (d.toFun (0 : Fin 4)) (d.toFun (1 : Fin 4)) (d.toFun (2 : Fin 4)) (d.toFun (3 : Fin 4)) =
      d.toFun := by funext v; fin_cases v <;> rfl
  specialize test (d.toFun (0 : Fin 4)) (d.toFun (1 : Fin 4)) (d.toFun (2 : Fin 4)) (d.toFun (3 : Fin 4))
  rw [hp] at test
  obtain ⟨i, hi⟩ := test (fun u v h => by
    exact (d.left_inv u).symm.trans ((congrArg d.invFun h).trans (d.left_inv v))) d.map_cartan
  exact ⟨i, dynExt (funext hi)⟩

def sd4 : SatakeDiagram :=
  ⟨star 4, fun (v : Fin 4) => decide (v = 1), id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def s4 : SatakeAut sd4 :=
  ⟨d4 1, by change ∀ v : Fin 4, decide (p4 1 v = 1) = decide (v = 1); decide +kernel, fun _ => rfl⟩

lemma s4All (s : SatakeAut sd4) : s = satakeAutId sd4 ∨ s = s4 := by
  obtain ⟨i, hi⟩ := d4All s.toDynkin
  have hb := s.map_black (1 : Fin 4)
  rw [hi] at hb
  change decide (p4 i 1 = 1) = true at hb
  have test : ∀ i : Fin 6, p4 i 1 = 1 → i = 0 ∨ i = 1 := by decide +kernel
  rcases test i (of_decide_eq_true hb) with rfl | rfl
  · apply Or.inl
    apply satExt (hi.trans (dynExt (funext ?_)))
    change ∀ v : Fin 4, p4 0 v = v
    decide +kernel
  · exact Or.inr (satExt hi)

def p3 : Fin 3 → Fin 3 := ![0, 2, 1]

def d3 : DynkinAut (star 3) :=
  mkAut p3 p3 (by decide +kernel) (by decide +kernel)
    (by change ∀ i j, starCartan (p3 i) (p3 j) = starCartan i j; decide +kernel)

def sa3 : SatakeDiagram :=
  ⟨star 3, fun _ => false, p3, d3.left_inv, d3.map_cartan, by simp⟩

def s3 : SatakeAut sa3 := ⟨d3, fun _ => rfl, fun _ => rfl⟩

lemma s3All (s : SatakeAut sa3) : s = satakeAutId sa3 ∨ s = s3 := by
  let d : DynkinAut (star 3) := s.toDynkin
  have test : ∀ a b c : Fin 3, (∀ u v, table3 a b c u = table3 a b c v → u = v) →
      (∀ u v, starCartan (table3 a b c u) (table3 a b c v) = starCartan u v) →
      (∀ v, table3 a b c v = v) ∨ (∀ v, table3 a b c v = p3 v) := by decide +kernel
  have hp : table3 (d.toFun (0 : Fin 3)) (d.toFun (1 : Fin 3)) (d.toFun (2 : Fin 3)) =
      d.toFun := by funext v; fin_cases v <;> rfl
  specialize test (d.toFun (0 : Fin 3)) (d.toFun (1 : Fin 3)) (d.toFun (2 : Fin 3))
  rw [hp] at test
  rcases test (fun u v h => by
    exact (d.left_inv u).symm.trans ((congrArg d.invFun h).trans (d.left_inv v))) d.map_cartan with h | h
  · exact Or.inl (satExt (dynExt (funext h)))
  · exact Or.inr (satExt (dynExt (funext h)))

def sa1 : SatakeDiagram :=
  ⟨star 1, fun _ => false, id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def intRing : RealLikeRing where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := mul_add
  two_ne_zero := by decide
  sq_ne_neg_one := fun a h => by linarith [mul_self_nonneg a]

def asRing (R : RealLikeRing) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg_cancel a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

lemma outerLaws (R : RealLikeRing) :
      (∀ x y : Sl2 R, sl2Outer R (sl2Add R x y) = sl2Add R (sl2Outer R x) (sl2Outer R y)) ∧
      (∀ x y : Sl2 R,
        sl2Outer R (sl2Bracket R x y) = sl2Bracket R (sl2Outer R x) (sl2Outer R y)) ∧
      (∀ x : Sl2 R, sl2Outer R (sl2Outer R x) = x) ∧
      (∃ x : Sl2 R, sl2Outer R x ≠ x) ∧
      (∀ (a b c d : R.carrier),
        R.add (R.mul a d) (R.neg (R.mul b c)) = R.one →
        ∃ x : Sl2 R, sl2Ad R a b c d x ≠ sl2Outer R x) := by
  letI : CommRing R.carrier := asRing R
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h,e,f⟩ ⟨j,k,l⟩
    change (h+j, -(e+k), -(f+l)) = (h+j, -e + -k, -f + -l)
    rw [neg_add, neg_add]
  · intro ⟨h,e,f⟩ ⟨j,k,l⟩
    let t : R.carrier := 1 + 1
    change (e*l + -(f*k), -(t*(h*k + -(e*j))), -(t*(f*j + -(h*l)))) =
      ((-e)*(-l) + -((-f)*(-k)), t*(h*(-k) + -((-e)*j)),
        t*((-f)*j + -(h*(-l))))
    congr 2 <;> ring
  · intro ⟨h,e,f⟩
    change (h, - -e, - -f) = (h,e,f)
    simp
  · refine ⟨(R.zero,R.one,R.zero), fun he => R.two_ne_zero ?_⟩
    have hh := congrArg (fun x : Sl2 R => x.2.1) he
    change -(1 : R.carrier) = 1 at hh
    change (1 : R.carrier) + 1 = 0
    exact (congrArg (fun x => x + 1) hh.symm).trans (neg_add_cancel 1)
  · intro a b c d _
    refine ⟨(R.zero,R.one,R.zero), fun he => R.sq_ne_neg_one a ?_⟩
    have hh := congrArg (fun x : Sl2 R => x.2.1) he
    change -((1+1)*((a*b)*0)) + (a*a)*1 + -((b*b)*0) = -(1 : R.carrier) at hh
    change a * a = -(1 : R.carrier)
    simpa using hh

end OMA.P_mo_498297

open OMA.P_mo_498297

theorem OMA.solution : type_of% @OMA.S_mo_498297.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨intRing, by change (1 : ℤ) ≠ 0; decide⟩, outerLaws⟩
  · intro S
    exact ⟨fun _ _ _ => rfl, groupLaws S, fun _ _ => rfl,
      fun _ _ => satExt⟩
  · refine ⟨sd4, d4 0, d4 1, d4 2, d4 3, d4 4, d4 5, satakeAutId sd4, s4,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s4All⟩
    all_goals try (apply d4Ne; decide)
    · intro d
      obtain ⟨i, h⟩ := d4All d
      fin_cases i <;> tauto
    · intro h
      exact (by decide : (2 : Fin 4) ≠ 3)
        (congrArg (fun s : SatakeAut sd4 => s.toDynkin.toFun (2 : Fin 4)) h)
  · refine ⟨sa3, satakeAutId sa3, s3, ⟨(1 : Fin 3), by change p3 1 ≠ 1; decide +kernel⟩, ?_, s3All⟩
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2)
      (congrArg (fun s : SatakeAut sa3 => s.toDynkin.toFun (1 : Fin 3)) h)
  · exact ⟨sa1, fun _ => satExt (dynExt (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))⟩
