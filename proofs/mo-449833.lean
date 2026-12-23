import OMAStatements.S_mo_449833
import Mathlib

-- Problem: mo-449833
-- Upstream: https://mathoverflow.net/questions/449833
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_449833
open OMA.S_mo_449833
variable {V : AbGrp}

lemma az (x : V.Carrier) : V.add x V.zero = x := by rw [V.add_comm, V.zero_add]

lemma app (xs ys : List V.Carrier) :
    sumAb V (xs ++ ys) = V.add (sumAb V xs) (sumAb V ys) := by
  induction xs with
  | nil => simp [sumAb, V.zero_add]
  | cons x xs ih => simp [sumAb, ih, V.add_assoc]

lemma flat {α : Type} (l : List α) (f g : α → List V.Carrier)
    (h : ∀ a ∈ l, sumAb V (f a) = sumAb V (g a)) :
    sumAb V (l.flatMap f) = sumAb V (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, app]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

lemma zeros {α : Type} (l : List α) (f : α → V.Carrier)
    (h : ∀ a ∈ l, f a = V.zero) : sumAb V (l.map f) = V.zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, sumAb, h a (by simp), V.zero_add]
    exact ih fun x hx => h x (by simp [hx])

lemma lens {α : Type} (i j : Nat) (xs : List (Int × α)) :
    ∀ t ∈ unshuffles i j xs, t.2.2.length = j := by
  induction xs generalizing i j with
  | nil => cases i <;> cases j <;> simp [unshuffles]
  | cons x xs ih =>
    cases i <;> cases j <;> simp only [unshuffles, List.mem_append, List.mem_map]
    · simp
    all_goals
      intro t ht
      first | (solve | obtain ⟨a,ha,rfl⟩ := ht; simp [ih _ _ a ha]) | (rcases ht with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;> simp [ih _ _ a ha])

lemma full {α : Type} (xs : List (Int × α)) :
    unshuffles xs.length 0 xs = [(1,xs,[])] := by
  induction xs <;> simp_all [unshuffles]

lemma count (α : Type) (i j : Nat) (xs : List (Int × α)) (h : xs.length = i+j) :
    (unshuffles i j xs).length = binom (i+j) i := by
  induction xs generalizing i j with
  | nil =>
    have : i = 0 := by simp at h; omega
    subst i
    simp at h
    subst j
    rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => simp [unshuffles, ih 0 j (by omega), binom]
    | succ i =>
      cases j with
      | zero =>
        have e : xs.length = i := by omega
        subst i
        rw [Nat.add_zero, ← List.length_cons (a := x), full]
        have diag (n : Nat) : binom n n = 1 := by
          have high (m k : Nat) (hm : m < k) : binom m k = 0 := by
            induction m generalizing k with
            | zero => cases k <;> first | omega | rfl
            | succ m ih =>
              cases k with
              | zero => omega
              | succ k => rw [binom, ih k (by omega), ih (k+1) (by omega)]
          induction n with
          | zero => rfl
          | succ n ih => rw [binom, ih, high n _ (by omega)]
        rw [diag]
        rfl
      | succ j =>
        rw [unshuffles, List.length_append, List.length_map, List.length_map,
          ih i (j+1) (by omega), ih (i+1) j (by omega), Nat.add_succ (i+1), binom,
          show i + (j+1) = i+1+j by omega]

lemma flatZero {α : Type} (l : List α) (f : α → List V.Carrier)
    (h : ∀ a ∈ l, sumAb V (f a) = V.zero) : sumAb V (l.flatMap f) = V.zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, app, h a (by simp), V.zero_add]
    exact ih fun x hx => h x (by simp [hx])

lemma bound (n i : Nat) (h : i ∈ range1 n) : i ≤ n := by
  induction n with
  | zero => simp [range1] at h
  | succ n ih => simp [range1] at h; rcases h with h|rfl <;> simp_all; omega

def pick (V : AbGrp) (t : Int × List (DegElem V)) :=
  match t.2 with
  | [x] => zsmul V t.1 x.2
  | _ => V.zero

lemma project (b : OpFamily V) (s : Int) (x : DegElem V) (xs : List (DegElem V)) :
    sumAb V ((coderivWord V b (x::xs)).map (fun t => pick V (s*t.1,t.2))) =
      zsmul V s (b (xs.length+1) (x::xs)) := by
  unfold coderivWord
  simp only [List.length_cons, range1, List.flatMap_append, List.flatMap_singleton,
    Nat.sub_self, List.map_append, app, List.map_flatMap, List.map_map]
  have e := full (x::xs)
  rw [List.length_cons] at e
  rw [e]
  simp only [List.map_cons, List.map_nil, sumAb, Function.comp_apply, mul_one, pick, az]
  conv_rhs => rw [← V.zero_add (zsmul V s (b (xs.length+1) (x::xs)))]
  congr 1
  apply flatZero
  intro i hi
  apply zeros
  intro t ht
  have hh := lens _ _ _ t ht
  have := bound _ _ hi
  simp only [Function.comp_apply]
  cases he : t.2.2 with
  | nil => rw [he, List.length_nil] at hh; omega
  | cons => rfl

lemma foldMap {α : Type} (l : List α) (f : α → List V.Carrier) (g : α → V.Carrier)
    (h : ∀ a ∈ l, sumAb V (f a) = g a) :
    sumAb V (l.flatMap f) = sumAb V (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, sumAb, app, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

lemma bar (V : AbGrp) (b : OpFamily V) (xs : List (DegElem V)) :
    proj1 V (coderiv V b (coderivWord V b xs)) = linfJacobi V b xs.length xs := by
  change sumAb V ((coderiv V b (coderivWord V b xs)).map (pick V)) = _
  unfold coderiv linfJacobi
  conv_lhs => arg 2; arg 2; arg 2; unfold coderivWord
  simp only [List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]
  apply flat
  intro i _
  apply foldMap
  intro t ht
  rw [project, lens _ _ _ t ht]

lemma nn (x : V.Carrier) : V.neg (V.neg x) = x := by
  calc
    _ = V.add V.zero (V.neg (V.neg x)) := (V.zero_add _).symm
    _ = x := by rw [← V.add_neg x, V.add_assoc, V.add_neg, az]

lemma nz (V : AbGrp) : V.neg V.zero = V.zero := by
  simpa only [V.zero_add] using V.add_neg V.zero

lemma pos (x : V.Carrier) : zsmul V 1 x = x := V.zero_add _
lemma neg (x : V.Carrier) : zsmul V (-1) x = V.neg x := congrArg V.neg (V.zero_add _)

lemma combine (a b c : Int) (x : V.Carrier) (h : a+b = c + 2*((a+b-c)/2)) :
    zsmul V (signPow a) (zsmul V (signPow b) x) = zsmul V (signPow c) x := by
  unfold signPow
  split_ifs <;> first | omega | simp only [pos, neg, nn]

lemma two (b : OpFamily V) (hs : IsSym2 V b) (x y : DegElem V) :
    linfJacobi V b 2 [x,y] =
      V.add (V.add (b 2 [(x.1+1,b 1 [x]),y])
        (zsmul V (signPow x.1) (b 2 [x,(y.1+1,b 1 [y])])))
        (b 1 [(x.1+y.1+1,b 2 [x,y])]) := by
  simp [linfJacobi, range1, unshuffles, sumAb, sumDeg, pos, az, V.add_assoc]
  rw [hs x (y.1+1,b 1 [y])]
  simp only [mul_add, mul_one]
  rw [combine _ _ x.1 _ (by omega)]

lemma move (b : OpFamily V) (hs : IsSym2 V b) (hn : IsNegLin2 V b)
    (x y z : DegElem V) :
    zsmul V (signPow (z.1*(x.1+y.1))) (b 2 [(z.1+x.1+1,b 2 [z,x]),y]) =
    zsmul V (signPow (y.1*z.1)) (b 2 [(x.1+z.1+1,b 2 [x,z]),y]) := by
  rw [hs x z, add_comm z.1 x.1]
  have aux (d k : Int) (v : V.Carrier) :
      b 2 [(d,zsmul V (signPow k) v),y] = zsmul V (signPow k) (b 2 [(d,v),y]) := by
    unfold signPow
    split <;> simp [pos, neg]
    exact hn _ _ _
  rw [aux]
  apply combine
  rw [mul_add, mul_comm z.1 x.1, mul_comm z.1 y.1]
  omega

lemma three :
    ∀ (V : AbGrp) (b : OpFamily V),
      IsSym2 V b → IsNegLin2 V b → IsSym3 V b →
      ∀ x y z : DegElem V,
        linfJacobi V b 3 [x, y, z] =
          V.add
            (V.add
              (V.add (b 3 [(x.1 + 1, b 1 [x]), y, z])
                     (V.add (zsmul V (signPow x.1) (b 3 [x, (y.1 + 1, b 1 [y]), z]))
                            (zsmul V (signPow (x.1 + y.1)) (b 3 [x, y, (z.1 + 1, b 1 [z])]))))
              (jacobiator V b x y z))
            (b 1 [(x.1 + y.1 + z.1 + 1, b 3 [x, y, z])]) := by
  intro V b hs hn ht x y z
  unfold jacobiator
  rw [move b hs hn]
  simp [linfJacobi, range1, unshuffles, sumAb, sumDeg, pos, az, V.add_assoc, add_assoc]
  have mult (a c : Int) : signPow a * signPow c = signPow (a+c) := by
    unfold signPow
    split_ifs <;> omega
  rw [ht.1 x (y.1+1,b 1 [y]) z, ht.1 x (z.1+1,b 1 [z]) y,
    ht.2 x y (z.1+1,b 1 [z]), mult]
  rw [combine (x.1*y.1) _ x.1 _ (by simp only [mul_add,mul_one]; omega)]
  rw [combine (x.1*(z.1+1)) _ (x.1*z.1+y.1*z.1+(x.1+y.1)) _
    (by simp only [mul_add,mul_one]; omega)]
  rw [combine _ _ (x.1+y.1) _ (by omega)]
  have swap (a c d : V.Carrier) : V.add a (V.add c d) = V.add c (V.add a d) := by
    rw [← V.add_assoc, V.add_comm a, V.add_assoc]
  exact congrArg (V.add _) (congrArg (V.add _) (congrArg (V.add _)
    (congrArg (V.add _) (swap _ _ _))))

lemma scalarZero (V : AbGrp) (k : Int) : zsmul V k V.zero = V.zero := by
  have h (n : Nat) : zsmulNat V n V.zero = V.zero := by
    induction n <;> simp_all [zsmulNat, az]
  cases k <;> simp [zsmul,h,nz]

lemma vanish (b : OpFamily V) (n : Nat) (xs : List (DegElem V))
    (h : ∀ i j : Nat, i+j=n+1 → ∀ l r d, b j ((d,b i l)::r) = V.zero) :
    linfJacobi V b n xs = V.zero := by
  apply flatZero
  intro i hi
  have := bound _ _ hi
  apply zeros
  intro t _
  rw [h i (n-i+1) (by omega), scalarZero]

def G : AbGrp where
  Carrier := Bool × Bool × Bool × Bool
  zero := (false,false,false,false)
  add x y := (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2.1 ^^ y.2.2.1, x.2.2.2 ^^ y.2.2.2)
  neg := id
  add_comm := by intros; simp [Bool.xor_comm]
  add_assoc := by intros; simp
  zero_add := by intros; simp
  add_neg := by intros; simp

def F (i : Nat) (x y z : G.Carrier) : G.Carrier :=
  if i = 1 then (false,false,false,x.2.2.1)
  else if i = 2 then (false,x.1 && y.1,false,
    (x.1 && y.2.1) || (y.1 && x.2.1))
  else if i = 3 then (false,false,x.1 && y.1 && z.1,false)
  else G.zero

def firstVal (l : List (DegElem G)) : G.Carrier := (l.headD (0,G.zero)).2

def B : OpFamily G := fun i l =>
  F i (firstVal l) (firstVal l.tail) (firstVal l.tail.tail)

lemma trivialSign (d : Int) (x : G.Carrier) : zsmul G (signPow d) x = x := by
  unfold signPow
  split
  · exact pos _
  · exact neg _

lemma symB : IsSym2 G B := by
  intro x y
  rw [trivialSign]
  simp [B, firstVal, F, Bool.and_comm, Bool.or_comm]
  rfl

lemma symT : IsSym3 G B := by
  constructor <;> intro x y z <;> rw [trivialSign] <;>
    simp [B, firstVal, F, Bool.and_left_comm, Bool.and_comm] <;> rfl

lemma nested (i j : Nat) (h : i+j ≠ 4) (l r : List (DegElem G)) (d : Int) :
    B j ((d,B i l)::r) = G.zero := by
  have aux (a b c u v : G.Carrier) : F j (F i a b c) u v = G.zero := by
    rcases eq_or_ne i 1 with hi|hi
    · subst i
      simp [F, G, show j ≠ 3 by omega]
    rcases eq_or_ne i 2 with hi'|hi'
    · subst i
      simp [F, G, show j ≠ 2 by omega]
    rcases eq_or_ne i 3 with hi''|hi''
    · subst i
      simp [F, G, show j ≠ 1 by omega]
    simp [F, G, hi, hi', hi'']
  exact aux (firstVal l) (firstVal l.tail) (firstVal l.tail.tail) (firstVal r) (firstVal r.tail)

lemma negB : IsNegLin2 G B := by intro d v w; rfl

lemma allB (xs : List (DegElem G)) :
    proj1 G (coderiv G B (coderivWord G B xs)) = G.zero := by
  rw [bar]
  by_cases h : xs.length = 3
  · obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp h
    rw [h, three G B symB negB symT]
    simp only [jacobiator, trivialSign]
    have calcB (a b c : Bool) :
        (c && (a && b)) = ((a && (b && c)) != ((b && (c && a)) != (a && b && c))) := by
      cases a <;> cases b <;> cases c <;> rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · simp [B, firstVal, F, G]
      change (x.2.1 && false && z.2.1) = (x.2.1 && y.2.1 && false)
      simp
    simp only [B, firstVal, List.tail_cons, List.headD_cons, F, G]
    simp
    exact calcB x.2.1 y.2.1 z.2.1
  · apply vanish
    intro i j hij
    exact nested i j (by omega)

end OMA.Aux_mo_449833

open OMA.S_mo_449833 OMA.Aux_mo_449833

theorem OMA.solution : type_of% @OMA.S_mo_449833.main := by
  refine ⟨bar, count, ?_, three, G, B, (0,true,false,false,false), symB, negB, symT, allB, ?_⟩
  · intro V b hs hn hv ht
    have t (l) := ht 3 (by omega) l
    have s3 : IsSym3 V b := by
      constructor <;> intros <;> rw [t,t,scalarZero]
    refine ⟨?_, two b hs, ?_, ?_⟩
    · intro x
      simp [linfJacobi, range1, unshuffles, sumAb, sumDeg, pos, az]
    · intro x y z
      rw [three V b hs hn s3]
      have h (d : Int) : b 1 [(d,V.zero)] = V.zero := hv _ _ ⟨d,by simp⟩
      simp only [t, h, scalarZero, V.zero_add, az]
    · intro n xs hn' _
      apply vanish
      intro i j hij l r d
      by_cases hj : j ≥ 3
      · exact ht j hj _
      rw [ht i (by omega)]
      exact hv _ _ ⟨d,by simp⟩
  · intro h
    exact Bool.false_ne_true (congrArg (fun x : G.Carrier => x.2.2.2) h.symm)
