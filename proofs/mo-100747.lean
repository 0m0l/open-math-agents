import OMAStatements.S_mo_100747
import Mathlib

-- Problem: mo-100747
-- Upstream: https://mathoverflow.net/questions/100747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_100747
namespace OMA.Aux_mo_100747
variable {n : ℕ} {D : AffineDiagram n} (o : Orientation D)
  (x y z : Fin n → ℤ) (a b : ℤ) (u v : Fin n)

lemma sums (f : Fin n → ℤ) : intSum f = ∑ i, f i := by
  have aux (k : ℕ) (h : k ≤ n) :
      intSumAux k n h f = ∑ i : Fin k, f (i.castLE h) := by
    induction k with
    | zero => simp [intSumAux]
    | succ k ih =>
      rw [intSumAux, ih, Fin.sum_univ_castSucc]
      rfl
  exact aux n le_rfl

def form (k : ℤ) (r : Fin n → Fin n → Bool) (f g : Fin n → ℤ) :=
  k * intSum (fun i => f i * g i) -
    intSum (fun i => intSum (fun j => if r i j then f i * g j else 0))

lemma lin (k : ℤ) (r : Fin n → Fin n → Bool) :
    form k r (fun i => a*x i + b*y i) z = a*form k r x z + b*form k r y z ∧
    form k r z (fun i => a*x i + b*y i) = a*form k r z x + b*form k r z y := by
  constructor <;>
    simp only [form, sums, mul_sub, Finset.mul_sum, sub_add_sub_comm,
      ← Finset.sum_add_distrib] <;>
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    split <;> ring

lemma elin :
    eulerForm o (fun i => a*x i + b*y i) z = a*eulerForm o x z + b*eulerForm o y z ∧
    eulerForm o z (fun i => a*x i + b*y i) = a*eulerForm o z x + b*eulerForm o z y := by
  simpa only [form, one_mul, eulerForm] using lin x y z a b 1 o.arrow

lemma sym :
    eulerForm o x y + eulerForm o y x = cartanForm D x y := by
  simp only [eulerForm, cartanForm, sums, sub_add_sub_comm]
  congr 1
  · rw [two_mul]
    simp_rw [mul_comm (y _)]
  · rw [Finset.sum_comm (f := fun i j => if o.arrow i j then y i * x j else 0)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : D.adj i j = true
    · rcases o.arrow_orient i j h with ⟨p,q⟩ | ⟨p,q⟩ <;> simp [h,p,q,mul_comm]
    · have p := mt (o.arrow_edge i j) h
      have q := mt (o.arrow_edge j i) (by rwa [D.adj_symm])
      simp [p,q,h]

lemma cs (D : AffineDiagram n) : cartanForm D x y = cartanForm D y x := by
  simp only [cartanForm, sums]
  rw [Finset.sum_comm (f := fun i j => if D.adj i j then y i * x j else 0)]
  simp_rw [mul_comm (y _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [D.adj_symm]

lemma null (D : AffineDiagram n) : cartanForm D x (deltaVec D) = 0 := by
  simp only [cartanForm, deltaVec, sums, Finset.mul_sum, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, D.delta_balanced, sums, Finset.mul_sum]
  simp [mul_ite]

lemma base (r : Fin n → Fin n → Bool) :
    (∑ i, ∑ j, if r i j then basisVec u i * x j else 0) =
    ∑ j, if r u j then x j else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp [basisVec]
  · intro i _ h
    simp [basisVec,h]

lemma ce (D : AffineDiagram n) :
    cartanForm D (basisVec u) (basisVec v) =
    2 * (if u = v then 1 else 0) - (if D.adj u v then 1 else 0) := by
  simp only [cartanForm, sums, base]
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (f := fun j => if D.adj u j then basisVec v j else 0)]
  · simp [basisVec]; simp only [eq_comm (a := v)]
  · intro i _ h
    simp [basisVec,h]

lemma diag (D : AffineDiagram n) : cartanForm D (basisVec u) (basisVec u) = 2 := by
  simp [ce,D.adj_irrefl]

lemma out : eulerForm o (basisVec v) (deltaVec D) = D.delta v - outDeltaSum o v := by
  simp only [eulerForm, outDeltaSum, sums, base]
  simp [basisVec, ite_mul, deltaVec]

lemma ee : eulerForm o (basisVec v) (basisVec v) = 1 := by
  have h := sym o (basisVec v) (basisVec v)
  rw [diag] at h
  omega

lemma rev : eulerForm o (deltaVec D) x = -eulerForm o x (deltaVec D) := by
  have h := sym o x (deltaVec D)
  rw [null] at h
  omega

lemma emb (D : AffineDiagram n) :
    vertexEmbed D v a b = fun i => a*deltaVec D i + (b-a)*basisVec v i := by
  funext i
  unfold vertexEmbed
  ring

lemma evalE (c d : ℤ) :
    eulerForm o (vertexEmbed D v a b) (vertexEmbed D v c d) =
      (b-a)*(d-c) + eulerForm o (basisVec v) (deltaVec D)*(b*c-a*d) := by
  have h : eulerForm o (deltaVec D) (deltaVec D) = 0 := by
    have := rev o (deltaVec D)
    omega
  rw [emb, emb, (elin o _ _ _ _ _).1, (elin o _ _ _ _ _).2,
    (elin o _ _ _ _ _).2, h, ee, rev]
  ring

lemma pair :
    eulerForm o (basisVec v) (fun i => deltaVec D i - basisVec v i) =
      D.delta v - outDeltaSum o v - 1 ∧
    eulerForm o (fun i => deltaVec D i - basisVec v i) (basisVec v) =
      outDeltaSum o v - D.delta v - 1 := by
  have h := elin o (deltaVec D) (basisVec v) (basisVec v) 1 (-1)
  rw [rev, ee, out] at h
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  exact ⟨h.2, h.1.trans (by ring)⟩

lemma criterion : HasKroneckerEulerPairing o v ↔
    outDeltaSum o v = (D.delta v : ℤ) - 1 ∨ outDeltaSum o v = (D.delta v : ℤ) + 1 := by
  unfold HasKroneckerEulerPairing
  dsimp only
  rw [(pair o v).1, (pair o v).2]
  omega

lemma leaf (h : ∀ i, D.adj v i = true ↔ i = u) :
    outDeltaSum o v = 0 ∨ outDeltaSum o v = 2 * (D.delta v : ℤ) := by
  by_cases p : o.arrow v u = true
  · right
    rw [D.delta_balanced]
    unfold outDeltaSum
    congr 1
    funext i
    by_cases q : i = u
    · subst i
      simp [p,h]
    · have r := mt (o.arrow_edge v i) (mt (h i).mp q)
      simp [r,h,q]
  · left
    have r (i) : o.arrow v i ≠ true := by
      intro hi
      have := (h i).mp (o.arrow_edge v i hi)
      subst i
      contradiction
    simp [outDeltaSum,sums,r]

lemma inj (D : AffineDiagram n) (c d : ℤ)
    (h : vertexEmbed D v a b = vertexEmbed D v c d) : a = c ∧ b = d := by
  obtain ⟨w,hw⟩ : ∃ w, w ≠ v := by
    by_contra! p
    have t (w) : D.adj v w = false := by rw [p w,D.adj_irrefl]
    have q := D.delta_balanced v
    simp [sums,t] at q
    have := D.delta_pos v
    omega
  have q := congrFun h w
  simp [vertexEmbed,basisVec,hw,deltaVec] at q
  have hp := D.delta_pos w
  have ac : a = c := by
    omega
  subst c
  simpa [vertexEmbed,basisVec] using congrFun h v

lemma reflL (D : AffineDiagram n) :
    cartanForm D (weylReflect D u x) y =
    cartanForm D x y - cartanForm D x (basisVec u) * cartanForm D (basisVec u) y := by
  simpa only [form, cartanForm, weylReflect, one_mul, neg_mul, ← sub_eq_add_neg] using
    (lin x (basisVec u) y 1 (-cartanForm D x (basisVec u)) 2 D.adj).1

lemma inv (D : AffineDiagram n) : weylReflect D u (weylReflect D u x) = x := by
  funext i
  rw [weylReflect, reflL, diag, weylReflect]
  ring

lemma iso (D : AffineDiagram n) :
    cartanForm D (weylReflect D u x) (weylReflect D u y) = cartanForm D x y := by
  rw [reflL, cs x, reflL, cs (basisVec u) (weylReflect D u y), reflL, diag, cs y x,
    cs (basisVec u) x]
  ring

lemma fixD (D : AffineDiagram n) : weylReflect D u (deltaVec D) = deltaVec D := by
  funext i
  rw [weylReflect, cs, null]
  ring

lemma edge (h : D.adj u v = true) :
    cartanForm D (basisVec u) (basisVec v) = -1 := by
  have ne : u ≠ v := by
    rintro rfl
    simp [D.adj_irrefl] at h
  simp [ce,h,ne]

lemma step (h : D.adj u v = true) :
    weylReflect D u (weylReflect D v (vertexEmbed D u a b)) = vertexEmbed D v a b := by
  have p (w) : cartanForm D (vertexEmbed D u a b) (basisVec w) =
      (b-a)*cartanForm D (basisVec u) (basisVec w) := by
    rw [emb]
    have t := (lin (deltaVec D) (basisVec u) (basisVec w) a (b-a) 2 D.adj).1
    unfold form at t
    change cartanForm D _ _ = a * cartanForm D (deltaVec D) _ + _ at t
    rw [cs (deltaVec D), null, mul_zero, zero_add] at t
    exact t
  funext i
  rw [weylReflect, reflL, weylReflect, p, p, diag, edge u v h,
    cs (basisVec v), edge u v h, emb, emb]
  ring

lemma wordIso (D : AffineDiagram n) (l : List (Fin n)) :
    cartanForm D (weylWord D l x) (weylWord D l y) = cartanForm D x y := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [weylWord,weylWord,iso,ih]

lemma app (D : AffineDiagram n) (l m : List (Fin n)) :
    weylWord D (l ++ m) x = weylWord D l (weylWord D m x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,weylWord,weylWord,ih]

lemma path (p : List (Fin n)) (h : IsAdjPath D p) (hu : p.head? = some u)
    (hv : p.getLast? = some v) :
    weylWord D (pathWeylWord p) (vertexEmbed D u a b) = vertexEmbed D v a b := by
  induction p generalizing u with
  | nil => simp at hu
  | cons i l ih =>
    simp at hu
    subst i
    cases l with
    | nil =>
      simp at hv
      subst v
      rfl
    | cons j l =>
      rw [IsAdjPath] at h
      rw [pathWeylWord, app, weylWord, weylWord, weylWord, step a b u j h.1]
      exact ih j h.2 rfl (by simpa using hv)

def orient (D : AffineDiagram n) (v w : Fin n) : Orientation D where
  arrow i j := D.adj i j && (if i = v then decide (j = w)
    else if j = v then decide (i ≠ w) else decide (i < j))
  arrow_edge i j h := (Bool.and_eq_true_iff.mp h).1
  arrow_orient i j h := by
    have ne : i ≠ j := by
      rintro rfl
      simp [D.adj_irrefl] at h
    have r := (D.adj_symm j i).trans h
    by_cases p : i = v
    · simp [p, ne.symm.trans_eq p]; grind
    by_cases q : j = v
    · simp [p,q]; grind
    simp [p,q,h,r]
    omega

lemma possible (D : AffineDiagram n)
    (h : ∃ w, (if D.adj v w then (D.delta w : ℤ) else 0) = (D.delta v : ℤ) - 1) :
    ∃ o : Orientation D, HasKroneckerEulerPairing o v := by
  obtain ⟨w,hw⟩ := h
  refine ⟨orient D v w, (criterion _ _).2 (Or.inl ?_)⟩
  rw [outDeltaSum, sums, Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · simpa [orient] using hw
  · intro j _ hj
    simp [orient,hj]

lemma blocked (hv : 2 ∣ D.delta v)
    (h : ∀ i, D.adj v i = true → 2 ∣ D.delta i) :
    ¬ HasKroneckerEulerPairing o v := by
  have t : (2 : ℤ) ∣ outDeltaSum o v := by
    rw [outDeltaSum,sums]
    apply Finset.dvd_sum
    intro i _
    split
    · next hi => exact_mod_cast h i (o.arrow_edge v i hi)
    · exact dvd_zero _
  rw [criterion]
  omega

def six : AffineDiagram 7 :=
  ⟨adjE6Hat, by decide, by decide, deltaE6Hat, by decide, by decide⟩

def seven : AffineDiagram 8 :=
  ⟨adjE7Hat, by decide, by decide, deltaE7Hat, by decide, by decide⟩

def eight : AffineDiagram 9 :=
  ⟨adjE8Hat, by decide, by decide, deltaE8Hat, by decide, by decide⟩

lemma all6 (v : Fin 7) : ∃ o : Orientation six, HasKroneckerEulerPairing o v := by
  apply possible
  revert v
  decide

lemma bad7 (o : Orientation seven) :
    outDeltaSum o 7 = 0 ∨ outDeltaSum o 7 = 4 :=
  leaf o 3 7 (by decide)

lemma all7 (v : Fin 8) :
    (∃ o : Orientation seven, HasKroneckerEulerPairing o v) ↔ v.val ≠ 7 := by
  constructor
  · rintro ⟨o,h⟩ e
    have : v = 7 := Fin.ext e
    subst v
    rw [criterion] at h
    have d : seven.delta 7 = 2 := rfl
    have := bad7 o
    omega
  · intro h
    apply possible
    revert v
    decide

lemma all8 (v : Fin 9) :
    (∃ o : Orientation eight, HasKroneckerEulerPairing o v) ↔ v.val ≤ 5 := by
  constructor
  · rintro ⟨o,h⟩
    by_contra hn
    have : v = 6 ∨ v = 7 ∨ v = 8 := by omega
    rcases this with rfl | rfl | rfl
    · exact blocked o 6 (by decide) (by decide) h
    · exact blocked o 7 (by decide) (by decide) h
    · have t := leaf o 5 8 (by decide)
      rw [criterion] at h
      have d : eight.delta 8 = 3 := rfl
      omega
  · intro h
    apply possible
    revert v
    decide

lemma moveAlong (D : AffineDiagram n) (p : List (Fin n)) (hp : IsAdjPath D p)
    (hu : p.head? = some u) (hv : p.getLast? = some v) :
    ∃ w, ∀ a b, weylWord D w (vertexEmbed D u a b) = vertexEmbed D v a b :=
  ⟨pathWeylWord p, fun a b => path a b u v p hp hu hv⟩

lemma move8 (D : AffineDiagram 9) (h : D.adj = adjE8Hat) (i : Fin 9) :
    ∃ w, ∀ a b, weylWord D w (vertexEmbed D 0 a b) = vertexEmbed D i a b := by
  fin_cases i
  · exact ⟨[], fun _ _ => rfl⟩
  · apply moveAlong _ _ D [0,1] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · apply moveAlong _ _ D [0,1,2] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · apply moveAlong _ _ D [0,1,2,3] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · apply moveAlong _ _ D [0,1,2,3,4] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · apply moveAlong _ _ D [0,1,2,3,4,5] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · apply moveAlong _ _ D [0,1,2,3,4,5,6] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · apply moveAlong _ _ D [0,1,2,3,4,5,6,7] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · apply moveAlong _ _ D [0,1,2,3,4,5,8] _ rfl rfl
    simp only [IsAdjPath,h]
    decide

end OMA.Aux_mo_100747

open OMA.Aux_mo_100747

theorem OMA.solution : type_of% @OMA.S_mo_100747.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n D o
    refine ⟨sym o, ?_⟩
    intro v
    refine ⟨fun a b => inj a b v D, ?_, ?_, ?_, criterion o v, ?_⟩
    · funext i
      simp [vertexEmbed]
    · intro a b c d
      rw [← sym o, evalE, evalE, kroneckerCartan]
      ring
    · intro a b c d
      rw [evalE, kroneckerEuler]
      ring
    · intro w hw hd
      have t := leaf o w v hw
      constructor
      · rw [criterion]
        omega
      · intro X A Y B p q
        rw [(pair o v).1] at p
        rw [(pair o v).2] at q
        omega
  · refine ⟨six,seven,eight,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,all6,all7,?_,all8⟩
    intro o
    dsimp only
    rw [(pair o ⟨7,by omega⟩).1, (pair o ⟨7,by omega⟩).2]
    have d : seven.delta ⟨7,by omega⟩ = 2 := rfl
    have t : outDeltaSum o ⟨7,by omega⟩ = 0 ∨ outDeltaSum o ⟨7,by omega⟩ = 4 := bad7 o
    omega
  · intro n D
    refine ⟨fun u x y => ⟨inv x u D, iso x y u D, fixD u D⟩, ?_, ?_⟩
    · intro u v h
      have e (i : Fin n) : vertexEmbed D i 0 1 = basisVec i := by
        funext j
        simp [vertexEmbed]
      simpa only [e] using step 0 1 u v h
    · intro u v p h hu hv
      exact ⟨fun x y => wordIso x y D _, fun a b => path a b u v p h hu hv⟩
  · intro D h _
    apply moveAlong _ _ D [0,1,2,3,7] _ rfl rfl
    simp only [IsAdjPath,h]
    decide
  · intro D h _ v
    exact move8 D h v
