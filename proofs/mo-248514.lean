import OMAStatements.S_mo_248514
import Mathlib

open OMA.S_mo_248514 Finset
namespace Mesh

lemma sr (f : ℕ → ℕ) (n) : sumRange f n = ∑ i ∈ range n, f i := by
  induction n <;> simp [sumRange, *, sum_range_succ]

lemma sf {n} (f : Fin n → ℕ) : sumFin f = ∑ i, f i := by
  unfold sumFin
  rw [sr, ← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i,h⟩ else 0)]
  simp

lemma balance (Q : ARQuiver) : arProjRadSum Q = arInjCoradSum Q := by
  have a : ∑ x, arInDeg Q x = ∑ x, arOutDeg Q x := by
    simp only [arInDeg, arOutDeg, countFin, sf]
    rw [sum_comm]
  have b : ∑ x with Q.isProj x = false, arInDeg Q x =
      ∑ x with Q.isInj x = false, arOutDeg Q x := by
    apply sum_bij (fun x _ => Q.tau x)
    · simp
      exact Q.tau_nonInj
    · simp
      exact fun x hx y hy => Q.tau_inj x y hx hy
    · simp
      exact Q.tau_surj
    · simp
      exact Q.mesh_deg
  rw [sum_filter, sum_filter] at b
  have c (f : Fin Q.N → ℕ) (p : Fin Q.N → Bool) :
      ∑ x, f x = (∑ x, if p x = false then f x else 0) + ∑ x, if p x then f x else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases p x <;> simp
  rw [c _ Q.isProj, c (arOutDeg Q) Q.isInj, b] at a
  simpa [arProjRadSum, arInjCoradSum, sf] using Nat.add_left_cancel a

lemma identityAR (Q : ARQuiver) (h : ∀ x, Q.isProj x = false →
    arInDeg Q x = 1 ∨ arInDeg Q x = 2 ∨ arInDeg Q x = 3) :
    arMiddleCount Q 1 + arArrowCount Q =
      2 * (Q.N - Q.n) + arProjRadSum Q + arMiddleCount Q 3 := by
  have e : Q.N - Q.n = ∑ x, if Q.isProj x then 0 else 1 := by
    have d := Q.proj_count
    simp only [countFin, sf] at d
    have : (∑ x, if Q.isProj x then 1 else 0) + (∑ x, if Q.isProj x then 0 else 1) = Q.N := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ : Fin Q.N, (1 : ℕ) := by
          apply sum_congr rfl
          intro x _
          split <;> simp
        _ = _ := by simp
    omega
  simp only [arMiddleCount, countFin, arArrowCount, arProjRadSum, sf, e, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : Q.isProj x = false
  · rcases h x hx with u|u|u <;> simp [u,hx]
  · simp [Bool.eq_true_of_not_eq_false hx]

section
variable {Q : AnBoundQuiver} {l r p i j : ℕ}
abbrev A (Q : AnBoundQuiver) (l r : ℕ) := anAllowed Q l r = true
lemma spec : A Q l r ↔ l ≤ r ∧ r < Q.n ∧
    ∀ a b, l ≤ a → b ≤ r → Q.rel a b = true → False := by
  simp [A, anAllowed, noRelInRange]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    refine ⟨u,v,?_⟩
    intro a b x y
    by_contra! z
    simp at z
    have := (Q.rel_directed a b z).1
    grind
  · grind
lemma sub (h : A Q l r) (a : l ≤ i) (b : i ≤ j) (c : j ≤ r) : A Q i j := by
  rw [spec] at *
  grind
lemma short (a : l ≤ r) (b : r < Q.n) (c : r ≤ l+1) : A Q l r := by
  refine spec.mpr ⟨a,b,?_⟩
  intro i j _ _ e
  have := (Q.rel_directed i j e).1
  omega

lemma joinA (a : A Q l p) (b : A Q p r)
    (c : l < p → p < r → Q.ori (p-1) ≠ Q.ori p) : A Q l r := by
  rw [spec] at *
  refine ⟨by omega,by omega,?_⟩
  intro i j u v e
  have x : i < p := by by_contra! h; exact b.2.2 i j h v e
  have y : p < j := by by_contra! h; exact a.2.2 i j u h e
  have d := (Q.rel_directed i j e).2.2
  exact c (by omega) (by omega) ((d _ (by omega) (by omega)).trans (d _ (by omega) (by omega)).symm)

abbrev L := anLeftExt
abbrev R := anRightExt
def LS (Q : AnBoundQuiver) (l p : ℕ) :=
  A Q l p ∧ (∀ i, l ≤ i → i < p → Q.ori i = false) ∧
  (0 < l → Q.ori (l-1) = false → A Q (l-1) p → False)
def RS (Q : AnBoundQuiver) (p r : ℕ) :=
  A Q p r ∧ (∀ i, p ≤ i → i < r → Q.ori i = true) ∧
  (Q.ori r = true → A Q p (r+1) → False)

lemma leftS (h : p < Q.n) : LS Q (L Q p) p := by
  suffices ∀ k, A Q k p → (∀ i, k ≤ i → i < p → Q.ori i = false) →
      LS Q (anLeftExtAux Q p k) p from this p (short le_rfl h (by omega)) (by grind)
  intro k
  induction k with
  | zero => rw [anLeftExtAux]; intro a b; exact ⟨a,b,by omega⟩
  | succ k ih =>
    intro a b
    rw [anLeftExtAux]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split
    · exact ih (by unfold A; tauto) (by grind)
    · exact ⟨a,b,by simp [A]; grind⟩

lemma rightS (h : p < Q.n) : RS Q p (R Q p) := by
  suffices ∀ f k, f+k+1 = Q.n → A Q p k → (∀ i, p ≤ i → i < k → Q.ori i = true) →
      RS Q p (anRightExtAux Q p f k) from this _ p (by omega) (short le_rfl h (by omega)) (by grind)
  intro f
  induction f with
  | zero =>
    intro k e a b
    rw [anRightExtAux]
    exact ⟨a,b,fun _ z => by have := (spec.mp z).2.1; omega⟩
  | succ f ih =>
    intro k e a b
    rw [anRightExtAux]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split
    · exact ih _ (by omega) (by unfold A; tauto) (by grind)
    · exact ⟨a,b,by unfold A; grind⟩

lemma lu (a : LS Q l p) (b : LS Q i p) : l = i := by
  have f : ∀ {x y}, LS Q x p → LS Q y p → x < y → False := by
    intro x y u v e
    have := (spec.mp v.1).1
    exact v.2.2 (by omega) (u.2.1 _ (by omega) (by omega))
      (sub u.1 (by omega) (by omega) le_rfl)
  exact le_antisymm (le_of_not_gt (f b a)) (le_of_not_gt (f a b))
lemma ru (a : RS Q p r) (b : RS Q p i) : r = i := by
  have f : ∀ {x y}, RS Q p x → RS Q p y → x < y → False := by
    intro x y u v e
    have := (spec.mp u.1).1
    exact u.2.2 (v.2.1 _ this e) (sub v.1 le_rfl (by omega) e)
  exact le_antisymm (le_of_not_gt (f b a)) (le_of_not_gt (f a b))

lemma dl (h : p < Q.n) : A Q (anDualLeftExt Q p) p ∧
    (anDualLeftExt Q p < p → Q.ori (p-1) = true) := by
  have f (k) (a : A Q k p) : A Q (anDualLeftExtAux Q p k) p := by
    induction k with
    | zero => exact a
    | succ k ih =>
      rw [anDualLeftExtAux]
      simp only [Bool.and_eq_true]
      split
      · apply ih; unfold A; tauto
      · exact a
  refine ⟨f p (short le_rfl h (by omega)),?_⟩
  unfold anDualLeftExt
  cases p <;> simp [anDualLeftExtAux] <;> split <;> grind
lemma dr (h : p < Q.n) : A Q p (anDualRightExt Q p) ∧
    (p < anDualRightExt Q p → Q.ori p = false) := by
  have f (k i) (a : A Q p i) : A Q p (anDualRightExtAux Q p k i) := by
    induction k generalizing i with
    | zero => exact a
    | succ k ih =>
      rw [anDualRightExtAux]
      simp only [Bool.and_eq_true]
      split
      · apply ih; unfold A; tauto
      · exact a
  refine ⟨f _ p (short le_rfl h (by omega)),?_⟩
  unfold anDualRightExt
  cases Q.n-1-p <;> simp [anDualRightExtAux] <;> split <;> grind

def LC (Q : AnBoundQuiver) (l r : ℕ) :=
  0 < l ∧ Q.ori (l-1) = false ∧ A Q (l-1) r
def RC (Q : AnBoundQuiver) (l r : ℕ) :=
  Q.ori r = true ∧ A Q l (r+1)
def LH (Q : AnBoundQuiver) (l r i : ℕ) :=
  l ≤ i ∧ i < r ∧ Q.ori i = true ∧ l = L Q i
def RH (Q : AnBoundQuiver) (l r i : ℕ) :=
  l ≤ i ∧ i < r ∧ Q.ori i = false ∧ r = R Q (i+1)

lemma lhS (a : A Q l r) (b : LH Q l r i) : LS Q l i ∧ ¬ LC Q l r := by
  obtain ⟨x,y,z,e⟩ := b
  have := (spec.mp a).2.1
  have d : LS Q l i := e.symm ▸ leftS (Q:=Q) (p:=i) (by omega)
  exact ⟨d,fun ⟨u,v,w⟩ => d.2.2 u v (sub w le_rfl (by omega) (by omega))⟩
lemma rhS (a : A Q l r) (b : RH Q l r i) : RS Q (i+1) r ∧ ¬ RC Q l r := by
  obtain ⟨x,y,z,e⟩ := b
  have := (spec.mp a).2.1
  have d : RS Q (i+1) r := e.symm ▸ rightS (Q:=Q) (p:=i+1) (by omega)
  exact ⟨d,fun ⟨u,w⟩ => d.2.2 u (sub w (by omega) (by omega) le_rfl)⟩

lemma lexis (a : A Q l r) (b : ¬LC Q l r) (c : l ≠ L Q r) : ∃ i, LH Q l r i := by
  classical
  have hn := (spec.mp a).2.1
  have ex : ∃ i, l ≤ i ∧ i < r ∧ Q.ori i = true := by
    by_contra h
    exact c (lu ⟨a,by grind,fun x y z => b ⟨x,y,z⟩⟩ (leftS hn))
  let i := Nat.find ex
  obtain ⟨x,y,z⟩ := Nat.find_spec ex
  change l ≤ i at x
  change i < r at y
  change Q.ori i = true at z
  have f : ∀ j, l ≤ j → j < i → Q.ori j = false := by
    intro j u v
    have := Nat.find_min ex v
    grind
  refine ⟨i,x,y,z,lu ⟨sub a le_rfl x y.le,f,?_⟩ (leftS (by omega))⟩
  intro u v w
  apply b
  refine ⟨u,v,joinA w (sub a x y.le le_rfl) ?_⟩
  intro _ _
  by_cases e : l = i
  · grind
  · have := f (i-1) (by omega) (by omega)
    grind

lemma rexis (a : A Q l r) (b : ¬RC Q l r) (c : r ≠ R Q l) : ∃ i, RH Q l r i := by
  classical
  obtain ⟨hl,hn,_⟩ := spec.mp a
  have ex : ∃ i, l ≤ i ∧ i < r ∧ Q.ori i = false := by
    by_contra h
    exact c (ru ⟨a,by grind,fun y z => b ⟨y,z⟩⟩ (rightS (by omega)))
  let s := (range r).filter (fun i => l ≤ i ∧ Q.ori i = false)
  have ne : s.Nonempty := by obtain ⟨i,x,y,z⟩ := ex; exact ⟨i,by simp [s,x,y,z]⟩
  let i := s.max' ne
  have m : i ∈ s := s.max'_mem ne
  simp [s] at m
  obtain ⟨y,x,z⟩ := m
  have f : ∀ j, i+1 ≤ j → j < r → Q.ori j = true := by
    intro j u v
    by_contra! e
    simp at e
    have : j ≤ i := le_max' s j (by simp [s,v,e]; omega)
    omega
  refine ⟨i,x,y,z,ru ⟨sub a (by omega) y le_rfl,f,?_⟩ (rightS (by omega))⟩
  intro v w
  apply b
  refine ⟨v,joinA (sub a le_rfl (by omega) y) w ?_⟩
  intro _ _
  simp
  by_cases e : i+1 = r
  · grind
  · have := f (i+1) le_rfl (by omega)
    grind

lemma la (a : A Q l r) : anLeftArrow Q i j l r = true ↔
    j = r ∧ ((∃ k, LH Q l r k ∧ i = k+1) ∨ (LC Q l r ∧ i = anDualLeftExt Q (l-1))) := by
  simp only [anLeftArrow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  obtain ⟨hl,hn,_⟩ := spec.mp a
  change anAllowed Q l r = true at a
  constructor
  · rintro ⟨⟨⟨e,w⟩,_⟩,h⟩
    subst j
    refine ⟨rfl,?_⟩
    rcases h with ⟨⟨⟨u,v⟩,_⟩,d⟩|⟨⟨⟨u,v⟩,z⟩,d⟩
    · have := (spec.mp w).1
      have g := (spec.mp (leftS (Q:=Q) (p:=i-1) (by omega)).1).1
      exact .inl ⟨i-1,⟨by unfold L at *; omega,by omega,v,d⟩,by omega⟩
    · exact .inr ⟨⟨u,v,z⟩,d⟩
  · rintro ⟨rfl,h⟩
    rcases h with ⟨k,⟨x,y,z,e⟩,rfl⟩|⟨⟨x,y,z⟩,rfl⟩
    · exact ⟨⟨⟨rfl,sub a (by omega) y le_rfl⟩,a⟩,.inl ⟨⟨⟨by omega,z⟩,sub a x y.le le_rfl⟩,e⟩⟩
    · have d := dl (Q:=Q) (p:=l-1) (by omega)
      have g := joinA d.1 z (by grind)
      exact ⟨⟨⟨rfl,g⟩,a⟩,.inr ⟨⟨⟨x,y⟩,z⟩,rfl⟩⟩

lemma ra (a : A Q l r) : anRightArrow Q i j l r = true ↔
    i = l ∧ (RH Q l r j ∨ (RC Q l r ∧ j = anDualRightExt Q (r+1))) := by
  simp only [anRightArrow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  obtain ⟨hl,hn,_⟩ := spec.mp a
  change anAllowed Q l r = true at a
  constructor
  · rintro ⟨⟨⟨e,w⟩,_⟩,h⟩
    subst i
    refine ⟨rfl,?_⟩
    rcases h with ⟨⟨⟨u,v⟩,_⟩,d⟩|⟨⟨⟨_,v⟩,z⟩,d⟩
    · have g := (spec.mp (rightS u).1).1
      exact .inl ⟨(spec.mp w).1,by unfold R at g; omega,v,d⟩
    · exact .inr ⟨⟨v,z⟩,d⟩
  · rintro ⟨rfl,h⟩
    rcases h with ⟨x,y,z,e⟩|⟨⟨y,z⟩,rfl⟩
    · exact ⟨⟨⟨rfl,sub a le_rfl x y.le⟩,a⟩,.inl ⟨⟨⟨by omega,z⟩,sub a le_rfl (by omega) y⟩,e⟩⟩
    · have u := (spec.mp z).2.1
      have d := dr u
      have g := joinA z d.1 (by simp; grind)
      exact ⟨⟨⟨rfl,g⟩,a⟩,.inr ⟨⟨⟨u,y⟩,z⟩,rfl⟩⟩

lemma oneSide (n : ℕ) (f : ℕ → ℕ → Bool) (x y : ℕ) (h : x < n) (k : y < n)
    (e : ∀ i j, f i j = true ↔ i = x ∧ j = y) :
    (∑ i ∈ range n, ∑ j ∈ range n, if f i j then 1 else 0) = 1 := by
  simp [e, ite_and, h,k]

lemma deg (a : A Q l r) : anInDeg Q l r =
    (if l = L Q r then 0 else 1) + (if r = R Q l then 0 else 1) := by
  obtain ⟨hl,hn,_⟩ := spec.mp a
  have hn' : l < Q.n := by omega
  unfold anInDeg countRange
  simp only [sr]
  have sep (i j) : (if anArrow Q i j l r then 1 else 0) =
      (if anLeftArrow Q i j l r then 1 else 0) + (if anRightArrow Q i j l r then 1 else 0) := by
    have d : anLeftArrow Q i j l r = true → i ≠ l := by
      rw [la a]
      rintro ⟨_,⟨k,⟨x,_,_,_⟩,e⟩|⟨⟨x,_,_⟩,e⟩⟩
      · omega
      · have := (spec.mp (dl (Q:=Q) (p:=l-1) (by omega)).1).1
        omega
    have g := (ra (i:=i) (j:=j) a).mp
    unfold anArrow
    split_ifs <;> simp_all only [Bool.or_eq_true] <;> grind
  simp only [sep,sum_add_distrib]
  congr 1
  · split
    · rename_i e
      have u : LS Q l r := e.symm ▸ leftS hn
      have z (i j) : anLeftArrow Q i j l r ≠ true := by
        rw [ne_eq]
        rw [la a]
        unfold LH LC
        grind [LS]
      simp [z]
    · rename_i e
      by_cases b : LC Q l r
      · have d := (spec.mp (dl (Q:=Q) (p:=l-1) (by omega)).1).1
        apply oneSide _ _ (anDualLeftExt Q (l-1)) r (by omega) hn
        intro i j
        rw [la a]
        have f (k) (v : LH Q l r k) := (lhS a v).2 b
        grind
      · obtain ⟨k,v⟩ := lexis a b e
        have u := (lhS a v).1
        have f (t) (w : LH Q l r t) : t = k := by
          have := (lhS a w).1
          grind [LS,LH]
        apply oneSide _ _ (k+1) r (by have := v.2.1; omega) hn
        intro i j
        rw [la a]
        grind
  · split
    · rename_i e
      have u : RS Q l r := e.symm ▸ rightS hn'
      have z (i j) : anRightArrow Q i j l r ≠ true := by
        rw [ne_eq]
        rw [ra a]
        unfold RH RC
        grind [RS]
      simp [z]
    · rename_i e
      by_cases b : RC Q l r
      · have d := (spec.mp (dr (spec.mp b.2).2.1).1).2.1
        apply oneSide _ _ l _ hn' d
        intro i j
        rw [ra a]
        have f (v : RH Q l r j) := (rhS a v).2 b
        grind
      · obtain ⟨k,v⟩ := rexis a b e
        have u := (rhS a v).1
        have f (t) (w : RH Q l r t) : t = k := by
          have := (rhS a w).1
          grind [RS,RH]
        apply oneSide _ _ l k hn' (by have := v.2.1; omega)
        intro i j
        rw [ra a]
        grind

lemma proj (h : p < Q.n) : A Q (L Q p) (R Q p) := by
  have a := leftS h
  have b := rightS h
  refine joinA a.1 b.1 ?_
  intro x y
  rw [a.2.1 _ (by omega) (by omega), b.2.1 _ le_rfl y]
  decide

lemma pinj (a : i < Q.n) (b : j < Q.n) (e : L Q i = L Q j) (f : R Q i = R Q j) :
    i = j := by
  have aux : ∀ x y, x < Q.n → y < Q.n → R Q x = R Q y → L Q x = L Q y → x < y → False := by
    intro x y u v s t w
    have := (spec.mp (leftS u).1).1
    have := (spec.mp (rightS v).1).1
    have g := (leftS v).2.1 x (by omega) w
    have k := (rightS u).2.1 x le_rfl (by omega)
    simp_all
  exact le_antisymm (le_of_not_gt (aux j i b a f.symm e.symm)) (le_of_not_gt (aux i j a b f e))

lemma psum (Q : AnBoundQuiver) (f : ℕ → ℕ → ℕ) :
    (∑ l ∈ range Q.n, ∑ r ∈ range Q.n,
      if anAllowed Q l r && anIsProj Q l r then f l r else 0) =
    ∑ i ∈ range Q.n, f (L Q i) (R Q i) := by
  have d (l r) : (if anAllowed Q l r && anIsProj Q l r then f l r else 0) =
      ∑ i ∈ range Q.n, if l = L Q i ∧ r = R Q i then f l r else 0 := by
    simp only [anIsProj,List.any_eq_true,List.mem_range,decide_eq_true_eq,Bool.and_eq_true]
    by_cases h : ∃ i < Q.n, l = L Q i ∧ r = R Q i
    · obtain ⟨i,u,rfl,rfl⟩ := h
      rw [sum_eq_single_of_mem i (mem_range.mpr u)]
      · rw [if_pos ⟨proj u,i,u,rfl,rfl⟩, if_pos ⟨rfl,rfl⟩]
      · intro j hj ne
        exact if_neg (fun e => ne (pinj u (mem_range.mp hj) e.1 e.2).symm)
    · rw [if_neg (by exact fun e => h e.2)]
      exact (sum_eq_zero fun i hi => if_neg (fun e => h ⟨i,mem_range.mp hi,e⟩)).symm
  simp only [d]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  obtain ⟨x,y,_⟩ := spec.mp (proj (mem_range.mp hi))
  simp [ite_and,y,lt_of_le_of_lt x y]

lemma pd (h : p < Q.n) : anInDeg Q (L Q p) (R Q p) =
    (if p+1 < Q.n ∧ Q.ori p = true then 1 else 0) +
    (if 0 < p ∧ Q.ori (p-1) = false then 1 else 0) := by
  rw [deg (proj h)]
  have a := leftS h
  have b := rightS h
  have x := (spec.mp a.1).1
  obtain ⟨y,z,_⟩ := spec.mp b.1
  have t := leftS z
  have u := rightS (lt_of_le_of_lt x h)
  have f : p < R Q p ↔ p+1 < Q.n ∧ Q.ori p = true := by
    constructor
    · exact fun e => ⟨by omega,b.2.1 _ le_rfl e⟩
    · rintro ⟨e,g⟩
      by_contra! w
      have m := le_antisymm y w
      exact b.2.2 (by rw [← m]; exact g) (by rw [← m]; exact short (by omega) e le_rfl)
  have g : L Q p < p ↔ 0 < p ∧ Q.ori (p-1) = false := by
    constructor
    · exact fun e => ⟨by omega,a.2.1 _ (by omega) (by omega)⟩
    · rintro ⟨e,w⟩
      by_contra! v
      have m := le_antisymm x v
      exact a.2.2 (by omega) (by rw [m]; exact w) (by rw [m]; exact short (by omega) h (by omega))
  simp only [← f,← g]
  congr 1
  · by_cases e : p < R Q p
    · have := b.2.1 p le_rfl e
      have := t.2.1 p
      grind
    · have m := le_antisymm y (by omega)
      simp [← m]
  · by_cases e : L Q p < p
    · have := a.2.1 (L Q p) le_rfl e
      have := u.2.1 (L Q p) le_rfl
      grind
    · have m := le_antisymm x (by omega)
      simp [m]

lemma rad (Q : AnBoundQuiver) : anProjRadSum Q = Q.n-1 := by
  simp only [anProjRadSum,sr,psum]
  rw [sum_congr rfl (fun i hi => pd (Q:=Q) (mem_range.mp hi)),sum_add_distrib]
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Q.n ≠ 0 by have := Q.hn; omega)
  rw [e,sum_range_succ,sum_range_succ']
  simp only [lt_self_iff_false,false_and,if_false,add_zero,Nat.succ_sub_one]
  rw [← sum_add_distrib]
  trans ∑ _ ∈ range m, (1:ℕ)
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    grind
  · simp

lemma arrows (Q : AnBoundQuiver) : anArrowCount Q + (Q.n+Q.n) = anStringCount Q + anStringCount Q := by
  have t : Q.n = ∑ l ∈ range Q.n, ∑ r ∈ range Q.n, if r = R Q l then 1 else 0 := by
    symm
    trans ∑ _ ∈ range Q.n, (1:ℕ)
    · apply sum_congr rfl
      intro i hi
      simp [(spec.mp (rightS (Q:=Q) (mem_range.mp hi)).1).2.1]
    · simp
  have u : Q.n = ∑ l ∈ range Q.n, ∑ r ∈ range Q.n, if l = L Q r then 1 else 0 := by
    rw [sum_comm]
    symm
    trans ∑ _ ∈ range Q.n, (1:ℕ)
    · apply sum_congr rfl
      intro i hi
      have := (spec.mp (leftS (Q:=Q) (mem_range.mp hi)).1).1
      simp [lt_of_le_of_lt this (mem_range.mp hi)]
    · simp
  conv_lhs => rhs; rw [congrArg₂ (· + ·) u t]
  simp only [anArrowCount,anStringCount,countRange,sr,← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro r hr
  by_cases a : anAllowed Q l r = true
  · rw [deg a]
    split_ifs <;> omega
  · have x := (rightS (Q:=Q) (mem_range.mp hl)).1
    have y := (leftS (Q:=Q) (mem_range.mp hr)).1
    unfold A at *
    grind

lemma nonp (a : A Q l r) (b : anIsProj Q l r = false) :
    anInDeg Q l r = 1 ∨ anInDeg Q l r = 2 := by
  rw [deg a]
  obtain ⟨x,y,_⟩ := spec.mp a
  have t := leftS y
  have u := rightS (lt_of_le_of_lt x y)
  have f : l = L Q r → r = R Q l → False := by
    intro e g
    have m : l = r := by
      have := t.2.1 l
      have := u.2.1 l le_rfl
      grind
    have : anIsProj Q l r = true := by
      simp only [anIsProj,List.any_eq_true,List.mem_range,decide_eq_true_eq]
      exact ⟨r,y,e,g.trans (congrArg (R Q) m)⟩
    grind
  grind

lemma am (Q : AnBoundQuiver) : anMiddleCount Q 1 = Q.n-1 := by
  have d := psum Q (fun _ _ => 2)
  simp only [sum_const,card_range,smul_eq_mul] at d
  have w : anMiddleCount Q 1 + anArrowCount Q + Q.n * 2 =
      anStringCount Q * 2 + anProjRadSum Q := by
    rw [← d]
    simp only [anMiddleCount,anArrowCount,anStringCount,anProjRadSum,countRange,sr,
      sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro r _
    by_cases a : anAllowed Q l r = true
    · by_cases b : anIsProj Q l r = false
      · rcases nonp a b with e|e <;> simp [a,b,e]
      · simp [a,Bool.eq_true_of_not_eq_false b,add_comm]
    · simp [a]
  have := arrows Q
  have := rad Q
  omega
end

section
variable {n v t : ℕ}
def ds {M : Type} [AddCommMonoid M] (n v t : ℕ) (f : ℕ → ℕ → M) :=
  ∑ i ∈ range n, ∑ j ∈ range (n-1), if dnArrow n i j v (t+1) then f i j else 0
lemma delta {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) (x y : ℕ)
    (a : x < n) (b : y < n-1) :
    (∑ i ∈ range n, ∑ j ∈ range (n-1), if i = x ∧ j = y then f i j else 0) = f x y := by
  simp [ite_and,a,b]

set_option maxHeartbeats 1500000 in
lemma dsval {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (a : 4 ≤ n) (b : v < n) (c : t+1 < n-1) :
    ds n v t f = if v < 2 then f 2 t else if v = 2 then
      f 0 (t+1) + f 1 (t+1) + f 3 (t+1) else
      if v+1 < n then f (v-1) t + f (v+1) (t+1) else f (v-1) t := by
  unfold ds
  split_ifs
  all_goals
    try rw [← delta (n:=n) f 2 t (by omega) (by omega)]
    try rw [← delta (n:=n) f 0 (t+1) (by omega) c, ← delta (n:=n) f 1 (t+1) (by omega) c, ← delta (n:=n) f 3 (t+1) (by omega) c]
    try rw [← delta (n:=n) f (v-1) t (by omega) (by omega)]
    try rw [← delta (n:=n) f (v+1) (t+1) (by omega) c]
    try simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hi hj
    simp only [dnArrow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    grind

lemma pred (n v t j : ℕ) : dnPredDimSum n v (t+1) j =
    ds n v t (fun i s => dnDim n s i j) := by
  unfold dnPredDimSum ds
  have e (i k) : dnPredDimSum.sumT n v (t+1) j i k =
      ∑ s ∈ range k, if dnArrow n i s v (t+1) then dnDim n s i j else 0 := by
    induction k <;> simp [dnPredDimSum.sumT,sum_range_succ, *]
  suffices ∀ k, dnPredDimSum.sumV n v (t+1) j k =
      ∑ i ∈ range k, ∑ s ∈ range (n-1), if dnArrow n i s v (t+1) then dnDim n s i j else 0 from this n
  intro k
  induction k <;> simp [dnPredDimSum.sumV,sum_range_succ, *]

lemma stem (p : ℕ → ℕ → ℤ) (j k) (a : k < n) (b : n-k ≤ v) (c : v < n) :
    dnNextSliceStem n p k v j = p (v-1) j - p (n-1) j := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [dnNextSliceStem]
    split
    · split
      · congr 2 <;> omega
      · rw [ih (by omega) (by omega) (by omega)]
        simp
        grind
    · exact ih (by omega) (by omega) c

lemma mesh (a : 4 ≤ n) (b : v < n) (c : t+1 < n-1) (j) :
    dnDim n (t+1) v j + dnDim n t v j = dnPredDimSum n v (t+1) j := by
  rw [pred,dsval _ a b c]
  by_cases e : v < 2
  · rw [if_pos e]
    interval_cases v <;> simp [dnDim,dnNextSlice]
  rw [if_neg e]
  split
  · subst v
    simp [dnDim,dnNextSlice]
  · have f (i) (x : 3 ≤ i) (y : i < n) :
        dnDim n (t+1) i j = dnDim n t (i-1) j - dnDim n t (n-1) j := by
      rw [dnDim,dnNextSlice,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact stem _ _ _ (by omega) (by omega) y
    rw [f v (by omega) b]
    split
    · rw [f (v+1) (by omega) (by omega),Nat.add_sub_cancel]
      omega
    · have : v = n-1 := by omega
      rw [this]
      omega

def dv (n v : ℕ) := if v < 2 then 1 else if v = 2 then 3 else if v+1 < n then 2 else 1

lemma dd (a : 4 ≤ n) (b : v < n) (c : t+1 < n-1) : dnInDeg n v (t+1) = dv n v := by
  simp only [dnInDeg,countRange,sr]
  exact dsval (fun _ _ => (1:ℕ)) a b c

lemma row (a : 4 ≤ n) (b : v < n) (m) :
    countRange (fun t => decide (0 < t) && decide (dnInDeg n v t = m)) (n-1) =
    if dv n v = m then n-2 else 0 := by
  unfold countRange
  rw [sr, show n-1 = (n-2)+1 by omega,sum_range_succ']
  simp only [Nat.not_lt_zero,decide_false,Bool.false_and,Bool.false_eq_true,if_false,add_zero]
  trans ∑ _ ∈ range (n-2), if dv n v = m then 1 else 0
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [dd a b (show i+1 < n-1 by omega)]
  · split_ifs <;> simp

lemma dc (a : 4 ≤ n) (m) : dnMiddleCount n m =
    (if 1 = m then n-2 else 0) + (if 1 = m then n-2 else 0) +
    (if 3 = m then n-2 else 0) + (n-4)*(if 2 = m then n-2 else 0) +
    (if 1 = m then n-2 else 0) := by
  unfold dnMiddleCount
  rw [sr,sum_congr rfl (fun i hi => row a (mem_range.mp hi) m)]
  obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  rw [sum_range_succ,sum_range_succ',sum_range_succ',sum_range_succ']
  have e (i) (h : i ∈ range k) : dv (k+4) (i+1+1+1) = 2 := by
    have := mem_range.mp h
    unfold dv
    split_ifs <;> omega
  have w : (∑ i ∈ range k, if dv (k+4) (i+1+1+1) = m then k+4-2 else 0) =
      ∑ _ ∈ range k, if 2 = m then k+4-2 else 0 :=
    sum_congr rfl fun i hi => by rw [e i hi]
  rw [w,sum_const,card_range,smul_eq_mul]
  have z : dv (k+4) (k+3) = 1 := by unfold dv; split_ifs <;> omega
  rw [z]
  simp [dv]
  <;> ring
end

def W {α : Type} (s : List α) (f : α → ℕ) := (s.map f).sum
lemma wf {α : Type} (s : List α) (p : α → Bool) :
    (s.filter p).length = W s (fun x => if p x then 1 else 0) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.filter_cons]
    split <;> simp_all [W,add_comm]
lemma wa {α : Type} (s t : List α) (f : α → ℕ) :
    W (s++t) f = W s f + W t f := by simp [W]
lemma wm {α : Type} (n) (g : ℕ → α) (f : α → ℕ) :
    W ((List.range n).map g) f = ∑ i ∈ range n, f (g i) := by
  induction n <;> simp_all [List.range_succ,sum_range_succ,W]
lemma wb {α : Type} (n) (g : ℕ → List α) (f : α → ℕ) :
    W ((List.range n).flatMap g) f = ∑ i ∈ range n, W (g i) f := by
  induction n <;> simp_all [List.range_succ,sum_range_succ,W]

section
open DnTruncVertex
variable {n k : ℕ}

lemma coredeg (v t) : dnTruncInDeg n k (.core v t) =
    dnInDeg k v t + (if k < n ∧ v = k-1 ∧ t = 0 then 1 else 0) := by
  have e (i) : dnTruncArrow n k (.tailProj i) (.core v t) =
      decide (i = 0 ∧ k < n ∧ v = k-1 ∧ t = 0) := by
    cases i <;> simp [dnTruncArrow]
  simp only [dnTruncInDeg,wf,dnTruncVertices,wa,wb,wm,e,dnInDeg,countRange,sr]
  simp only [dnTruncArrow,decide_eq_true_eq,Bool.false_eq_true,if_false,sum_const_zero,add_zero]
  congr 1
  simp [ite_and]
  <;> grind

lemma taildeg (i) (h : i+1 < n-k) : dnTruncInDeg n k (.tailSimple i) = 1 := by
  simp only [dnTruncInDeg,wf,dnTruncVertices,wa,wb,wm]
  simp [dnTruncArrow,ite_and,h]

lemma lastzero (a : 4 ≤ k) : dnInDeg k (k-1) 0 = 0 := by
  simp only [dnInDeg,countRange,sr]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  simp [dnArrow]
  <;> grind

def tc (n k m) (x : DnTruncVertex) :=
  if !dnTruncIsProj n k x && decide (dnTruncInDeg n k x = m) then 1 else 0

lemma trunc (a : 4 ≤ k) (b : k ≤ n) (m) : dnTruncMiddleCount n k m =
    dnMiddleCount k m + if 1 = m then n-k else 0 := by
  have e (v t) : tc n k m (.core v t) =
      (if 0 < t ∧ dnInDeg k v t = m then 1 else 0) +
      (if v = k-1 ∧ t = 0 ∧ k < n ∧ 1 = m then 1 else 0) := by
    simp only [tc,dnTruncIsProj,coredeg,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    have := lastzero a
    split_ifs <;> simp_all
  have u : (∑ i ∈ range (n-k), tc n k m (.tailSimple i)) =
      if 1 = m then n-k-1 else 0 := by
    by_cases h : k < n
    · rw [show n-k = (n-k-1)+1 by omega,sum_range_succ]
      have f (i) (hi : i ∈ range (n-k-1)) : tc n k m (.tailSimple i) = if 1 = m then 1 else 0 := by
        have := mem_range.mp hi
        have z : i+1 < n-k := by omega
        simp [tc,dnTruncIsProj,z.ne,taildeg i z]
      rw [sum_congr rfl f,sum_const,card_range,smul_eq_mul]
      have z : tc n k m (.tailSimple (n-k-1)) = 0 := by
        simp [tc,dnTruncIsProj,show n-k-1+1 = n-k by omega]
      rw [z]
      split_ifs <;> simp
    · simp [show n-k = 0 by omega]
  unfold dnTruncMiddleCount
  rw [wf]
  change W _ (tc n k m) = _
  have g (i) : tc n k m (.tailProj i) = 0 := by simp [tc,dnTruncIsProj]
  simp only [dnTruncVertices,wa,wb,wm,e,g,sum_const_zero,add_zero,u,sum_add_distrib,
    dnMiddleCount,sr,countRange,Bool.and_eq_true,decide_eq_true_eq]
  have z : (∑ v ∈ range k, ∑ t ∈ range (k-1),
      if v = k-1 ∧ t = 0 ∧ k < n ∧ 1 = m then 1 else 0) =
      if k < n ∧ 1 = m then 1 else 0 := by
    simp [ite_and,show 0 < k-1 by omega,show k-1 < k by omega]
  rw [z]
  split_ifs <;> omega
end

section
open DnStrVertex
variable {n l r : ℕ}

lemma sw (f : DnStrVertex → ℕ) :
    W (dnStrVertices n) f = f str0 + (f str02 + f str021) +
      ∑ i ∈ range (n-1), ∑ d ∈ range (n-1-i), f (chain (i+1) (i+1+d)) := by
  simp only [dnStrVertices,wa,wb,wm]
  simp [W]

def predW (n) (x : DnStrVertex) (f : DnStrVertex → ℕ) :=
  W (dnStrVertices n) (fun y => if dnStrArrow n y x then f y else 0)

lemma pw (x : DnStrVertex) (j) : dnStrPredDimSum n x j = predW n x (fun y => dnStrDim y j) := by
  suffices ∀ (s : List DnStrVertex) (a : ℕ),
      (s.filter (fun y => dnStrArrow n y x)).foldl (fun b y => b + dnStrDim y j) a =
      a + W s (fun y => if dnStrArrow n y x then dnStrDim y j else 0) by
    simpa [dnStrPredDimSum,predW] using this (dnStrVertices n) 0
  intro s
  induction s with
  | nil => simp [W]
  | cons y s ih =>
    intro a
    rw [List.filter_cons]
    split <;> simp_all [W,add_assoc]

lemma iw (x) : dnStrInDeg n x = predW n x (fun _ => 1) := wf _ _

lemma cdelt (f : DnStrVertex → ℕ) (a : 1 ≤ l) (b : l ≤ r) (c : r < n) :
    (∑ i ∈ range (n-1), ∑ d ∈ range (n-1-i),
      if i+1 = l ∧ i+1+d = r then f (chain (i+1) (i+1+d)) else 0) = f (chain l r) := by
  rw [sum_eq_single_of_mem (l-1) (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem (r-l) (mem_range.mpr (by omega))]
    · simp [show l-1+1=l by omega,show l+(r-l)=r by omega]
    · intro d _ ne
      exact if_neg (by omega)
  · intro i _ ne
    exact sum_eq_zero fun d _ => if_neg (by omega)

lemma pzero (f : DnStrVertex → ℕ) : predW n str0 f = f str021 := by
  unfold predW
  rw [sw]
  simp [dnStrArrow]

lemma pbranch (a : 4 ≤ n) (f : DnStrVertex → ℕ) :
    predW n str021 f = f str02 + f (chain 1 2) := by
  unfold predW
  rw [sw,← cdelt (n:=n) f (l:=1) (r:=2) (by omega) (by omega) (by omega)]
  have e (i j) : dnStrArrow n (chain i j) str021 = true ↔ i = 1 ∧ j = 2 := by
    unfold dnStrArrow
    split <;> grind
  simp only [e]
  congr 1
  simp [dnStrArrow]

lemma chainarr (i j) : dnStrArrow n (chain i j) (chain l r) =
    (decide (1 ≤ i ∧ i ≤ j ∧ j < n ∧ 1 ≤ l ∧ l ≤ r ∧ r < n) &&
    (decide (i = l+1 ∧ j = r) || (decide (i = l ∧ j = r+1) && !(decide (l = 1 ∧ r = 1))))) := by
  unfold dnStrArrow
  split <;> grind

lemma pc (f : DnStrVertex → ℕ) (a : 1 ≤ l) (b : l ≤ r) (c : r < n-1) :
    predW n (chain l r) f =
      if l = 1 ∧ r = 1 then f str021 else
      (if l < r then f (chain (l+1) r) else 0) + f (chain l (r+1)) := by
  unfold predW
  rw [sw]
  have e : dnStrArrow n str021 (chain l r) = true ↔ l = 1 ∧ r = 1 := by
    unfold dnStrArrow
    split <;> grind
  simp only [e,show dnStrArrow n str0 (chain l r) = false by rfl,
    show dnStrArrow n str02 (chain l r) = false by rfl,Bool.false_eq_true,if_false,zero_add]
  split_ifs
  · rw [add_eq_left]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [chainarr,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    grind
  all_goals
    rw [← cdelt (n:=n) f a (show l ≤ r+1 by omega) (by omega)]
    try rw [← cdelt (n:=n) f (l:=l+1) (r:=r) (by omega) (by omega) (by omega),← sum_add_distrib]
    simp only [zero_add]
    apply sum_congr rfl
    intro i hi
    try rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hi hj
    simp only [chainarr,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    grind

lemma smesh (a : 4 ≤ n) (x) (hx : x ∈ dnStrVertices n) (h : dnStrIsProj n x = false)
    (j : ℕ) : dnStrDim x j + dnStrDim (dnStrTau x) j = dnStrPredDimSum n x j := by
  rw [pw]
  cases x with
  | str0 => rw [pzero]; simp [dnStrDim,dnStrTau]; grind
  | str02 => simp [dnStrIsProj] at h
  | str021 => rw [pbranch a]; simp [dnStrDim,dnStrTau]; grind
  | chain l r =>
    simp [dnStrVertices] at hx
    simp [dnStrIsProj] at h
    obtain ⟨i,u,d,v,w,z⟩ := hx
    rw [pc _ (by omega) (by omega) (by omega)]
    unfold dnStrTau
    split <;> simp [dnStrDim] <;> grind

def sc (n m) (x : DnStrVertex) := if !dnStrIsProj n x && decide (dnStrInDeg n x = m) then 1 else 0
lemma scount (a : 4 ≤ n) (m : ℕ) (b : m ≠ 2) : dnStrMiddleCount n m =
    if 1 = m then n-1 else 0 := by
  have e (i) (hi : i ∈ range (n-1)) :
      (∑ d ∈ range (n-1-i), sc n m (chain (i+1) (i+1+d))) =
        if i < n-2 ∧ 1 = m then 1 else 0 := by
    have := mem_range.mp hi
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · by_cases g : i+1 = n-1
      · simp [sc,dnStrIsProj,g,show ¬i < n-2 by omega]
      · simp only [sc,dnStrIsProj,iw,pc (l:=i+1) (fun _ => 1) (by omega) (by omega) (show i+1+0 < n-1 by omega)]
        simp [g,show i < n-2 by omega]
    · intro d hd ne
      have := mem_range.mp hd
      by_cases g : i+1+d = n-1
      · simp [sc,dnStrIsProj,g]
      · simp only [sc,dnStrIsProj,iw,pc (l:=i+1) (fun _ => 1) (by omega) (by omega) (show i+1+d < n-1 by omega)]
        simp [show i+1 < i+1+d by omega,show i+1+d ≠ 1 by omega,Ne.symm b]
  unfold dnStrMiddleCount
  rw [wf]
  change W _ (sc n m) = _
  rw [sw,sum_congr rfl e]
  have z : sc n m str0 = if 1 = m then 1 else 0 := by simp [sc,dnStrIsProj,iw,pzero]
  have y : sc n m str021 = 0 := by simp [sc,dnStrIsProj,iw,pbranch a,Ne.symm b]
  have w : sc n m str02 = 0 := by simp [sc,dnStrIsProj]
  rw [z,y,w,show n-1 = n-2+1 by omega,sum_range_succ]
  by_cases g : 1 = m
  · have t : (∑ i ∈ range (n-2), if i < n-2 ∧ 1 = m then 1 else 0) = ∑ _ ∈ range (n-2), (1:ℕ) :=
      sum_congr rfl fun i hi => if_pos ⟨mem_range.mp hi,g⟩
    rw [t]
    subst m
    simp [add_comm]
  · simp [g]
end

lemma counts {n : ℕ} (a : 4 ≤ n) : dnMiddleCount n 1 = 3*n-6 ∧
    dnMiddleCount n 2 = (n-4)*(n-2) ∧ dnMiddleCount n 3 = n-2 := by
  simp [dc a]
  <;> omega
lemma tails {n k : ℕ} (a : 4 ≤ k) (b : k ≤ n) :
    dnTruncMiddleCount n k 3 = k-2 ∧ dnTruncMiddleCount n k 1 = n+2*k-6 := by
  obtain ⟨x,_,y⟩ := counts a
  simp [trunc a b,x,y]
  <;> omega
lemma strings {n : ℕ} (a : 4 ≤ n) : dnStrMiddleCount n 3 = 0 ∧ dnStrMiddleCount n 1 = n-1 := by
  simp [scount a 3 (by decide),scount a 1 (by decide)]
end Mesh

open Mesh
theorem OMA.solution : type_of% @OMA.S_mo_248514.main := by
  refine ⟨⟨balance,identityAR,?_⟩,?_,⟨?_,fun _ _ => tails⟩,?_,?_,?_⟩
  · intro Q h _ _ _
    have := identityAR Q h
    omega
  · intro Q
    exact ⟨by have := arrows Q; omega,rad Q,fun _ _ => nonp,am Q⟩
  · intro n a
    exact ⟨fun _ _ j b c _ => mesh a b c j,counts a⟩
  · intro n a
    exact ⟨fun x h p j _ => smesh a x h p j,strings a⟩
  · exact ⟨(strings (n:=4) (by decide)).2,(counts (n:=4) (by decide)).1⟩
  · exact ⟨(strings (n:=5) (by decide)).2,(tails (n:=5) (k:=4) (by decide) (by decide)).2,
      (counts (n:=5) (by decide)).1⟩
