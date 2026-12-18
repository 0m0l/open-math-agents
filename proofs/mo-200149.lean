import OMAStatements.S_mo_200149
import Mathlib

open OMA.S_mo_200149

namespace OMA.P_mo_200149

variable {Q : FinQuiver} {u v w z : Fin Q.numVerts}

@[simp] lemma eq_path (p q : Path Q u v) : pathEq p q = true ↔ p = q := by
  induction p with
  | nil u =>
    cases q <;> simp [pathEq]
  | @cons u v w a p ih =>
    cases q with
    | nil => simp [pathEq]
    | cons a' q =>
      rename_i v'
      by_cases h : v = v'
      · subst v'
        simp [pathEq, ih]
      · simp [pathEq, h]

@[simp] lemma eq_zero (s t : Term0 Q u v) : term0Eq s t = true ↔ s = t := by
  rcases s with ⟨m,l,r⟩
  rcases t with ⟨n,p,q⟩
  by_cases h : m = n
  · subst n
    simp [term0Eq]
  · simp [term0Eq,h]

@[simp] lemma eq_one (s t : Term1 Q u v) : term1Eq s t = true ↔ s = t := by
  rcases s with ⟨m,n,a,p,q⟩
  rcases t with ⟨m',n',b,p',q'⟩
  by_cases h : m = m'
  · subst m'
    by_cases h' : n = n'
    · subst n'
      simp [term1Eq,and_assoc]
    · simp [term1Eq,h']
  · simp [term1Eq,h]

@[simp] lemma comp_nil (p : Path Q u v) : pathComp p (Path.nil v) = p := by
  induction p <;> simp_all [pathComp]

lemma comp_assoc (p : Path Q u v) (q : Path Q v w) (r : Path Q w z) :
    pathComp (pathComp p q) r = pathComp p (pathComp q r) := by
  induction p <;> simp_all [pathComp]

lemma comp_len (p : Path Q u v) (q : Path Q v w) :
    pathLen (pathComp p q) = pathLen p + pathLen q := by
  induction p <;> simp_all [pathComp,pathLen,Nat.add_assoc]

@[simp] lemma left_left (p : Path Q u v) (q : Path Q v w) (x : Bimod1 Q w z) :
    leftMul1 p (leftMul1 q x) = leftMul1 (pathComp p q) x := by
  simp [leftMul1,List.map_map,Function.comp_def,comp_assoc]

lemma deriv_comp (p : Path Q u v) (q : Path Q v w) :
    foxDerivPath (pathComp p q) = rightMul1 (foxDerivPath p) q ++ leftMul1 p (foxDerivPath q) := by
  induction p with
  | nil => simp [foxDerivPath,pathComp,rightMul1,leftMul1]
  | cons a p ih =>
    simp [foxDerivPath,pathComp,ih,leftMul1,rightMul1,List.map_append,List.map_map,Function.comp_def,comp_assoc]

@[simp] lemma b0_append (x y : Bimod0 Q u v) (t : Term0 Q u v) :
    b0Coeff (x ++ y) t = b0Coeff x t + b0Coeff y t := by
  induction x with
  | nil => simp [b0Coeff]
  | cons h x ih => rcases h with ⟨s,c⟩; simp [b0Coeff,ih,add_assoc]

@[simp] lemma b1_append (x y : Bimod1 Q u v) (t : Term1 Q u v) :
    b1Coeff (x ++ y) t = b1Coeff x t + b1Coeff y t := by
  induction x with
  | nil => simp [b1Coeff]
  | cons h x ih => rcases h with ⟨s,c⟩; simp [b1Coeff,ih,add_assoc]

@[simp] lemma d1_append (x y : Bimod1 Q u v) : d1 (x ++ y) = d1 x ++ d1 y := by
  induction x with
  | nil => rfl
  | cons h x ih => rcases h with ⟨s,c⟩; simp [d1,ih]

@[simp] lemma scale_append (c : Int) (x y : Bimod1 Q u v) :
    scale1 c (x ++ y) = scale1 c x ++ scale1 c y := by simp [scale1]

@[simp] lemma b1_scale (c : Int) (x : Bimod1 Q u v) (t : Term1 Q u v) :
    b1Coeff (scale1 c x) t = c * b1Coeff x t := by
  induction x with
  | nil => simp [scale1,b1Coeff]
  | cons h x ih =>
    rcases h with ⟨s,d⟩
    change (if term1Eq s t then c*d else 0) + b1Coeff (scale1 c x) t = c * ((if term1Eq s t then d else 0) + b1Coeff x t)
    rw [ih,mul_add]
    split <;> simp_all

lemma left_cons (p : Path Q u v) (s : Term1 Q v w) (c : Int) (x : Bimod1 Q v w) :
    leftMul1 p ((s,c)::x) = (⟨s.src,s.tgt,s.arr,pathComp p s.pre,s.suf⟩,c)::leftMul1 p x := rfl

lemma scale_cons (c d : Int) (s : Term1 Q u v) (x : Bimod1 Q u v) :
    scale1 c ((s,d)::x) = (s,c*d)::scale1 c x := rfl

lemma telescoping (q : Path Q v w) (p : Path Q u v) (c : Int) (t : Term0 Q u w) :
    b0Coeff (d1 (scale1 c (leftMul1 p (foxDerivPath q)))) t =
      (if term0Eq ⟨w,pathComp p q,Path.nil w⟩ t then c else 0) -
      (if term0Eq ⟨v,p,q⟩ t then c else 0) := by
  induction q with
  | nil =>
    rw [comp_nil]
    simp [foxDerivPath,leftMul1,scale1,d1,b0Coeff]
  | @cons v w z a q ih =>
    simp only [foxDerivPath,left_cons,left_left,scale_cons,d1,b0Coeff,Int.mul_one]
    rw [ih]
    simp only [comp_assoc,pathComp,comp_nil]
    split_ifs <;> omega

lemma first_part (r : PPoly Q u v) (t : Term0 Q u v) :
    b0Coeff (d1 (foxDeriv r)) t = b0Coeff (boundary0 r) t := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    rcases h with ⟨p,c⟩
    simp only [foxDeriv,d1_append,b0_append,ih,boundary0,b0Coeff]
    have H := telescoping p (Path.nil u) c t
    have hLeft : leftMul1 (Path.nil u) (foxDerivPath p) = foxDerivPath p := by simp [leftMul1,pathComp]
    rw [hLeft] at H
    change b0Coeff (d1 (scale1 c (foxDerivPath p))) t = (if term0Eq ⟨v,p,Path.nil v⟩ t then c else 0) - (if term0Eq ⟨u,Path.nil u,p⟩ t then c else 0) at H
    rw [H]
    split_ifs <;> omega

lemma poly_cons (p : Path Q u v) (q : Path Q v w) (c : Int) (r : PPoly Q v w) :
    polyLeftMul p ((q,c)::r) = (pathComp p q,c)::polyLeftMul p r := rfl

lemma left_append (p : Path Q u v) (x y : Bimod1 Q v w) :
    leftMul1 p (x ++ y) = leftMul1 p x ++ leftMul1 p y := by simp [leftMul1]

lemma left_scale (p : Path Q u v) (c : Int) (x : Bimod1 Q v w) :
    leftMul1 p (scale1 c x) = scale1 c (leftMul1 p x) := by
  simp [leftMul1,scale1,List.map_map,Function.comp_def]

lemma poly_part (p : Path Q u v) (r : PPoly Q v w) (t : Term1 Q u w) :
    b1Coeff (foxDeriv (polyLeftMul p r)) t =
      b1Coeff (leftMul1 p (foxDeriv r)) t +
      (r.map (fun qc => qc.2 * b1Coeff (rightMul1 (foxDerivPath p) qc.1) t)).foldr (· + ·) 0 := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    rcases h with ⟨q,c⟩
    simp only [poly_cons,List.map_cons,foxDeriv,deriv_comp,scale_append,b1_append,List.foldr_cons,ih,left_append,left_scale,b1_scale]
    omega

lemma simpRed1_apply (x : Bimod1 Q u v) (a : Fin (Q.numArrs u v)) :
    simpRed1 x a = b1Coeff x ⟨u,v,a,Path.nil u,Path.nil v⟩ := rfl

lemma left_nonempty (p : Path Q u v) (hp : 0 < pathLen p) (x : Bimod1 Q v w)
    (a : Fin (Q.numArrs u w)) :
    simpRed1 (leftMul1 p x) a = 0 := by
  induction x with
  | nil => rfl
  | cons h x ih =>
    rcases h with ⟨s,c⟩
    simp only [left_cons,simpRed1_apply,b1Coeff]
    rw [← simpRed1_apply,ih,add_zero]
    split
    · rename_i h
      have H := (eq_one _ _).mp h
      have Hlen := congrArg (fun t : Term1 Q u w => pathLen t.pre) H
      simp [comp_len,pathLen] at Hlen
      omega
    · rfl

lemma path_red (p : Path Q u v) (a : Fin (Q.numArrs u v)) :
    simpRed1 (foxDerivPath p) a = if pathEq p (Path.cons a (Path.nil v)) then 1 else 0 := by
  cases p with
  | nil => simp [foxDerivPath,simpRed1,b1Coeff,pathEq]
  | @cons u w v b p =>
    simp only [foxDerivPath,simpRed1_apply,b1Coeff]
    rw [← simpRed1_apply,left_nonempty _ (by simp [pathLen]),add_zero]
    change (if term1Eq ⟨u,w,b,Path.nil u,p⟩ ⟨u,v,a,Path.nil u,Path.nil v⟩ then (1 : Int) else 0) = (if pathEq (Path.cons b p) (Path.cons a (Path.nil v)) then 1 else 0)
    have H : (term1Eq ⟨u,w,b,Path.nil u,p⟩ ⟨u,v,a,Path.nil u,Path.nil v⟩ = true) ↔ pathEq (Path.cons b p) (Path.cons a (Path.nil v)) = true := by
      rw [eq_one,eq_path]
      by_cases h : w = v
      · subst w
        simp
      · simp [h]
    by_cases h : pathEq (Path.cons b p) (Path.cons a (Path.nil v)) = true
    · rw [if_pos (H.mpr h),if_pos h]
    · rw [if_neg (fun he => h (H.mp he)),if_neg h]

lemma red_part (r : PPoly Q u v) (a : Fin (Q.numArrs u v)) :
    simpRed1 (foxDeriv r) a = pCoeff r (Path.cons a (Path.nil v)) := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    rcases h with ⟨p,c⟩
    simp only [foxDeriv,simpRed1_apply,b1_append,b1_scale,pCoeff]
    rw [← simpRed1_apply,← simpRed1_apply,path_red,ih]
    split <;> simp_all

lemma admissible (r : PPoly Q u v) (h : IsAdmissiblePoly r) :
    InRadBimod1 (foxDeriv r) := by
  intro a
  rw [red_part]
  exact h _ (by simp [pathLen])

lemma admissible_single (p : Path Q u v) (h : 2 ≤ pathLen p) :
    IsAdmissiblePoly [(p,1)] := by
  intro q hq
  simp only [pCoeff,add_zero]
  split
  · rename_i he
    have := (eq_path _ _).mp he
    subst q
    omega
  · rfl

end OMA.P_mo_200149

open OMA.P_mo_200149

theorem OMA.solution : type_of% @OMA.S_mo_200149.main := by
  refine ⟨fun _ _ _ => first_part,fun _ _ _ _ => deriv_comp,fun _ _ _ _ => poly_part,
    fun _ _ _ => red_part,fun _ _ _ => admissible,?_,?_,?_⟩
  · let p : Path quiverA3 ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      Path.cons (v := ⟨1,by decide⟩) ⟨0,by decide⟩ (Path.cons ⟨0,by decide⟩ (Path.nil _))
    refine ⟨[(p,1)],⟨⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,Path.nil _,Path.cons ⟨0,by decide⟩ (Path.nil _)⟩,
      admissible_single p (by decide),admissible _ (admissible_single p (by decide)),by decide⟩
  · let p : Path quiverLoop1 ⟨0,by decide⟩ ⟨0,by decide⟩ :=
      Path.cons (v := ⟨0,by decide⟩) ⟨0,by decide⟩ (Path.cons ⟨0,by decide⟩ (Path.nil _))
    refine ⟨[(p,1)],⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,Path.nil _,Path.cons ⟨0,by decide⟩ (Path.nil _)⟩,
      admissible_single p (by decide),admissible _ (admissible_single p (by decide)),by decide⟩
  · refine ⟨[(Path.cons ⟨0,by decide⟩ (Path.nil _),1)],?_⟩
    intro h
    have H := h ⟨0,by decide⟩
    exact (by decide : simpRed1 (foxDeriv [(Path.cons (Q := quiverA2) (u := ⟨0,by decide⟩) (v := ⟨1,by decide⟩) ⟨0,by decide⟩ (Path.nil _),1)]) ⟨0,by decide⟩ ≠ 0) H
