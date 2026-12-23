import OMAStatements.S_mo_347568
import Mathlib

-- Problem: mo-347568
-- Upstream: https://mathoverflow.net/questions/347568
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_347568
namespace OMA.Aux_mo_347568

lemma refineCone {d a b : Nat} (F : ConeFamily d) (f : LinMap d a) (g : LinMap a b)
    (y z : Vec b) (h : chowCone (chowQuotient F f) g y z) :
    chowCone F (g.comp f) y z := by
  rintro C hc ⟨m,x,hm,hx,he⟩
  have hp : projCone f C (f.toFun x) := ⟨1,x,by decide,hx,by funext i; simp [vecSmul]⟩
  obtain ⟨n,u,hn,hu,eu⟩ := h _ ⟨f.toFun x,rfl⟩ ⟨m,f.toFun x,hm,fun _ _ p => p,he⟩
  obtain ⟨k,v,hk,hv,ev⟩ := hu C hc hp
  refine ⟨k*n,v,Nat.mul_pos hk hn,hv,?_⟩
  change g.toFun (f.toFun v) = _
  rw [ev,g.map_smul,eu]
  funext i
  simp [vecSmul,mul_assoc]

def q (x : Vec 4) := x 0 + x 2

lemma adjust (l : List (Fin 5)) (cs : List Nat) (hl : cs.length = l.length)
    (hp : 0 < q (linComb cs (l.map p4Ray))) (t : Int) (ht : 0 < t) :
    ∃ ds : List Nat, ds.length = l.length ∧ q (linComb ds (l.map p4Ray)) = t ∧
      linComb ds (l.map p4Ray) 1 = linComb cs (l.map p4Ray) 1 ∧
      linComb ds (l.map p4Ray) 3 = linComb cs (l.map p4Ray) 3 := by
  induction l generalizing cs t with
  | nil =>
    simp at hl
    subst cs
    simp [q,linComb,vecZero] at hp
  | cons i l ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      have eq (b : Nat) (bs : List Nat) :
          q (linComb (b::bs) ((i::l).map p4Ray)) =
          b * q (p4Ray i) + q (linComb bs (l.map p4Ray)) := by
        simp only [List.map_cons,linComb,q,vecAdd,vecSmul]
        ring
      rw [eq] at hp
      by_cases h : 0 < t - c * q (p4Ray i) ∧ 0 < q (linComb cs (l.map p4Ray))
      · obtain ⟨ds,hd,he,h1,h3⟩ := ih cs hl h.2 _ h.1
        refine ⟨c::ds,by simp [hd],by rw [eq,he]; omega,?_⟩
        simp only [List.map_cons,linComb,vecAdd,h1,h3,and_self]
      have hr : q (p4Ray i) = 1 ∧ p4Ray i 1 = 0 ∧ p4Ray i 3 = 0 ∨ q (p4Ray i) ≤ 0 := by
        fin_cases i <;> decide
      rcases hr with ⟨hr,h1,h3⟩ | hr
      · by_cases hs : 0 < q (linComb cs (l.map p4Ray))
        · obtain ⟨ds,hd,he,e1,e3⟩ := ih cs hl hs t ht
          refine ⟨0::ds,by simp [hd],by rw [eq,he]; simp,?_⟩
          simp [linComb,vecAdd,vecSmul,h1,h3,e1,e3]
        · refine ⟨(t - q (linComb cs (l.map p4Ray))).toNat::cs,by simp [hl],?_,?_⟩
          · rw [eq,hr,mul_one]; omega
          simp [linComb,vecAdd,vecSmul,h1,h3]
      · have : (c : Int) * q (p4Ray i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hr
        omega

lemma move (C : Vec 4 → Prop) (hc : fanP4 C) (x : Vec 3)
    (hx : 0 < x 0) (t : Int) (ht : 0 < t) (h : projCone psi1 C x) :
    projCone psi1 C (vec3 t (x 1) (x 2)) := by
  obtain ⟨l,_,rfl⟩ := hc
  obtain ⟨m,v,hm,⟨k,cs,hk,hl,he⟩,hv⟩ := h
  rw [List.length_map] at hl
  have E : psi1.toFun (linComb cs (l.map p4Ray)) = vecSmul k (vecSmul m x) := by
    rw [← he,psi1.map_smul,hv]
  have H := congrFun E 0
  change q _ = (k : Int) * (m * x 0) at H
  obtain ⟨ds,hd,hdq,h1,h3⟩ := adjust l cs hl (by rw [H]; positivity)
    ((k : Int) * (m * t)) (by positivity)
  refine ⟨k*m,linComb ds (l.map p4Ray),Nat.mul_pos hk hm,
    ⟨1,ds,by decide,by simp [hd],by funext i; simp [vecSmul]⟩,?_⟩
  have E1 := congrFun E 1
  have E2 := congrFun E 2
  change linComb cs (l.map p4Ray) 1 = (k : Int) * (m * x 1) at E1
  change linComb cs (l.map p4Ray) 3 = (k : Int) * (m * x 2) at E2
  funext i
  fin_cases i
  · change q _ = ((↑(k*m) : Int) * t)
    rw [hdq,Nat.cast_mul,mul_assoc]
  · change linComb ds (l.map p4Ray) 1 = (↑(k*m) : Int) * x 1
    rw [h1,E1,Nat.cast_mul,mul_assoc]
  · change linComb ds (l.map p4Ray) 3 = (↑(k*m) : Int) * x 2
    rw [h3,E2,Nat.cast_mul,mul_assoc]

lemma shift (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    chowCone (chowQuotient fanP4 psi1) psi2 (vec2 a 1) (vec2 b 1) := by
  rintro _ ⟨y,rfl⟩ ⟨m,x,hm,hx,he⟩
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  change x 0 = (m : Int) * a at e0
  change x 1 + x 2 = (m : Int) * 1 at e1
  refine ⟨m,vec3 (m*b) (x 1) (x 2),hm,?_,?_⟩
  · intro C hc hy
    exact move C hc x (by rw [e0]; positivity) _ (by positivity) (hx C hc hy)
  · funext i
    fin_cases i
    · rfl
    · exact e1

lemma compEq (x : Vec 4) : (psi2.comp psi1).toFun x = (pi2.comp pi1).toFun x := by
  funext i
  fin_cases i
  · rfl
  · change x 1 + x 3 = x 1 + x 2 - (x 2 - x 3)
    omega

lemma pairProj (i j : Fin 5) (x : Vec 3)
    (h : projCone pi1 (InCone ([i,j].map p4Ray)) x) :
    ∃ (m a b : Nat), 0 < m ∧
      vecSmul m x = pi1.toFun (linComb [a,b] ([i,j].map p4Ray)) := by
  obtain ⟨m,v,hm,⟨k,cs,hk,hl,he⟩,hv⟩ := h
  match cs with
  | [] => simp at hl
  | [_] => simp at hl
  | a::b::ds =>
    simp at hl
    subst ds
    refine ⟨k*m,a,b,Nat.mul_pos hk hm,?_⟩
    rw [← he,pi1.map_smul,hv]
    funext r
    simp [vecSmul,mul_assoc]

lemma diagonal (x : Vec 3) (h : chowCone fanP4 pi1 (vec3 1 1 0) x) :
    x 0 = x 1 ∧ x 2 = 0 := by
  obtain ⟨m,a,b,hm,e⟩ := pairProj 1 2 x (h _ ⟨[1,2],⟨0,by decide⟩,rfl⟩
    ⟨1,linComb [1,1] ([1,2].map p4Ray),by decide,
      ⟨1,[1,1],by decide,rfl,by funext i; simp [vecSmul]⟩,by funext i; fin_cases i <;> rfl⟩)
  obtain ⟨n,c,d,hn,f⟩ := pairProj 3 4 x (h _ ⟨[3,4],⟨0,by decide⟩,rfl⟩
    ⟨1,linComb [1,1] ([3,4].map p4Ray),by decide,
      ⟨1,[1,1],by decide,rfl,by funext i; simp [vecSmul]⟩,by funext i; fin_cases i <;> rfl⟩)
  constructor
  · apply mul_left_cancel₀ (show (n : Int) ≠ 0 by omega)
    exact (congrFun f 0).trans (congrFun f 1).symm
  · apply mul_left_cancel₀ (show (m : Int) ≠ 0 by omega)
    have E := congrFun e 2
    change (m : Int) * x 2 = (a : Int) * 0 + ((b : Int) * 0 + 0) - ((a : Int) * 0 + ((b : Int) * 0 + 0)) at E
    simpa using E

lemma sep : ¬ ChowEquiv (chowQuotient fanP4 pi1) pi2 (vec2 1 1) (vec2 2 1) := by
  intro h
  obtain ⟨m,x,hm,hx,e⟩ := (h _ ⟨vec3 1 1 0,rfl⟩).mp
    ⟨1,vec3 1 1 0,by decide,fun _ _ p => p,by funext i; fin_cases i <;> rfl⟩
  obtain ⟨h1,h2⟩ := diagonal x hx
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  change x 0 = (m : Int) * 2 at e0
  change x 1 - x 2 = (m : Int) * 1 at e1
  omega

lemma distinct {d : Nat} {F : ConeFamily d} {g : LinMap d 2}
    (h : ChowEquiv F g (vec2 1 1) (vec2 2 1)) :
    chowQuotient (chowQuotient fanP4 pi1) pi2 ≠ chowQuotient F g := by
  intro he
  apply sep
  intro C hc
  have go (y z : Vec 2) (hy : ChowEquiv F g y z) (p : projCone pi2 C y) :
      projCone pi2 C z := by
    have H : chowQuotient (chowQuotient fanP4 pi1) pi2
        (chowCone (chowQuotient fanP4 pi1) pi2 y) := ⟨y,rfl⟩
    rw [he] at H
    obtain ⟨w,hw⟩ := H
    suffices hh : chowCone (chowQuotient fanP4 pi1) pi2 y z from hh C hc p
    have H' : chowCone (chowQuotient fanP4 pi1) pi2 y y := fun _ _ a => a
    rw [hw] at H' ⊢
    exact fun D hd a => (hy D hd).mp (H' D hd a)
  exact ⟨go _ _ h,go _ _ (fun D hd => (h D hd).symm)⟩

lemma refineEq {d a b : Nat} (F : ConeFamily d) (f : LinMap d a) (g : LinMap a b)
    (y z : Vec b) (h : ChowEquiv (chowQuotient F f) g y z) :
    ChowEquiv F (g.comp f) y z := by
  intro C hc
  exact ⟨refineCone F f g y z (fun D hd => (h D hd).mp) C hc,
    refineCone F f g z y (fun D hd => (h D hd).mpr) C hc⟩

end OMA.Aux_mo_347568
open OMA.Aux_mo_347568

theorem OMA.solution : type_of% @OMA.S_mo_347568.main := by
  have rev : ChowEquiv (chowQuotient fanP4 psi1) psi2 (vec2 1 1) (vec2 2 1) :=
    fun C hc => ⟨shift 1 2 (by decide) (by decide) C hc,shift 2 1 (by decide) (by decide) C hc⟩
  have sim : ChowEquiv fanP4 (pi2.comp pi1) (vec2 1 1) (vec2 2 1) := by
    have e : psi2.comp psi1 = pi2.comp pi1 := by
      have aux {a b : Nat} (u v : LinMap a b) (he : u.toFun = v.toFun) : u = v := by
        cases u; cases v; congr
      exact aux _ _ (funext compEq)
    rw [← e]
    exact refineEq _ _ _ _ _ rev
  refine ⟨fun F f g => ⟨refineEq F f g,refineCone F f g⟩,
    ⟨?_,?_,sim,sep,distinct sim⟩,⟨?_,?_,?_,by decide⟩,⟨?_,?_,compEq,rev,distinct rev⟩⟩
  · intro y
    refine ⟨vec4 (y 0) (y 1) 0 (-y 2),?_⟩
    funext i
    fin_cases i
    · exact add_zero _
    · exact add_zero _
    · exact (zero_sub _).trans (neg_neg _)
  · intro y
    refine ⟨vec3 (y 0) (y 1) 0,?_⟩
    funext i
    fin_cases i
    · rfl
    · exact sub_zero _
  · simp only [conesMid3Fold,List.forall_mem_cons,List.not_mem_nil,false_implies,
      forall_const,and_true]
    decide
  · simp only [conesP2,List.forall_mem_cons,List.not_mem_nil,false_implies,
      forall_const,and_true]
    decide
  · simp only [conesBlP2,List.forall_mem_cons,List.not_mem_nil,false_implies,
      forall_const,and_true]
    decide
  · intro y
    refine ⟨vec4 (y 0) (y 1) 0 (y 2),?_⟩
    funext i
    fin_cases i
    · exact add_zero _
    · rfl
    · rfl
  · intro y
    refine ⟨vec3 (y 0) (y 1) 0,?_⟩
    funext i
    fin_cases i
    · rfl
    · exact add_zero _
