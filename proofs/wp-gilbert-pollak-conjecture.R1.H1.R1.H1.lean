import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H1_R1

-- Step wp-gilbert-pollak-conjecture.R1.H1.R1.H1: hypothesis H1 of reduction wp-gilbert-pollak-conjecture.R1.H1.R1
-- Credit: @minimumnz

-- Gilbert–Pollak (1968), three terminals. Uses the walk cost lemmas in the parent reduction.
open scoped RealInnerProductSpace
namespace OMA.ThreeTerminals
open NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma wide {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ‖u‖ ≤ ‖u-v‖) (k : ‖v‖ ≤ ‖u-v‖) :
    1 ≤ ‖NormedSpace.normalize u - NormedSpace.normalize v‖ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg u) h 2
  have h2 := pow_le_pow_left₀ (norm_nonneg v) k 2
  rw [norm_sub_sq_real] at h1 h2
  have h3 : 2 * ⟪u,v⟫ ≤ ‖u‖ * ‖v‖ := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · nlinarith [norm_nonneg u]
    · nlinarith [norm_nonneg v]
  let a := NormedSpace.normalize u
  let b := NormedSpace.normalize v
  have x : 2 * ⟪a,b⟫ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))
    have e : ‖u‖ * (‖v‖ * ⟪a,b⟫) = ⟪u,v⟫ := by
      rw [← real_inner_smul_right,← real_inner_smul_left]
      simp [a,b]
    linarith
  have t : ‖a-b‖ ^ 2 ≥ 1 := by
    rw [norm_sub_sq_real, show ‖a‖ = 1 from norm_normalize hu, show ‖b‖ = 1 from norm_normalize hv]
    linarith
  change 1 ≤ ‖a-b‖
  nlinarith [norm_nonneg (a-b)]

lemma arc {s d : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d) (h : s^2+d^2=4) :
    2 * Real.sqrt 3 ≤ s + Real.sqrt 3 * d := by
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have le : d ≤ 2 := by nlinarith [sq_nonneg s]
  have k : (Real.sqrt 3 * (2-d))^2 ≤ s^2 := by
    rw [mul_pow,ht]
    nlinarith
  nlinarith [sq_nonneg (Real.sqrt 3 * (2-d) - s)]

lemma normUnit (x : E) : ‖NormedSpace.normalize x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (norm_normalize h).le

lemma proj (x : E) : ⟪NormedSpace.normalize x,x⟫ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  conv_lhs => rhs; rw [← norm_smul_normalize x]
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_normalize h]
  ring

-- At the widest angle use the two perpendicular angle bisectors.
lemma bisectors {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : 1 ≤ ‖a-b‖) :
    ∃ U V : E, ‖U‖ ≤ 2 ∧ ‖V‖ ≤ 2 ∧ ‖U+V‖ ≤ 2 ∧
      Real.sqrt 3 ≤ ⟪U,a⟫ ∧ Real.sqrt 3 ≤ ⟪V,b⟫ := by
  let e := NormedSpace.normalize (a+b)
  let f := NormedSpace.normalize (a-b)
  let g := Real.sqrt 3 • f
  have ort : ⟪a+b,a-b⟫ = 0 := by
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,ha,hb,real_inner_comm a b]
    ring
  have eg : ⟪e,g⟫ = 0 := by
    simp only [e,g,f,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right,ort,mul_zero]
  have es : ⟪e,a⟫ + ⟪e,b⟫ = ‖a+b‖ := by rw [← inner_add_right];exact proj _
  have ed : ⟪e,a⟫ - ⟪e,b⟫ = 0 := by
    rw [← inner_sub_right]
    simp only [e,NormedSpace.normalize,real_inner_smul_left,ort,mul_zero]
  have gs : ⟪g,a⟫ + ⟪g,b⟫ = 0 := by
    rw [← inner_add_right,real_inner_comm]
    simp only [g,f,NormedSpace.normalize,real_inner_smul_right,ort,mul_zero]
  have gd : ⟪g,a⟫ - ⟪g,b⟫ = Real.sqrt 3 * ‖a-b‖ := by
    rw [← inner_sub_right,show g = Real.sqrt 3 • f from rfl,real_inner_smul_left,proj]
  have e1 : ‖e‖ ≤ 1 := normUnit _
  have e2 : ‖e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e]
  have g2 : ‖g‖ ^ 2 ≤ 3 := by
    rw [show g = Real.sqrt 3 • f from rfl,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (by norm_num)]
    have f1 : ‖f‖ ≤ 1 := normUnit _
    nlinarith [norm_nonneg f]
  have ax := arc (norm_nonneg (a+b)) hd (by
    rw [norm_add_sq_real,norm_sub_sq_real,ha,hb];ring)
  refine ⟨e+g,e-g,?_,?_,?_,?_,?_⟩
  · nlinarith [norm_add_sq_real e g]
  · nlinarith [norm_sub_sq_real e g]
  · rw [show e+g+(e-g) = e+e by abel]
    linarith [norm_add_le e e]
  · rw [inner_add_left]
    linarith
  · rw [inner_sub_left]
    linarith

lemma tripod (A B C O : E) (ab : B ≠ A) (ac : C ≠ A)
    (lb : dist B A ≤ dist B C) (lc : dist C A ≤ dist B C) :
    Real.sqrt 3 / 2 * (dist B A + dist C A) ≤ dist B O + dist O C + dist A O := by
  have ub := sub_ne_zero.mpr ab
  have uc := sub_ne_zero.mpr ac
  rw [dist_eq_norm,dist_eq_norm] at lb lc
  obtain ⟨U,V,hu,hv,hboth,h1,h2⟩ :=
    bisectors (norm_normalize ub) (norm_normalize uc)
      (wide ub uc (by rwa [sub_sub_sub_cancel_right]) (by rwa [sub_sub_sub_cancel_right]))
  have high (x y : E) (h : ‖x‖ ≤ 2) : ⟪x,y⟫ ≤ 2 * ‖y‖ :=
    (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))
  have low (x y : E) (h : Real.sqrt 3 ≤ ⟪x,NormedSpace.normalize y⟫) :
      Real.sqrt 3 * ‖y‖ ≤ ⟪x,y⟫ := by
    have e := mul_le_mul_of_nonneg_left h (norm_nonneg y)
    rw [← real_inner_smul_right,norm_smul_normalize,mul_comm] at e
    exact e
  have eq : ⟪U,B-A⟫ + ⟪V,C-A⟫ =
      ⟪U,B-O⟫ + ⟪V,C-O⟫ + ⟪U+V,O-A⟫ := by
    simp only [inner_add_left,inner_sub_right]
    ring
  rw [dist_comm O C,dist_comm A O]
  simp only [dist_eq_norm]
  linarith [low U _ h1,low V _ h2,high U (B-O) hu,high V (C-O) hv,high (U+V) (O-A) hboth]

open SimpleGraph
lemma contact {X : Type*} {T : SimpleGraph X} {a b c : X}
    (p : T.Walk b c) (q : T.Walk a b) (hn : q.edges.Nodup) :
    ∃ o ∈ p.support, ∃ t : T.Walk a o, t.edges.Nodup ∧ t.edges ⊆ q.edges ∧
      t.edges.Disjoint p.edges := by
  induction q with
  | nil => exact ⟨_,p.start_mem_support,.nil,by simp⟩
  | @cons a u b e q ih =>
    by_cases h : a ∈ p.support
    · exact ⟨_,h,.nil,by simp⟩
    rw [Walk.edges_cons,List.nodup_cons] at hn
    obtain ⟨o,m,t,ht,sub,d⟩ := ih p hn.2
    refine ⟨o,m,.cons e t,?_⟩
    rw [Walk.edges_cons,Walk.edges_cons,List.nodup_cons]
    refine ⟨⟨fun he => hn.1 (sub he),ht⟩,List.cons_subset_cons _ sub,?_⟩
    intro z hz hq
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h (p.fst_mem_support_of_mem_edges hq)
    · exact d hz hq
open OMA.S_wp_gilbert_pollak_conjecture
open OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1


lemma junction (Q : Finset (EuclideanSpace ℝ (Fin 2))) (T : SimpleGraph Q) (hT : T.IsTree) (a b c : Q) :
    ∃ o : Q, dist b.1 o.1 + dist o.1 c.1 + dist a.1 o.1 ≤ treeLength Q T := by
  classical
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath b c
  obtain ⟨q,hq⟩ := hT.connected.exists_isPath a b
  obtain ⟨o,ho,t,ht,_,hd⟩ := contact p q hq.isTrail.edges_nodup
  have key := sum_darts_le_treeLength Q T (t.darts ++ p.darts) (by
    rw [List.map_append]
    exact List.nodup_append'.mpr ⟨ht,hp.isTrail.edges_nodup,hd⟩)
  let l := p.takeUntil o ho
  let r := p.dropUntil o ho
  have e : l.darts ++ r.darts = p.darts := by
    rw [← Walk.darts_append]
    exact congrArg Walk.darts (p.take_spec ho)
  rw [← e,List.map_append,List.map_append,List.sum_append,List.sum_append] at key
  exact ⟨o,by linarith [walk_dist_le_sum_darts Q T l,walk_dist_le_sum_darts Q T r,
    walk_dist_le_sum_darts Q T t]⟩

lemma cost (P : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : P) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : (Finset.univ : Finset P) = {a,b,c}) :
    treeLength P (starGraph a) = dist b.1 a.1 + dist c.1 a.1 := by
  classical
  unfold treeLength
  simp only [all,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,
    ab,ac,bc,ab.symm,ac.symm,not_false_eq_true,or_self,starGraph_adj]
  simp [ab,ac,bc,ab.symm,ac.symm,bc.symm]
  rw [dist_comm a.1 b.1,dist_comm a.1 c.1]
  ring

lemma three (P : Finset (EuclideanSpace ℝ (Fin 2))) (hp : P.card = 3) (Q : Finset (EuclideanSpace ℝ (Fin 2))) (sub : P ⊆ Q)
    (T : SimpleGraph Q) (hT : T.IsTree) :
    ∃ M : SimpleGraph P, M.IsTree ∧ Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  classical
  have one (a b c : P) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (all : (Finset.univ : Finset P) = {a,b,c})
      (s : dist b.1 a.1 ≤ dist b.1 c.1) (t : dist c.1 a.1 ≤ dist b.1 c.1) :
      ∃ M : SimpleGraph P, M.IsTree ∧ Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
    refine ⟨starGraph a,isTree_starGraph a,?_⟩
    rw [cost P a b c ab ac bc all]
    obtain ⟨o,ho⟩ := junction Q T hT ⟨a.1,sub a.2⟩ ⟨b.1,sub b.2⟩ ⟨c.1,sub c.2⟩
    exact (tripod a.1 b.1 c.1 o.1 (fun h => ab.symm (Subtype.ext h))
      (fun h => ac.symm (Subtype.ext h)) s t).trans ho
  obtain ⟨a,b,c,ab,ac,bc,all⟩ := Finset.card_eq_three.mp
    (show (Finset.univ : Finset P).card = 3 by simpa using hp)
  rcases le_total (dist b.1 a.1) (dist b.1 c.1) with h | h
  · rcases le_total (dist c.1 a.1) (dist b.1 c.1) with k | k
    · exact one a b c ab ac bc all h k
    · exact one b c a bc ab.symm ac.symm (by rw [all];ext; simp;tauto)
        (by rwa [dist_comm c.1 b.1]) (by rw [dist_comm a.1 b.1]; exact h.trans k)
  · rcases le_total (dist c.1 a.1) (dist b.1 a.1) with k | k
    · exact one c b a bc.symm ac.symm ab.symm (by rw [all];ext;simp;tauto)
        h (by rwa [dist_comm a.1 c.1])
    · exact one b c a bc ab.symm ac.symm (by rw [all];ext; simp;tauto)
        (by rw [dist_comm c.1 b.1];exact h.trans k) (by rwa [dist_comm a.1 b.1])

end OMA.ThreeTerminals

theorem OMA.solution : OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1.H1 := by
  exact OMA.ThreeTerminals.three
