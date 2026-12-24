import OMAStatements.S_mo_225012
import Mathlib

-- Problem: mo-225012
-- Upstream: https://mathoverflow.net/questions/225012
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_225012
namespace OMA.Aux_mo_225012

def miss (e : Edge) (i : Face) := i ≠ e.1 ∧ i ≠ adj e ∧ i ≠ next e

def good (a b c : Face) : Prop :=
  (∃ e : Edge, e.1 = b ∧ adj e = c ∧ miss e a) ∧
  (∀ i : Face, i ≠ b → ∃ e : Edge, e.1 = b ∧ miss e a ∧ miss e i)

def link (b : Face) (j : Slot) : Prop :=
  let a := neighbors b j
  let c := neighbors b (j+1)
  a ≠ b ∧ c ≠ a ∧ neighbors b (j+2) ≠ a ∧
  neighbors b (j+3) ≠ a ∧ neighbors b (j+4) ≠ a ∧
  c ≠ neighbors b (j+3) ∧ c ≠ neighbors b (j+4) ∧
  neighbors b (j+2) ≠ neighbors b (j+3) ∧ neighbors b (j+2) ≠ neighbors b (j+4)

lemma links : ∀ b j, link b j := by
  unfold link
  decide +kernel

lemma localGood (b : Face) (j : Slot) :
    good (neighbors b j) b (neighbors b (j+1)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := links b j
  have t : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
  have u : j + 3 + 1 = j + 4 := by fin_cases j <;> decide
  constructor
  · exact ⟨(b,j+1), rfl, rfl, h1, h2.symm, by simp only [next,t]; exact h3.symm⟩
  intro i hi
  by_cases q : i = neighbors b (j+1) ∨ i = neighbors b (j+2)
  · refine ⟨(b,j+3), rfl, ⟨h1,h4.symm,?_⟩, hi, ?_, ?_⟩
    · simp only [next,u]; exact h5.symm
    · rcases q with rfl | rfl <;> assumption
    · simp only [next,u]; rcases q with rfl | rfl <;> assumption
  push Not at q
  exact ⟨(b,j+1), rfl, ⟨h1,h2.symm,by simp only [next,t]; exact h3.symm⟩,
    hi,q.1,by simp only [next,t]; exact q.2⟩

def tri (a b c : Face) := ∃ j, neighbors a j = b ∧ neighbors a (j+1) = c

lemma rot (a b c : Face) (h : tri a b c) : tri b c a := by
  obtain ⟨j,rfl,rfl⟩ := h
  revert j a
  unfold tri
  decide +kernel

abbrev Z := Face → Vec ℤ
abbrev H := Face → ℝ
abbrev P := Edge × Face
def V (z : Z) (h : H) := vertex (fun i => realVec (z i)) h
def S (z : Z) (h : H) (p : P) := h p.2 - dot (realVec (z p.2)) (V z h p.1)
def D (z : Z) := S z (fun _ => 1)
def det (a b c : Vec ℤ) := dot a (cross b c)

lemma plane (z : Z) (h : H) (e : Edge)
    (hd : det (z e.1) (z (adj e)) (z (next e)) = 1) :
    S z h (e,e.1) = 0 ∧ S z h (e,adj e) = 0 ∧ S z h (e,next e) = 0 := by
  have t := congrArg (Int.cast : ℤ → ℝ) hd
  simp only [det,dot,cross,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one] at t
  simp only [S,V,vertex,realVec,dot,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  constructor
  · linear_combination -h e.1 * t
  constructor
  · linear_combination -h (adj e) * t
  · linear_combination -h (next e) * t

lemma expandS (z : Z) (h : H) (e f : Edge) (i : Face)
    (hd : det (z e.1) (z (adj e)) (z (next e)) = 1) :
    S z h (e,i) = S z h (f,i) -
      (det (z i) (z (adj e)) (z (next e)) : ℝ) * S z h (f,e.1) -
      (det (z i) (z (next e)) (z e.1) : ℝ) * S z h (f,adj e) -
      (det (z i) (z e.1) (z (adj e)) : ℝ) * S z h (f,next e) := by
  unfold S
  change h i - dot _ (V z h e) = _
  generalize V z h f = w
  have t := congrArg (Int.cast : ℤ → ℝ) hd
  simp only [V,vertex,realVec,det,dot,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one] at t ⊢
  linear_combination -((z i).1 * w.1 + (z i).2.1 * w.2.1 + (z i).2.2 * w.2.2) * t

lemma chooseMin {α : Type} [Fintype α] (s d : α → ℝ) (hs : ∀ p, 0 ≤ s p)
    (hz : ∀ p, 0 < d p → 0 < s p) (hex : ∃ p, 0 < d p) :
    ∃ (t : ℝ) (p : α), 0 < d p ∧ 0 < s p ∧ s p - t * d p = 0 ∧
      (∀ q, 0 ≤ s q - t * d q) ∧
      ∀ q, 0 < s q → s q - t * d q = 0 → s p ≤ s q := by
  classical
  obtain ⟨q,hq⟩ := hex
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image
    (Finset.univ.filter fun p => 0 < d p) (fun p => s p / d p)
    ⟨q,by simp [hq]⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk hm
  let t := s k / d k
  have ht : 0 < t := div_pos (hz k hk) hk
  have hn (p : α) : 0 ≤ s p - t * d p := by
    apply sub_nonneg.mpr
    by_cases h : 0 < d p
    · exact (le_div_iff₀ h).mp (hm p h)
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)).trans (hs p)
  obtain ⟨p,hp,hl⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i => 0 < s i ∧ s i - t * d i = 0) s
    ⟨k,by simp [hz k hk,t,div_mul_cancel₀ _ hk.ne']⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp hl
  refine ⟨t,p,?_,hp.1,hp.2,hn,fun i a b => hl i ⟨a,b⟩⟩
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos ht.le h,hp.1,hp.2]

def rel (s : P → ℝ) (p : P) (a b c : Face) (x y z : ℤ) :=
  ∀ f : Edge, s p = s (f,p.2) - x * s (f,a) - y * s (f,b) - z * s (f,c)

lemma impossible (s r : P → ℝ) (p : P)
    (sn : ∀ q, 0 ≤ s q) (rn : ∀ q, 0 ≤ r q)
    (rz : r p = 0) (sm : ∀ q, 0 < s q → r q = 0 → s p ≤ s q)
    (pos : ∀ e i, miss e i → 0 < s (e,i))
    (zero : ∀ e : Edge, s (e,e.1) = 0 ∧ s (e,adj e) = 0 ∧
      r (e,e.1) = 0 ∧ r (e,adj e) = 0)
    (a b c : Face) (x y z : ℤ) (tr : tri a b c)
    (ib : p.2 ≠ b) (ic : p.2 ≠ c)
    (rs : rel s p a b c x y z) (rr : rel r p a b c x y z)
    (hx : x < 0) (hd : x+y+z < 1) : False := by
  obtain ⟨j,hj,hk⟩ := rot _ _ _ (rot _ _ _ tr)
  have g := localGood c j
  rw [hj,hk] at g
  have X : (x : ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
  have bad (f : Edge) (ma : miss f a)
      (B : y ≤ 0 ∨ (s (f,b) = 0 ∧ r (f,b) = 0))
      (C : z ≤ 0 ∨ (s (f,c) = 0 ∧ r (f,c) = 0))
      (extra : miss f p.2 ∨ x ≤ -2) : False := by
    have aux (i : Face) (v : ℤ) (h : v ≤ 0 ∨ (s (f,i) = 0 ∧ r (f,i) = 0)) :
        (v : ℝ) * s (f,i) ≤ 0 ∧ (v : ℝ) * r (f,i) ≤ 0 := by
      rcases h with h | ⟨h,k⟩
      · have hv : (v : ℝ) ≤ 0 := by exact_mod_cast h
        exact ⟨mul_nonpos_of_nonpos_of_nonneg hv (sn _),
          mul_nonpos_of_nonpos_of_nonneg hv (rn _)⟩
      simp [h,k]
    obtain ⟨bs,br⟩ := aux b y B
    obtain ⟨cs,cr⟩ := aux c z C
    have sa := pos f a ma
    have ra : r (f,a) = 0 := by
      linarith only [rr f,rz,br,cr,rn (f,p.2),rn (f,a),
        mul_le_mul_of_nonneg_right X (rn (f,a))]
    have m := sm _ sa ra
    rcases extra with mi | xx
    · linarith only [rs f,bs,cs,pos f _ mi,m,mul_le_mul_of_nonneg_right X sa.le]
    have xx' : (x : ℝ) ≤ -2 := by exact_mod_cast xx
    linarith only [rs f,bs,cs,sn (f,p.2),m,sa,mul_le_mul_of_nonneg_right xx' sa.le]
  by_cases Y : y ≤ 0
  · obtain ⟨f,hf,ma,mi⟩ := g.2 _ ic
    apply bad f ma (.inl Y) _ (.inl mi)
    rw [← hf]
    exact .inr ⟨(zero f).1,(zero f).2.2.1⟩
  by_cases Z' : z ≤ 0
  · obtain ⟨k,_,ha⟩ := rot _ _ _ tr
    have G := localGood b (k+1)
    rw [ha] at G
    obtain ⟨f,hf,ma,mi⟩ := G.2 _ ib
    apply bad f ma _ (.inl Z') (.inl mi)
    rw [← hf]
    exact .inr ⟨(zero f).1,(zero f).2.2.1⟩
  obtain ⟨f,hf,ha,ma⟩ := g.1
  apply bad f ma _ _ (.inr (by omega))
  · rw [← ha]
    exact .inr ⟨(zero f).2.1,(zero f).2.2.2⟩
  · rw [← hf]
    exact .inr ⟨(zero f).1,(zero f).2.2.1⟩

lemma cycleRel {s : P → ℝ} {p : P} {a b c : Face} {x y z : ℤ}
    (h : rel s p a b c x y z) : rel s p b c a y z x := by
  intro f
  rw [h f]
  ring

lemma degree (z : Z) (e : Edge) (i : Face) (hp : 0 < D z (e,i)) :
    det (z i) (z (adj e)) (z (next e)) + det (z i) (z (next e)) (z e.1) +
    det (z i) (z e.1) (z (adj e)) < 1 := by
  apply Int.cast_lt (R := ℝ) |>.mp
  simp only [D,S,V,vertex,realVec,det,dot,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one] at hp ⊢
  linarith only [hp]

lemma finish (z : Z) (h : H) (hd : ∀ e : Edge, det (z e.1) (z (adj e)) (z (next e)) = 1)
    (pos : ∀ e i, miss e i → 0 < S z h (e,i))
    (sn : ∀ q, 0 ≤ S z h q)
    (t : ℝ) (p : P) (dp : 0 < D z p) (sp : 0 < S z h p)
    (rz : S z h p - t * D z p = 0)
    (rn : ∀ q, 0 ≤ S z h q - t * D z q)
    (sm : ∀ q, 0 < S z h q → S z h q - t * D z q = 0 → S z h p ≤ S z h q) :
    False := by
  let r := fun q => S z h q - t * D z q
  have zero (e : Edge) : S z h (e,e.1) = 0 ∧ S z h (e,adj e) = 0 ∧
      r (e,e.1) = 0 ∧ r (e,adj e) = 0 := by
    obtain ⟨a,b,_⟩ := plane z h e (hd e)
    obtain ⟨c,d,_⟩ := plane z (fun _ => 1) e (hd e)
    simp [r,D,a,b,c,d]
  have bad := impossible _ r p sn rn rz sm pos zero
  let e := p.1
  let i := p.2
  let x := det (z i) (z (adj e)) (z (next e))
  let y := det (z i) (z (next e)) (z e.1)
  let w := det (z i) (z e.1) (z (adj e))
  have sum : x+y+w < 1 := degree z e i dp
  have rs : rel (S z h) p e.1 (adj e) (next e) x y w :=
    fun f => expandS z h e f i (hd e)
  have rr : rel r p e.1 (adj e) (next e) x y w := by
    intro f
    unfold r
    have rd : rel (D z) p e.1 (adj e) (next e) x y w :=
      fun g => expandS z (fun _ => 1) e g i (hd e)
    rw [rs f,rd f]
    ring
  have tr : tri e.1 (adj e) (next e) := ⟨e.2,rfl,rfl⟩
  obtain ⟨a,b,c⟩ := plane z h e (hd e)
  change 0 < S z h (e,p.2) at sp
  have ia : p.2 ≠ e.1 := fun q => sp.ne' (q.symm ▸ a)
  have ib : p.2 ≠ adj e := fun q => sp.ne' (by rw [q,b])
  have ic : p.2 ≠ next e := fun q => sp.ne' (by rw [q,c])
  by_cases X : x < 0
  · exact bad _ _ _ _ _ _ tr ib ic rs rr X sum
  by_cases Y : y < 0
  · exact bad _ _ _ _ _ _ (rot _ _ _ tr) ic ia (cycleRel rs) (cycleRel rr) Y (by omega)
  by_cases W : w < 0
  · exact bad _ _ _ _ _ _ (rot _ _ _ (rot _ _ _ tr)) ia ib
      (cycleRel (cycleRel rs)) (cycleRel (cycleRel rr)) W (by omega)
  have eq := rs (p.2,0)
  rw [show x = 0 by omega,show y = 0 by omega,show w = 0 by omega] at eq
  have zero' : S z h ((p.2,0),p.2) = 0 := (zero (p.2,0)).1
  simp [zero'] at eq
  exact sp.ne' eq

lemma existsD (z : Z)
    (bound : ∀ d : Vec ℝ, (∀ i, dot (realVec (z i)) d ≤ 0) → d = 0) :
    ∃ p, 0 < D z p := by
  by_contra! h
  let e : Edge := (0,0)
  let v := V z (fun _ => 1) e
  have hv (i : Face) : 1 - dot (realVec (z i)) v ≤ 0 := h (e,i)
  have he : -v = 0 := by
    apply bound
    intro i
    have eq : dot (realVec (z i)) (-v) = -dot (realVec (z i)) v := by
      simp only [dot,Prod.fst_neg,Prod.snd_neg]
      ring
    rw [eq]
    linarith [hv i]
  have ht := hv 0
  norm_num [neg_eq_zero.mp he,dot] at ht

end OMA.Aux_mo_225012

open OMA.Aux_mo_225012

theorem OMA.solution : type_of% @OMA.S_mo_225012.main := by
  rintro ⟨z,h,hd,hs,hb⟩
  have pos (e : Edge) (i : Face) (m : miss e i) : 0 < S z h (e,i) :=
    sub_pos.mpr (hs e i m.1 m.2.1 m.2.2)
  have eq (e : Edge) (i : Face) (m : ¬ miss e i) (k : H) : S z k (e,i) = 0 := by
    obtain ⟨a,b,c⟩ := plane z k e (hd e)
    by_cases q : i = e.1
    · exact q.symm ▸ a
    by_cases u : i = adj e
    · rw [u,b]
    have w : i = next e := Classical.byContradiction fun v => m ⟨q,u,v⟩
    rw [w,c]
  have sn (p : P) : 0 ≤ S z h p := by
    by_cases m : miss p.1 p.2
    · exact (pos _ _ m).le
    exact (eq _ _ m h).ge
  have hz (p : P) (d : 0 < D z p) : 0 < S z h p := by
    apply pos
    exact Classical.byContradiction fun m => d.ne' (eq _ _ m (fun _ => 1))
  obtain ⟨t,p,a,b,c,d,f⟩ := chooseMin _ _ sn hz (existsD z hb)
  exact finish z h hd pos sn t p a b c d f
