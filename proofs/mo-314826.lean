import OMAStatements.S_mo_314826
namespace OMA.S_mo_314826
open Matrix Finset
private lemma left_prefix {n k : ℕ} {s : Word n} {b : Bool} (hk : 0<k) (hkn : k ≤ n)
    (h : List.replicate k b <+: s.1) : List.replicate (k+1) b <+: (leftWord s).1 := by
  obtain ⟨tail,ht⟩ := h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hu : s.1.take n = b :: (List.replicate l b ++ tail.take (n-(l+1))) := by
    rw [←ht,List.take_append,List.take_of_length_le (by simpa using hkn)]
    simp [List.replicate_succ]
  rw [show (leftWord s).1=reflectLeft (s.1.take n) from rfl,hu]
  simp only [List.replicate_succ,reflectLeft]
  exact ⟨tail.take (n-(l+1)) ++ (List.replicate l b ++ tail.take (n-(l+1))).reverse,by simp [List.append_assoc]⟩

private lemma right_prefix_terminal {n : ℕ} {s : Word n} {b : Bool}
    (h : List.replicate n b <+: s.1) : terminal (leftWord s) := by
  obtain ⟨t,ht⟩ := h
  have hu : s.1.take n=List.replicate n b := by rw [←ht];simp
  have hh : reflectLeft (List.replicate n b)=List.replicate (2*n) b := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.replicate_succ,reflectLeft,List.reverse_replicate,←List.replicate_add]
      rw [show 2*(n+1)= (n+n)+1+1 by omega,List.replicate_succ,List.replicate_succ]
  have he : (leftWord s).1=List.replicate (2*n) b := by change reflectLeft _ = _;rw [hu,hh]
  cases b <;> simp [terminal,he]

private lemma dir_action {n : ℕ} (v : Word n → ℚ) (s : Word n) :
    ((dirMatrix n)*ᵥv) s =
      v s -(if terminal s then 0 else (v (leftWord s)+v (rightWord s))/2) := by
  classical
  by_cases h : terminal s
  · simp [Matrix.mulVec,dotProduct,dirMatrix,Matrix.of_apply,dirichlet,h,ite_mul]
  · simp only [Matrix.mulVec,dotProduct,dirMatrix,Matrix.of_apply,dirichlet,h,if_false,sub_mul,add_div,add_mul,
      div_mul_eq_mul_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,ite_mul,one_mul,zero_mul]
    simp

private lemma maximum {n : ℕ} (hn : 0<n) (v : Word n → ℚ)
    (hv : ∀ s,0≤((dirMatrix n)*ᵥv) s) (w : Word n) : 0≤v w := by
  classical
  obtain ⟨s,_,hmin⟩ := (Finset.univ : Finset (Word n)).exists_min_image v ⟨w,Finset.mem_univ _⟩
  have hm (z : Word n) : v s ≤ v z := hmin z (Finset.mem_univ _)
  by_contra! hneg
  have hs : v s<0 := lt_of_le_of_lt (hm w) hneg
  have notterm {z : Word n} (hz : v z=v s) : ¬terminal z := by
    intro ht
    have h := hv z
    rw [dir_action,if_pos ht,sub_zero,hz] at h
    linarith
  have next {z : Word n} (hz : v z=v s) : v (leftWord z)=v s := by
    have h := hv z
    rw [dir_action,if_neg (notterm hz),hz] at h
    linarith [hm (leftWord z),hm (rightWord z)]
  have hnon : s.1 ≠ [] := by intro h;have he:=s.2;rw [h] at he;simp at he;omega
  obtain ⟨b,t,he⟩ := List.exists_cons_of_ne_nil hnon
  have grow (k : ℕ) (hk : 0<k) (hkn : k≤n) :
      ∃ z : Word n, v z=v s ∧ List.replicate k b <+: z.1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk' : k=0
      · subst k;exact ⟨s,rfl,t,by simpa using he.symm⟩
      · obtain ⟨z,hz,hp⟩ := ih (by omega) (by omega)
        exact ⟨leftWord z,next hz,left_prefix (by omega) (by omega) hp⟩
  obtain ⟨z,hz,hp⟩ := grow n hn le_rfl
  exact notterm (next hz) (right_prefix_terminal hp)

private lemma dir_unit (n : ℕ) (hn : 0<n) :
    IsUnit (dirMatrix n).det := by
  let D : Matrix (Word n) (Word n) ℚ := dirMatrix n
  apply (Matrix.isUnit_iff_isUnit_det _).1
  apply Matrix.mulVec_injective_iff_isUnit.1
  intro a b hab
  have hab' : D*ᵥ(a-b)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
  have hba' : D*ᵥ(b-a)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
  ext s
  exact le_antisymm (sub_nonneg.mp (maximum hn (b-a) (by rw [show (dirMatrix n)=D from rfl,hba'];simp) s))
    (sub_nonneg.mp (maximum hn (a-b) (by rw [show (dirMatrix n)=D from rfl,hab'];simp) s))

private lemma inv_pos (n : ℕ) (hn : 0<n) (s t : Word n) :
    0≤greenMatrix n s t := by
  let D : Matrix (Word n) (Word n) ℚ := dirMatrix n
  let v := D⁻¹ *ᵥ (Pi.single t (1:ℚ))
  have he : D*ᵥ v = Pi.single t (1:ℚ) := by
    dsimp [v];rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv D (dir_unit n hn),Matrix.one_mulVec]
  have h := maximum hn v (by change ∀s,0≤(D*ᵥv) s;rw [he];intro z;by_cases h:t=z <;> simp_all) s
  simpa [v,Matrix.mulVec_single_one,D,greenMatrix] using h

end OMA.S_mo_314826
namespace OMA.S_mo_314826
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma eval_append (A B : Matrix ι ι ℂ) (u v : List Bool) :
    evalWord A B (u++v)=evalWord A B u * evalWord A B v := by simp [evalWord]
private lemma eval_rev (A B : Matrix ι ι ℂ) (ha : Aᴴ=A) (hb : Bᴴ=B) (u : List Bool) :
    evalWord A B u.reverse = (evalWord A B u)ᴴ := by
  induction u with
  | nil => simp [evalWord]
  | cons b u ih =>
    cases b <;> simp [List.reverse_cons,evalWord,ha,hb] at ih ⊢ <;> rw [ih]

private lemma trace_reflect (A B : Matrix ι ι ℂ) (ha : Aᴴ=A) (hb : Bᴴ=B) (u : List Bool) :
    (evalWord A B (reflectLeft u)).trace = (evalWord A B u * (evalWord A B u)ᴴ).trace := by
  cases u with
  | nil => simp [reflectLeft,evalWord]
  | cons b u =>
    have h : reflectLeft (b::u) = [b] ++ ((b::u)++u.reverse) := rfl
    rw [h,eval_append,Matrix.trace_mul_comm,←eval_append]
    have hl : (b::u)++u.reverse++[b] = (b::u)++(b::u).reverse := by simp
    rw [hl,eval_append,eval_rev A B ha hb]

omit [DecidableEq ι] in
private lemma trace_gap (P Q : Matrix ι ι ℂ) :
    frobSq (P-Qᴴ) = (P*Pᴴ).trace.re + (Qᴴ*Q).trace.re - 2*(P*Q).trace.re := by
  have h : (Qᴴ*Pᴴ).trace.re=(P*Q).trace.re := by
    rw [←Matrix.conjTranspose_mul,Matrix.trace_conjTranspose];rfl
  simp only [frobSq,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith

private noncomputable def trWord (A B : Matrix ι ι ℂ) (u : List Bool) : ℝ := (evalWord A B u).trace.re
private noncomputable def gap (A B : Matrix ι ι ℂ) {n : ℕ} (s : Word n) : ℝ :=
  frobSq (evalWord A B (s.1.take n) - (evalWord A B (s.1.drop n))ᴴ)

private lemma tr_step (A B : Matrix ι ι ℂ) (ha : Aᴴ=A) (hb : Bᴴ=B) {n : ℕ} (s : Word n) :
    trWord A B (leftWord s).1 + trWord A B (rightWord s).1 -
        2*trWord A B s.1 = gap A B s := by
  change (evalWord A B (reflectLeft (s.1.take n))).trace.re +
      (evalWord A B ((s.1.drop n).reverse++s.1.drop n)).trace.re -
      2*(evalWord A B s.1).trace.re = _
  rw [trace_reflect A B ha hb,eval_append,eval_rev A B ha hb]
  have hx := eval_append A B (s.1.take n) (s.1.drop n)
  rw [List.take_append_drop] at hx
  rw [hx,gap,trace_gap]

private lemma count_reflect (b : Bool) (u : List Bool) :
    (reflectLeft u).count b=2*u.count b := by
  cases u with
  | nil => simp [reflectLeft]
  | cons a u =>
    by_cases h:a=b <;> simp [reflectLeft,h] <;> omega

private lemma count_step {n : ℕ} (b : Bool) (s : Word n) :
    (leftWord s).1.count b + (rightWord s).1.count b = 2*s.1.count b := by
  have h := congrArg (List.count b) (List.take_append_drop n s.1)
  simp only [List.count_append] at h
  change (reflectLeft _).count b + ((s.1.drop n).reverse ++ s.1.drop n).count b = _
  rw [count_reflect,List.count_append,List.count_reverse]
  omega

private noncomputable def score {n : ℕ} (A B : Matrix ι ι ℂ) (s : Word n) : ℝ :=
    ((s.1.count false:ℝ)*(A^(2*n)).trace.re + (s.1.count true:ℝ)*(B^(2*n)).trace.re)/(2*n)-trWord A B s.1

private lemma score_terminal {n : ℕ} (hn : 0<n) (A B : Matrix ι ι ℂ) {s : Word n} (ht : terminal s) :
    score A B s=0 := by
  have hd : (2*(n:ℝ))≠0 := by positivity
  rcases ht with h|h <;> simp [score,h,trWord,evalWord,List.count_replicate,List.map_replicate,List.prod_replicate] <;> field_simp <;> ring

private lemma score_step {n : ℕ} (A B : Matrix ι ι ℂ) (ha : Aᴴ=A) (hb : Bᴴ=B) (s : Word n) :
    score A B s-(score A B (leftWord s)+score A B (rightWord s))/2=gap A B s/2 := by
  have h0 : ((leftWord s).1.count false:ℝ)+(rightWord s).1.count false=2*(s.1.count false:ℝ) := by exact_mod_cast count_step false s
  have h1 : ((leftWord s).1.count true:ℝ)+(rightWord s).1.count true=2*(s.1.count true:ℝ) := by exact_mod_cast count_step true s
  have ht := tr_step A B ha hb s
  unfold score
  linear_combination (ht/2) - (h0 * (A^(2*n)).trace.re + h1 * (B^(2*n)).trace.re)/(2*(2*(n:ℝ)))

end OMA.S_mo_314826
namespace OMA.S_mo_314826
open Matrix Finset

private lemma dilate_herm {m k : ℕ} (A : Rect m k) : (dilate A)ᴴ=dilate A := by
  simp [dilate,Matrix.fromBlocks_conjTranspose]

private lemma block_pow {m k : ℕ} (A : Rect m m) (B : Rect k k) (p : ℕ) :
    (Matrix.fromBlocks A (0 : Rect m k) (0 : Rect k m) B)^p=Matrix.fromBlocks (A^p) 0 0 (B^p) := by
  induction p with
  | zero => simp [Matrix.fromBlocks_one]
  | succ p ih => simp [pow_succ,ih,Matrix.fromBlocks_multiply]

private lemma trace_switch {m k : ℕ} (A : Rect m k) (B : Rect k m) {p : ℕ} (hp : 0<p) :
    ((A*B)^p).trace=((B*A)^p).trace := by
  have move (j : ℕ) : (A*B)^j*A=A*(B*A)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = (A*B)^j*A*(B*A) := by simp [pow_succ,Matrix.mul_assoc]
        _ = _ := by rw [ih,pow_succ,Matrix.mul_assoc]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  calc
    _ = (((A*B)^j*A)*B).trace := by rw [pow_succ,Matrix.mul_assoc]
    _ = ((A*(B*A)^j)*B).trace := by rw [move]
    _ = (B*(A*(B*A)^j)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [←Matrix.mul_assoc,pow_succ']

private lemma trace_dilate {m k : ℕ} (A B : Rect m k) {n : ℕ} (hn : 0<n) :
    (((dilate A*dilate B)^n).trace).re = 2*(((A*Bᴴ)^n).trace).re := by
  have he : dilate A*dilate B=Matrix.fromBlocks (A*Bᴴ) 0 0 (Aᴴ*B) := by simp [dilate,Matrix.fromBlocks_multiply]
  have ht (C : Rect m m) (D : Rect k k) : (Matrix.fromBlocks C (0:Rect m k) 0 D).trace=C.trace+D.trace := by
    simp [Matrix.trace,Fintype.sum_sum_type,Matrix.diag]
  have hh : ((Aᴴ*B)^n).trace.re=((A*Bᴴ)^n).trace.re := by
    rw [trace_switch _ _ hn,show B*Aᴴ=(A*Bᴴ)ᴴ by simp,←Matrix.conjTranspose_pow,Matrix.trace_conjTranspose]
    rfl
  rw [he,block_pow,ht,Complex.add_re,hh];ring

private lemma alt_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (n : ℕ) :
    evalWord A B (alternating n).1=(A*B)^n := by
  induction n with
  | zero => simp [alternating,evalWord]
  | succ n ih =>
    change evalWord A B ([false,true] ++ (alternating n).1)=_
    rw [eval_append,ih,pow_succ']
    simp [evalWord]

private lemma alt_count (n : ℕ) (b : Bool) : (alternating n).1.count b=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ([false,true] ++ (alternating n).1).count b=_
    cases b <;> simp [ih]

private lemma alt_score {m k : ℕ} {n : ℕ} (hn : 0<n) (A B : Rect m k) :
    score (dilate A) (dilate B) (alternating n) =
      ((A*Aᴴ)^n).trace.re+((B*Bᴴ)^n).trace.re-2*((A*Bᴴ)^n).trace.re := by
  have ha := trace_dilate A A hn
  have hb := trace_dilate B B hn
  simp only [←sq,←pow_mul] at ha hb
  rw [score,alt_count,alt_count,trWord,alt_eval,trace_dilate A B hn,ha,hb]
  have hp : (n:ℝ)≠0 := by positivity
  field_simp

end OMA.S_mo_314826
namespace OMA.S_mo_314826
open Matrix Finset
private lemma real_action {n : ℕ} (v : Word n → ℝ) (s : Word n) :
    (((dirMatrix n).map (Rat.castHom ℝ))*ᵥv) s =
      v s -(if terminal s then 0 else (v (leftWord s)+v (rightWord s))/2) := by
  classical
  have entry (t : Word n) : ((dirMatrix n s t : ℚ):ℝ) =
      (if s=t then 1 else 0) - (if terminal s then 0 else
        ((if leftWord s=t then 1 else 0)+(if rightWord s=t then 1 else 0))/2) := by
    simp only [dirMatrix,Matrix.of_apply,dirichlet]
    split_ifs <;> norm_num
  change (∑ t : Word n,((dirMatrix n s t : ℚ):ℝ)*v t)=_
  simp only [entry]
  by_cases h : terminal s
  · simp [h,ite_mul]
  · simp only [h,if_false,sub_mul,add_div,add_mul,div_mul_eq_mul_div,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,ite_mul,one_mul,zero_mul]
    simp

private lemma expansion {n : ℕ} (hn : 0<n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ha : Aᴴ=A) (hb : Bᴴ=B) :
    score A B (alternating n)= ∑ s : Word n,(weight n s : ℝ)*gap A B s := by
  let G := (greenMatrix n).map (Rat.castHom ℝ)
  let D := (dirMatrix n).map (Rat.castHom ℝ)
  have hg : G*D=1 := by
    have h : greenMatrix n * dirMatrix n=1 := Matrix.nonsing_inv_mul _ (dir_unit n hn)
    change (greenMatrix n).map (Rat.castHom ℝ) * (dirMatrix n).map (Rat.castHom ℝ)=1
    rw [←Matrix.map_mul (f := Rat.castHom ℝ),h,Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  have hv : G*ᵥ(D*ᵥ(score A B))=score A B := by rw [Matrix.mulVec_mulVec,hg,Matrix.one_mulVec]
  rw [←congrFun hv (alternating n)]
  apply Finset.sum_congr rfl
  intro s _
  change (greenMatrix n (alternating n) s:ℝ) * (D*ᵥ(score A B)) s = _
  rw [show (D*ᵥ(score A B)) s = _ from real_action (score A B) s]
  by_cases ht : terminal s
  · simp [weight,ht,score_terminal hn A B ht]
  · rw [if_neg ht,score_step A B ha hb,weight,if_neg ht]
    push_cast
    ring

private lemma frob_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : 0≤frobSq M := by
  simp only [frobSq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ (M i j * (starRingEnd ℂ) (M i j)).re
  rw [Complex.mul_conj]
  exact Complex.normSq_nonneg _

private lemma solution (n : ℕ) (hn : 0<n) : (∀ s : Word n, 0≤weight n s) ∧
    ∀ (m k : ℕ) (A B : Rect m k),
      ((A*Aᴴ)^n).trace.re + ((B*Bᴴ)^n).trace.re - 2*((A*Bᴴ)^n).trace.re =
        ∑ s : Word n, (weight n s:ℝ) * frobSq
          (evalWord (dilate A) (dilate B) (s.1.take n) - (evalWord (dilate A) (dilate B) (s.1.drop n))ᴴ) ∧
      2*((A*Bᴴ)^n).trace.re ≤ ((A*Aᴴ)^n).trace.re + ((B*Bᴴ)^n).trace.re := by
  have hw (s : Word n) : 0≤weight n s := by
    unfold weight
    split_ifs
    · rfl
    · exact div_nonneg (inv_pos n hn _ _) (by norm_num)
  refine ⟨hw,?_⟩
  intro m k A B
  have h := expansion hn (dilate A) (dilate B) (dilate_herm _) (dilate_herm _)
  rw [alt_score hn] at h
  refine ⟨h,sub_nonneg.mp (h.trans_ge ?_)⟩
  exact Finset.sum_nonneg (fun s _ => mul_nonneg (by exact_mod_cast hw s) (frob_nonneg _))

end OMA.S_mo_314826
theorem OMA.solution : type_of% @OMA.S_mo_314826.main := OMA.S_mo_314826.solution
