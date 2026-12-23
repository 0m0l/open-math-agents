import OMAStatements.S_mo_306601

namespace OMA.S_mo_306601
open Finset
private lemma mconst {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) : mean (fun _ : α => c) = c := by
  simp [mean,nsmul_eq_mul]
private lemma madd {α : Type*} [Fintype α] (f g : α→ℝ) : mean (fun x => f x+g x)=mean f+mean g := by
  simp [mean,sum_add_distrib,add_div]
private lemma mmul {α : Type*} [Fintype α] (a : ℝ) (f : α→ℝ) : mean (fun x => a*f x)=a*mean f := by
  simp [mean,←mul_sum,mul_div_assoc]
private lemma mmono {α : Type*} [Fintype α] {f g : α→ℝ} (h : ∀ x,f x≤g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
private def row {m : ℕ} (f : (Fin m×Bool)→Bool→ℝ) (r : Bool) (i : Fin m) (b : Bool) : ℝ :=
  f (i,false) b+f (i,true) (xor b r)
private noncomputable def μ {m : ℕ} (f : (Fin m×Bool)→Bool→ℝ) (i : Fin m) : ℝ :=
  (f (i,false) false + f (i,false) true + f (i,true) false + f (i,true) true)/2
private lemma add_draw {m : ℕ} (f : (Fin m×Bool)→Bool→ℝ) (s : Sample m) :
    additive f (draw s) = ∑ i,row f s.1 i (s.2 i) := by
  rw [additive,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by simp [draw,row,add_comm]
private lemma row_pair {m : ℕ} (f : (Fin m×Bool)→Bool→ℝ) (r : Bool) (i : Fin m) (b : Bool) :
    row f r i b+row f r i (!b)=2*μ f i := by cases r <;> cases b <;> simp [row,μ] <;> ring
private def flip {m : ℕ} : Sample m ≃ Sample m where
  toFun s := (s.1,fun i => !(s.2 i))
  invFun s := (s.1,fun i => !(s.2 i))
  left_inv s := by simp
  right_inv s := by simp
private lemma mean_additive {m : ℕ} (f : (Fin m×Bool)→Bool→ℝ) :
    mean (fun s : Sample m => additive f (draw s)) = ∑ i,μ f i := by
  let F := fun s : Sample m => additive f (draw s)
  have hs : ∀ s : Sample m, F s+F (flip s)=2*∑ i,μ f i := by
    intro s; simp only [F,add_draw,flip,Equiv.coe_fn_mk,←sum_add_distrib,row_pair,mul_sum]
  have hflip : mean (fun s => F (flip s))=mean F := by
    rw [mean,Equiv.sum_comp,mean]
  have h : (fun s : Sample m => F s+F (flip s)) = fun _ => 2*∑ i,μ f i := funext hs
  have h' := congrArg mean h
  rw [madd,hflip,mconst] at h'
  change mean F=_
  linarith
private lemma row_mgf {m : ℕ} (f : (Fin m×Bool)→Bool→ℝ) (hf : ∀ i b, f i b∈Set.Icc (0:ℝ) 1)
    (r : Bool) (i : Fin m) (y : ℝ) :
    (∑ b : Bool,Real.exp (y*(row f r i b-μ f i))) ≤ 2*Real.exp (y^2/2) := by
  let d := row f r i true-μ f i
  have pair := row_pair f r i true
  simp only [Bool.not_true] at pair
  have hneg : row f r i false-μ f i = -d := by dsimp [d]; linarith
  have h0 (b : Bool) : 0≤row f r i b ∧ row f r i b≤2 := by
    dsimp [row]
    constructor <;> linarith [(hf (i,false) b).1,(hf (i,false) b).2,(hf (i,true) (xor b r)).1,(hf (i,true) (xor b r)).2]
  have hd : d^2≤1 := by
    have h1 : d≤1 := by dsimp [d]; linarith [(h0 true).2,(h0 false).1]
    have h2 : -1≤d := by dsimp [d]; linarith [(h0 false).2,(h0 true).1]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+d by linarith)]
  have h := Real.cosh_le_exp_half_sq (y*d)
  rw [Real.cosh_eq] at h
  rw [Fintype.sum_bool,hneg,mul_neg]
  change Real.exp (y*d)+Real.exp (-(y*d)) ≤ _
  have h' : (y*d)^2/2≤y^2/2 := by nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg y)]
  linarith [Real.exp_le_exp.mpr h']
private lemma mgf_additive {m : ℕ} (f : (Fin m×Bool)→Bool→ℝ) (hf : ∀ i b, f i b∈Set.Icc (0:ℝ) 1)
    (a : ℝ) :
    mean (fun s : Sample m => Real.exp (a*(additive f (draw s)-mean (fun q : Sample m => additive f (draw q))))) ≤
      Real.exp ((m:ℝ)*a^2/2) := by
  have bound (r : Bool) :
      (∑ z : Fin m→Bool,Real.exp (a*((∑ i,row f r i (z i))-(∑ i,μ f i)))) ≤
        (2*Real.exp (a^2/2))^m := by
    calc _ = ∑ z : Fin m→Bool, ∏ i,Real.exp (a*(row f r i (z i)-μ f i)) := by
               apply sum_congr rfl; intro z _
               rw [←sum_sub_distrib,mul_sum,Real.exp_sum]
         _ = ∏ i,∑ b : Bool,Real.exp (a*(row f r i b-μ f i)) :=
               (Fintype.prod_sum (fun (i : Fin m) (b : Bool) => Real.exp (a*(row f r i b-μ f i)))).symm
         _ ≤ ∏ _i : Fin m,(2*Real.exp (a^2/2)) := prod_le_prod (fun i _ => by positivity) (fun i _ => row_mgf f hf r i a)
         _ = _ := by simp
  rw [mean_additive,mean,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [add_draw,Fintype.card_prod,Fintype.card_bool,Fintype.card_pi,Fintype.card_fin,prod_const,card_univ,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := add_le_add (bound true) (bound false)
  rw [mul_pow,←Real.exp_nat_mul] at h
  rw [show (m:ℝ)*a^2/2 = m*(a^2/2) by ring]
  linarith
private lemma add_tail {m : ℕ} (hm : 0 < m) (f : (Fin m×Bool)→Bool→ℝ) (hf : ∀ i b, f i b∈Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0≤t) : tail (additive f) t ≤ 2*Real.exp (-t^2/(2*m)) := by
  classical
  let Z := fun s : Sample m => additive f (draw s)-mean (fun q : Sample m => additive f (draw q))
  let a := t/m
  have ha : 0≤a := div_nonneg ht (Nat.cast_nonneg _)
  have point (s : Sample m) : Real.exp (a*t)*(if t≤|Z s| then 1 else 0) ≤ Real.exp (a*Z s)+Real.exp ((-a)*Z s) := by
    split_ifs with hz
    · rw [mul_one,le_abs] at *
      rcases hz with hz|hz
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ha)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · have he : a*t≤(-a)*Z s := by nlinarith [mul_le_mul_of_nonneg_left hz ha]
        exact (Real.exp_le_exp.mpr he).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · simp; positivity
  have h := mmono point
  rw [mmul,madd] at h
  have hb := add_le_add (mgf_additive f hf a) (mgf_additive f hf (-a))
  change Real.exp (a*t)*tail (additive f) t ≤ _ at h
  have h2 := h.trans hb
  rw [neg_sq] at h2
  have hdiv : tail (additive f) t ≤ 2*Real.exp ((m:ℝ)*a^2/2)/Real.exp (a*t) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith
  calc _ ≤ _ := hdiv
       _ = _ := by rw [mul_div_assoc,←Real.exp_sub]; congr 2; dsimp [a]; field_simp; ring
end OMA.S_mo_306601

namespace OMA.S_mo_306601
private def signBit (b : Bool) : ℝ := if b then -1 else 1
private def transform {m : ℕ} (a : Bool) (v : Fin m→Bool) : Sample m ≃ Sample m where
  toFun s := (xor s.1 a,fun i => xor (s.2 i) (v i))
  invFun s := (xor s.1 a,fun i => xor (s.2 i) (v i))
  left_inv s := by simp
  right_inv s := by simp
private def Bsign {m : ℕ} (j : Fin m×Bool) (s : Sample m) : ℝ := signBit (draw s j)
private lemma change_sign {m} (a : Bool) (v : Fin m→Bool) (j : Fin m×Bool) (s : Sample m) :
    Bsign j (transform a v s) = Bsign j s * signBit (xor (v j.1) (a && j.2)) := by
  rcases s with ⟨r,u⟩; rcases j with ⟨i,d⟩
  cases a <;> cases d <;> cases r <;> cases hu : u i <;> cases hv : v i <;>
    norm_num [Bsign,transform,draw,signBit,hu,hv]
private lemma sym_zero {α : Type*} [Fintype α] (e : α≃α) (f : α→ℝ) (hf : ∀ x,f (e x) = -f x) : mean f=0 := by
  have hs : mean (fun x => f (e x))=mean f := by rw [mean,Equiv.sum_comp,mean]
  have he : (fun x => f (e x)) = fun x => (-1:ℝ)*f x := by ext x; simp [hf]
  rw [he,mmul] at hs
  linarith
private lemma one_moment {m : ℕ} (j : Fin m×Bool) : mean (Bsign j) = 0 := by
  apply sym_zero (transform false (fun _ => true))
  intro s
  simp [change_sign,signBit]
private lemma two_moment {m : ℕ} (i j : Fin m×Bool) (hij : i≠j) :
    mean (fun s => Bsign i s*Bsign j s)=0 := by
  by_cases h : i.1=j.1
  · have hb : i.2≠j.2 := fun h' => hij (Prod.ext h h')
    apply sym_zero (transform true (fun _ => false))
    intro s
    simp only [change_sign,Bool.true_and,Bool.false_xor]
    cases hi : i.2 <;> cases hj : j.2 <;> simp_all [signBit]
  · apply sym_zero (transform false (fun q => decide (q=i.1)))
    intro s
    simp [change_sign,signBit,Ne.symm h]
private lemma three_moment {m : ℕ} (i j k : Fin m×Bool) :
    mean (fun s => Bsign i s*Bsign j s*Bsign k s)=0 := by
  apply sym_zero (transform false (fun _ => true))
  intro s
  simp [change_sign,signBit]
private lemma one_bit {m : ℕ} (i : Fin m×Bool) (a : Bool) :
    prob (fun s : Sample m => draw s i=a)=1/2 := by
  classical
  have h (s : Sample m) : (if draw s i=a then (1:ℝ) else 0) =
      (1/2)*(1+signBit a*Bsign i s) := by
    unfold Bsign; cases draw s i <;> cases a <;> norm_num [signBit]
  refine Eq.trans ?_ (Eq.trans (congrArg mean (funext h)) ?_)
  · unfold prob
    apply congrArg mean
    funext s
    split_ifs <;> rfl
  · simp only [mmul,madd,mconst,one_moment,mul_zero,add_zero,mul_one]
private lemma two_bits {m : ℕ} (i j : Fin m×Bool) (hij : i≠j) (a b : Bool) :
    prob (fun s : Sample m => draw s i=a ∧ draw s j=b)=1/4 := by
  classical
  have h (s : Sample m) : (if draw s i=a ∧ draw s j=b then (1:ℝ) else 0) =
      (1/4)*(1+signBit a*Bsign i s+signBit b*Bsign j s+
        (signBit a*signBit b)*(Bsign i s*Bsign j s)) := by
    unfold Bsign; cases draw s i <;> cases draw s j <;> cases a <;> cases b <;> norm_num [signBit]
  refine Eq.trans ?_ (Eq.trans (congrArg mean (funext h)) ?_)
  · unfold prob
    apply congrArg mean
    funext s
    split_ifs <;> rfl
  · simp only [mmul,madd,mconst,one_moment,two_moment i j hij,mul_zero,add_zero,mul_one]
private lemma triple {m : ℕ} (i j k : Fin m×Bool) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (a b c : Bool) :
    prob (fun s : Sample m => draw s i=a ∧ draw s j=b ∧ draw s k=c) = 1/8 := by
  classical
  let X := Bsign i
  let Y := Bsign j
  let Z := Bsign k
  let A := signBit a
  let B := signBit b
  let C := signBit c
  have ph (s : Sample m) :
      (if draw s i=a ∧ draw s j=b ∧ draw s k=c then (1:ℝ) else 0) =
      (1/8)*(1 + A*X s + B*Y s + C*Z s + (A*B)*(X s*Y s) + (A*C)*(X s*Z s) +
         (B*C)*(Y s*Z s) + (A*B*C)*(X s*Y s*Z s)) := by
    dsimp [X,Y,Z,A,B,C,Bsign]
    cases draw s i <;> cases draw s j <;> cases draw s k <;> cases a <;> cases b <;> cases c <;> norm_num [signBit]
  refine Eq.trans ?_ (Eq.trans (congrArg mean (funext ph)) ?_)
  · unfold prob
    apply congrArg mean
    funext s
    split_ifs <;> rfl
  · simp only [mmul,madd,mconst,X,Y,Z,one_moment,two_moment i j hij,two_moment i k hik,two_moment j k hjk,
    three_moment,mul_zero,add_zero,mul_one]
end OMA.S_mo_306601

namespace OMA.S_mo_306601
open Finset
private def disc (a b : Bool) : ℝ := if a=b then 0 else 1
private lemma hamming_sum {m : ℕ} (x y : Cube m) :
    (hamming x y : ℝ) = ∑ i : Fin m, (disc (x (i,true)) (y (i,true))+disc (x (i,false)) (y (i,false))) := by
  rw [hamming,Fintype.sum_prod_type]
  simp [disc,Nat.cast_ite]
private lemma distance_lip {m : ℕ} (x y : Cube m) : |distance x-distance y|≤hamming x y := by
  change |(∑ i,disc (x (i,false)) (x (i,true)))-(∑ i,disc (y (i,false)) (y (i,true)))| ≤ _
  rw [←sum_sub_distrib,hamming_sum]
  apply (abs_sum_le_sum_abs _ univ).trans
  apply sum_le_sum
  intro i _
  cases x (i,true) <;> cases x (i,false) <;> cases y (i,true) <;> cases y (i,false) <;> norm_num [disc]
private lemma d_draw {m : ℕ} (s : Sample m) : distance (draw s) = if s.1 then (m:ℝ) else 0 := by
  rcases s with ⟨r,v⟩
  cases r <;> simp [distance,draw]
private lemma d_mean (m : ℕ) : mean (fun s : Sample m => distance (draw s))=(m:ℝ)/2 := by
  rw [mean,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [d_draw,nsmul_eq_mul]
  field_simp
private lemma d_abs {m : ℕ} (s : Sample m) :
    |distance (draw s)-mean (fun q : Sample m => distance (draw q))|=(m:ℝ)/2 := by
  rw [d_draw,d_mean]
  split_ifs
  · rw [show (m:ℝ)-m/2=m/2 by ring,abs_of_nonneg (by positivity)]
  · simp [abs_of_nonneg (show 0≤(m:ℝ)/2 by positivity)]
private lemma d_tail {m : ℕ} (t : ℝ) : tail (distance (m := m)) t = if t≤(m:ℝ)/2 then 1 else 0 := by
  unfold tail prob
  simp only [d_abs]
  split_ifs <;> simp [mconst, *]
private lemma d_opt {m : ℕ} (hm : 0 < m) (C : ℝ) :
    (∀ t : ℝ, 0≤t → tail (distance (m := m)) t ≤ 2*Real.exp (-C*t^2)) ↔ C≤4*Real.log 2/(m:ℝ)^2 := by
  have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have basic (t : ℝ) : 1≤2*Real.exp (-C*t^2) ↔ C*t^2≤Real.log 2 := by
    have hex : 2*Real.exp (-C*t^2) = Real.exp (Real.log 2-C*t^2) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]; congr 2; ring
    rw [hex,Real.one_le_exp_iff,sub_nonneg]
  constructor
  · intro h
    have h' := h ((m:ℝ)/2) (by positivity)
    rw [d_tail,if_pos le_rfl,basic] at h'
    apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
    nlinarith
  · intro h t ht
    rw [d_tail]
    split_ifs with hc
    · apply (basic t).mpr
      by_cases hC : 0≤C
      · have hu := (le_div_iff₀ (sq_pos_of_pos hm')).mp h
        have ht' := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hc) hC
        nlinarith
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (sq_nonneg t)).trans (Real.log_nonneg (by norm_num))
    · positivity
end OMA.S_mo_306601
open OMA.S_mo_306601
theorem OMA.solution : type_of% @OMA.S_mo_306601.main := by
  refine ⟨fun m hm => ⟨one_bit,two_bits,triple,add_tail hm,distance_lip,d_mean m,by rw [d_tail,if_pos le_rfl],d_opt hm⟩,?_⟩
  rw [d_tail]
  norm_num
  have he : 2 < Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have hp := Real.exp_pos 2
  rw [Real.exp_neg]
  exact (mul_inv_lt_iff₀ hp).mpr (by linarith)
