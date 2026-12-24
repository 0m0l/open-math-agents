import OMAReductions.R_oeis_a052281_R1
open Finset
private noncomputable abbrev PX:PowerSeries ℤ:=PowerSeries.X
private noncomputable abbrev PC:=@PowerSeries.coeff ℤ _
private abbrev rn (n:ℕ):=range (n+1)
private abbrev R2 (n:ℕ):=rn n×ˢrn n
private abbrev R3 (n:ℕ):=rn n×ˢR2 n
private abbrev R4 (n:ℕ):=rn n×ˢR3 n
private lemma su {α:Type*} {s t:Set α} (h:Disjoint s t) (hs:s.Finite) (ht:t.Finite):(s∪t).ncard=s.ncard+t.ncard:=Set.ncard_union_eq h hs ht
private lemma mf {α:Type*} {p:α→Prop} [DecidablePred p] {s:Finset α} {a:α}:a∈s.filter p↔a∈s∧p a:=Finset.mem_filter
private lemma mp {α β:Type*} {s:Finset α} {t:Finset β} {a:α×β}:a∈s×ˢt↔a.1∈s∧a.2∈t:=Finset.mem_product
private lemma mr {n m:ℕ}:m∈range n↔m<n:=Finset.mem_range
private lemma mo {α:Type*} {p:α→Prop} {a:α}:(a∈{x|p x})=p a:=Set.mem_ofPred_eq
private lemma mc {α:Type*} {s:Finset α} {a:α}:a∈(s:Set α)↔a∈s:=Finset.mem_coe
private lemma mi {α β:Type*} (f:α→β) (s:Set α) (b:β):b∈f '' s↔∃ a∈s,f a=b:=Set.mem_image f s b
private def G (w k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if w ∣ n then (Nat.choose (n / w+k) k : ℤ) else 0)
private lemma choose_two_mul (n : ℕ) : 2*Nat.choose (n+1) 2=(n+1)*n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.mul_add,ih]
    ring
private lemma choose_three_mul (n : ℕ) : 6*Nat.choose (n+2) 3=(n+2)*(n+1)*n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.mul_add,ih]
    have h2:=choose_two_mul (n+1)
    linarith [h2]
private lemma sum_range_choose_add (m k : ℕ) :
    ∑ i ∈ range m,Nat.choose (i+k) k=Nat.choose (m+k) (k+1):=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,show m+1+k=(m+k)+1 by omega,Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega
private lemma sum_range_mul_sub (m : ℕ) :
    ∑ v ∈ range m,(v+1)*(m - v)=Nat.choose (m+2) 3:=by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ v ∈ range (m+1),(v+1)*(m+1 - v) =
        (∑ v ∈ range m,(v+1)*(m - v))+(∑ v ∈ range m,(v+1)+(m+1)):=by
      rw [sum_range_succ]
      have hs : ∑ v ∈ range m,(v+1)*(m+1 - v) =
          ∑ v ∈ range m,((v+1)*(m - v)+(v+1)):=by
        apply sum_congr rfl
        intro v hv
        rw [mem_range] at hv
        rw [show m+1 - v=(m - v)+1 by omega,mul_add,mul_one]
      rw [hs,sum_add_distrib,show m+1 - m=1 by omega,mul_one]
      omega
    rw [hsplit,ih]
    have h1 : ∑ v ∈ range m,(v+1)+(m+1)=Nat.choose (m+2) 2:=by
      have h1a : ∑ v ∈ range m,(v+1)+(m+1)=∑ v ∈ range (m+1),Nat.choose (v+1) 1:=by
        rw [sum_range_succ]
        simp [Nat.choose_one_right]
      rw [h1a,sum_range_choose_add]
    rw [h1,show m+1+2=(m+2)+1 by omega,Nat.choose_succ_succ (m+2) 2]
    exact Nat.add_comm _ _
private lemma G_zero_mul (w : ℕ) (hw : 0 < w) :
    G w 0*(1 - PX ^ w)=1:=by
  ext n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow']
  simp only [G,PowerSeries.coeff_mk,Nat.choose_zero_right,Nat.cast_one,PowerSeries.coeff_one]
  rcases Nat.lt_or_ge n w with hlt | hle
  · have hnw : ¬ w ≤ n:=by omega
    simp only [hnw,↓reduceIte,sub_zero]
    by_cases hn0 : n=0
    · subst hn0;simp
    · have hnd : ¬ w ∣ n:=Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hlt
      simp [hnd,hn0]
  · simp only [hle,↓reduceIte]
    have hn0 : n ≠ 0:=by omega
    simp only [hn0,↓reduceIte]
    by_cases hd : w ∣ n
    · have hd' : w ∣ n - w:=Nat.dvd_sub hd (dvd_refl w)
      simp [hd,hd']
    · have hd' : ¬ w ∣ n - w:=by
        intro h
        exact hd (by simpa [Nat.sub_add_cancel hle] using Nat.dvd_add h (dvd_refl w))
      simp [hd,hd']
private lemma G_succ (w k : ℕ) (hw : 0 < w) :
    G w (k+1)=G w k*G w 0:=by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PC i (G w k)*PC j (G w 0))]
  simp only [G,PowerSeries.coeff_mk,Nat.choose_zero_right,Nat.cast_one]
  by_cases hd : w ∣ n
  · rw [if_pos hd]
    obtain ⟨m,rfl⟩:=hd
    have hcongr : ∑ x ∈ range (w*m+1),
        (if w ∣ x then (Nat.choose (x / w+k) k : ℤ) else 0)*(if w ∣ w*m - x then 1 else 0) =
        ∑ x ∈ range (w*m+1),if w ∣ x then (Nat.choose (x / w+k) k : ℤ) else 0:=by
      apply sum_congr rfl
      intro x hx
      rw [mem_range] at hx
      by_cases hdx : w ∣ x
      · have hdm : w ∣ w*m - x:=Nat.dvd_sub (dvd_mul_right w m) hdx
        simp [hdx,hdm]
      · simp [hdx]
    rw [hcongr]
    have hsum : ∑ x ∈ range (w*m+1),(if w ∣ x then (Nat.choose (x / w+k) k : ℤ) else 0) =
        ∑ i ∈ range (m+1),(Nat.choose (i+k) k : ℤ):=by
      rw [← sum_filter]
      have hbij : (range (w*m+1)).filter (w ∣ ·)=(range (m+1)).image (w*·):=by
        ext x
        simp only [mem_filter,mem_range,mem_image]
        constructor
        · rintro ⟨hx,⟨i,rfl⟩⟩
          exact ⟨i,by nlinarith,rfl⟩
        · rintro ⟨i,hi,rfl⟩
          exact ⟨by nlinarith,dvd_mul_right w i⟩
      rw [hbij,sum_image]
      · apply sum_congr rfl
        intro i _
        rw [Nat.mul_div_cancel_left i hw]
      · intro a _ b _ hab
        exact Nat.mul_left_cancel hw hab
    rw [hsum,Nat.mul_div_cancel_left m hw,show m+(k+1)=m+1+k by omega]
    exact_mod_cast (sum_range_choose_add (m+1) k).symm
  · rw [if_neg hd]
    symm
    apply sum_eq_zero
    intro x hx
    rw [mem_range] at hx
    by_cases hdx : w ∣ x
    · have hnd : ¬ w ∣ n - x:=by
        intro h
        exact hd (by simpa [Nat.sub_add_cancel (by omega : x ≤ n)] using Nat.dvd_add h hdx)
      simp [hdx,hnd]
    · simp [hdx]
private lemma G_mul_pow (w k : ℕ) (hw : 0 < w) :
    G w k*(1 - PX ^ w) ^ (k+1)=1:=by
  induction k with
  | zero => simpa using G_zero_mul w hw
  | succ k ih =>
    rw [G_succ w k hw,pow_succ]
    calc (G w k*G w 0)*((1 - PX ^ w) ^ (k+1)*(1 - PX ^ w))
       =(G w k*(1 - PX ^ w) ^ (k+1))*(G w 0*(1 - PX ^ w)):=by ring
      _=1*1:=by rw [ih,G_zero_mul w hw]
      _=1:=one_mul 1
private lemma coeff_X_pow_mul (s : ℕ) (P : PowerSeries ℤ) (n : ℕ) :
    PC n (PX ^ s*P)=if s ≤ n then PC (n - s) P else 0:=by
  rw [mul_comm,PowerSeries.coeff_mul_X_pow']
private lemma coeff_G_mul (w k : ℕ) (hw : 0 < w) (P : PowerSeries ℤ) (n : ℕ) :
    PC n (G w k*P) =
      ∑ a ∈ range (n / w+1),(Nat.choose (a+k) k : ℤ)*PC (n - w*a) P:=by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PC i (G w k)*PC j P)]
  simp only [G,PowerSeries.coeff_mk]
  have h1 : ∑ x ∈ range (n+1),
      (if w ∣ x then (Nat.choose (x / w+k) k : ℤ) else 0)*PC (n - x) P =
      ∑ x ∈ (range (n+1)).filter (w ∣ ·),
        (Nat.choose (x / w+k) k : ℤ)*PC (n - x) P:=by
    simp only [ite_mul,zero_mul]
    rw [← sum_filter]
  have hbij : (range (n+1)).filter (w ∣ ·)=(range (n / w+1)).image (w*·):=by
    ext x
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hx,⟨a,rfl⟩⟩
      refine ⟨a,?_,rfl⟩
      rw [Nat.lt_succ_iff]
      exact (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm];omega)
    · rintro ⟨a,ha,rfl⟩
      refine ⟨?_,dvd_mul_right w a⟩
      have ha' : a ≤ n / w:=Nat.lt_succ_iff.mp ha
      have:=Nat.mul_le_mul_left w ha'
      have:=Nat.mul_div_le n w
      omega
  rw [h1,hbij,sum_image]
  · apply sum_congr rfl
    intro a _
    rw [Nat.mul_div_cancel_left a hw]
  · intro a _ b _ hab
    exact Nat.mul_left_cancel hw hab
private abbrev Mat:=Fin 4→Fin 4→ℕ
private def Mx (x : Fin 6→ℕ) : Mat :=
  ![![0,x 0,x 1,x 2],
    ![x 0,x 1+x 2 - (x 3+x 4),x 3,x 4],
    ![x 1,x 3,x 0+x 2 - (x 3+x 5),x 5],
    ![x 2,x 4,x 5,x 0+x 1 - (x 4+x 5)]]
private def Admissible (x : Fin 6→ℕ) : Prop :=
  x 3+x 4 ≤ x 1+x 2∧x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
  ∀ s t : Equiv.Perm (Fin 4),
    ¬ OMA.S_oeis_a052281.flat (fun i j => Mx x (s i) (t j)) < OMA.S_oeis_a052281.flat (Mx x)
private lemma flat_literal (A : Mat) :
    OMA.S_oeis_a052281.flat A =
      [A 0 0,A 0 1,A 0 2,A 0 3,
       A 1 0,A 1 1,A 1 2,A 1 3,
       A 2 0,A 2 1,A 2 2,A 2 3,
       A 3 0,A 3 1,A 3 2,A 3 3]:=rfl
private def perm4 (f g : Fin 4→Fin 4) (hl : ∀ i,g (f i)=i) (hr : ∀ i,f (g i)=i) :
    Equiv.Perm (Fin 4):=⟨f,g,hl,hr⟩
private lemma fin4_cases (a : Fin 4) : a=0∨a=1∨a=2∨a=3:=by
  fin_cases a <;> simp
private lemma not_lt_at_00 {A B : Mat} (h : B 0 0 < A 0 0) :
    ¬ OMA.S_oeis_a052281.flat A < OMA.S_oeis_a052281.flat B:=by
  rw [flat_literal,flat_literal,List.cons_lt_cons_iff]
  omega
private lemma flat_lt_00 {A B : Mat} (h : OMA.S_oeis_a052281.flat A < OMA.S_oeis_a052281.flat B) :
    A 0 0 ≤ B 0 0:=by
  by_contra! hgt
  exact not_lt_at_00 hgt h
private lemma lex_row0_cond {A B : Mat} (h0 : A 0 0=B 0 0)
    (h : OMA.S_oeis_a052281.flat A < OMA.S_oeis_a052281.flat B) :
    A 0 1 ≤ B 0 1∧(A 0 1=B 0 1→A 0 2 ≤ B 0 2) ∧
    (A 0 1=B 0 1→A 0 2=B 0 2→A 0 3 ≤ B 0 3):=by
  rw [flat_literal,flat_literal] at h
  simp only [h0,List.cons_lt_cons_self,List.cons_lt_cons_iff] at h
  rcases h with h1 | ⟨h1,h2 | ⟨h2,h3 | ⟨h3,_⟩⟩⟩ <;>
    refine ⟨by omega,fun _ => by omega,fun _ _ => by omega⟩
private lemma lex_row01_cond {A B : Mat} (h0 : A 0 0=B 0 0) (h1 : A 0 1=B 0 1)
    (h2 : A 0 2=B 0 2) (h3 : A 0 3=B 0 3)
    (h : OMA.S_oeis_a052281.flat A < OMA.S_oeis_a052281.flat B) :
    A 1 0 ≤ B 1 0∧(A 1 0=B 1 0→A 1 1 ≤ B 1 1) ∧
    (A 1 0=B 1 0→A 1 1=B 1 1→A 1 2 ≤ B 1 2) ∧
    (A 1 0=B 1 0→A 1 1=B 1 1→A 1 2=B 1 2→A 1 3 ≤ B 1 3):=by
  rw [flat_literal,flat_literal] at h
  simp only [h0,h1,h2,h3,List.cons_lt_cons_self,List.cons_lt_cons_iff] at h
  rcases h with a | ⟨a,b | ⟨b,c | ⟨c,d | ⟨d,_⟩⟩⟩⟩ <;>
    refine ⟨by omega,fun _ => by omega,fun _ _ => by omega,fun _ _ _ => by omega⟩
private lemma lex_row01_disj {A B : Mat} (h0 : A 0 0=B 0 0) (h1 : A 0 1=B 0 1)
    (h2 : A 0 2=B 0 2) (h3 : A 0 3=B 0 3)
    (h : OMA.S_oeis_a052281.flat A < OMA.S_oeis_a052281.flat B) :
    A 1 0 < B 1 0 ∨
    (A 1 0=B 1 0∧A 1 1 < B 1 1) ∨
    (A 1 0=B 1 0∧A 1 1=B 1 1∧A 1 2 < B 1 2) ∨
    (A 1 0=B 1 0∧A 1 1=B 1 1∧A 1 2=B 1 2∧A 1 3 ≤ B 1 3):=by
  rw [flat_literal,flat_literal] at h
  simp only [h0,h1,h2,h3,List.cons_lt_cons_self,List.cons_lt_cons_iff] at h
  rcases h with a | ⟨a,b | ⟨b,c | ⟨c,d | ⟨d,_⟩⟩⟩⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl ⟨a,b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,c⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,c,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,c,by omega⟩))
private lemma lex_row012_cond {A B : Mat}
    (h00 : A 0 0=B 0 0) (h01 : A 0 1=B 0 1) (h02 : A 0 2=B 0 2) (h03 : A 0 3=B 0 3)
    (h10 : A 1 0=B 1 0) (h11 : A 1 1=B 1 1) (h12 : A 1 2=B 1 2) (h13 : A 1 3=B 1 3)
    (h : OMA.S_oeis_a052281.flat A < OMA.S_oeis_a052281.flat B) :
    A 2 0 ≤ B 2 0∧(A 2 0=B 2 0→A 2 1 ≤ B 2 1) ∧
    (A 2 0=B 2 0→A 2 1=B 2 1→A 2 2 ≤ B 2 2) ∧
    (A 2 0=B 2 0→A 2 1=B 2 1→A 2 2=B 2 2→A 2 3 ≤ B 2 3):=by
  rw [flat_literal,flat_literal] at h
  simp only [h00,h01,h02,h03,h10,h11,h12,h13,List.cons_lt_cons_self,List.cons_lt_cons_iff] at h
  rcases h with a | ⟨a,b | ⟨b,c | ⟨c,d | ⟨d,_⟩⟩⟩⟩ <;>
    refine ⟨by omega,fun _ => by omega,fun _ _ => by omega,fun _ _ _ => by omega⟩
private lemma flat_eq_false {A B : Mat} (h : ∀ i j,A i j=B i j)
    (hlt : OMA.S_oeis_a052281.flat A < OMA.S_oeis_a052281.flat B) : False:=by
  have heq : A=B:=funext fun i => funext fun j => h i j
  rw [heq] at hlt
  exact lt_irrefl _ hlt
private lemma adm_x0_le_x1 {x : Fin 6→ℕ} (h : Admissible x) : x 0 ≤ x 1:=by
  have hlex:=h.2.2.2 (Equiv.refl _) (perm4 ![0,2,1,3] ![0,2,1,3] (by decide) (by decide))
  rw [flat_literal,flat_literal] at hlex
  simp only [Equiv.refl_apply,perm4,Equiv.coe_fn_mk,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Mx] at hlex
  simp only [List.cons_lt_cons_self,List.cons_lt_cons_iff] at hlex
  by_contra! hgt
  exact hlex (Or.inl hgt)
private lemma adm_x1_le_x2 {x : Fin 6→ℕ} (h : Admissible x) : x 1 ≤ x 2:=by
  have hlex:=h.2.2.2 (Equiv.refl _) (perm4 ![0,1,3,2] ![0,1,3,2] (by decide) (by decide))
  rw [flat_literal,flat_literal] at hlex
  simp only [Equiv.refl_apply,perm4,Equiv.coe_fn_mk,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Mx] at hlex
  simp only [List.cons_lt_cons_self,List.cons_lt_cons_iff] at hlex
  by_contra! hgt
  exact hlex (Or.inl hgt)
private lemma perm_fin4_ne {p : Equiv.Perm (Fin 4)} :
    p 1 ≠ p 0∧p 2 ≠ p 0∧p 2 ≠ p 1∧p 3 ≠ p 0∧p 3 ≠ p 1∧p 3 ≠ p 2 :=
  ⟨p.injective.ne (by decide),p.injective.ne (by decide),p.injective.ne (by decide),
   p.injective.ne (by decide),p.injective.ne (by decide),p.injective.ne (by decide)⟩
private def M (x : Fin 6→ℕ) : Fin 4→Fin 4→ℕ
  | 0,0 => 0
  | 0,1 => x 0
  | 0,2 => x 1
  | 0,3 => x 2
  | 1,0 => x 0
  | 1,1 => x 1+x 2 - (x 3+x 4)
  | 1,2 => x 3
  | 1,3 => x 4
  | 2,0 => x 1
  | 2,1 => x 3
  | 2,2 => x 0+x 2 - (x 3+x 5)
  | 2,3 => x 5
  | 3,0 => x 2
  | 3,1 => x 4
  | 3,2 => x 5
  | 3,3 => x 0+x 1 - (x 4+x 5)
private lemma Mx_eq_M (x : Fin 6→ℕ) : Mx x=M x:=by
  funext i j;fin_cases i <;> fin_cases j <;> rfl
private lemma R1_adm {x : Fin 6→ℕ} (h0 : x 0=0) (h1 : x 1=0) (h2 : x 2=0)
    (hd1 : x 3+x 4 ≤ x 1+x 2) (hd2 : x 3+x 5 ≤ x 0+x 2) (hd3 : x 4+x 5 ≤ x 0+x 1) :
    Admissible x:=by
  have hx3 : x 3=0:=by omega
  have hx4 : x 4=0:=by omega
  have hx5 : x 5=0:=by omega
  refine ⟨hd1,hd2,hd3,fun s t hlt => ?_⟩
  have hM : ∀ i j,Mx x i j=0:=by
    intro i j;fin_cases i <;> fin_cases j <;> simp [Mx,h0,h1,h2,hx3,hx4,hx5]
  rw [flat_literal,flat_literal] at hlt
  simp only [hM] at hlt
  exact lt_irrefl _ hlt
private lemma fin4_sum3_unique (u a b c d : Fin 4)
    (hab : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (ha : u.val+a.val ≠ 3) (hb : u.val+b.val ≠ 3) (hc : u.val+c.val ≠ 3) :
    u.val+d.val=3:=by
  have h1 : a.val ≠ b.val:=Fin.val_injective.ne hab.symm
  have h2 : a.val ≠ c.val:=Fin.val_injective.ne hca.symm
  have h3 : b.val ≠ c.val:=Fin.val_injective.ne hcb.symm
  have h4 : a.val ≠ d.val:=Fin.val_injective.ne hda.symm
  have h5 : b.val ≠ d.val:=Fin.val_injective.ne hdb.symm
  have h6 : c.val ≠ d.val:=Fin.val_injective.ne hdc.symm
  omega
private lemma R2_adm {x : Fin 6→ℕ} (h0 : x 0=0) (h1 : x 1=0) (h2 : 0 < x 2)
    (hx3 : x 3=x 2) (hx4 : x 4=0) (hx5 : x 5=0) :
    Admissible x:=by
  refine ⟨by omega,by omega,by omega,fun s t hlt => ?_⟩
  rw [Mx_eq_M] at hlt
  let M2 : Fin 4→Fin 4→ℕ:=fun i j => if i.val+j.val=3 then x 2 else 0
  have hM2 : M x=M2:=by
    funext i j;fin_cases i <;> fin_cases j <;> simp [M,M2,h0,h1,hx3,hx4,hx5]
  rw [hM2] at hlt
  have h00:=flat_lt_00 hlt
  have h00' : M2 (s 0) (t 0)=0:=by
    have : M2 0 0=0:=rfl
    omega
  have hrow0:=lex_row0_cond h00' hlt
  have ⟨hs10,hs20,hs21,hs30,hs31,hs32⟩:=perm_fin4_ne (p:=s)
  have ⟨ht10,ht20,ht21,ht30,ht31,ht32⟩:=perm_fin4_ne (p:=t)
  have hM2_01 : M2 0 1=0:=rfl
  have hM2_02 : M2 0 2=0:=rfl
  have hM2_03 : M2 0 3=x 2:=rfl
  have ht0_ne : (s 0).val+(t 0).val ≠ 3:=by
    intro h;dsimp [M2] at h00';rw [if_pos h] at h00';omega
  have ht1_ne : (s 0).val+(t 1).val ≠ 3:=by
    intro h;have:=hrow0.1;dsimp [M2] at this;rw [if_pos h] at this;omega
  have h01 : M2 (s 0) (t 1)=0:=by dsimp [M2];exact if_neg ht1_ne
  have ht2_ne : (s 0).val+(t 2).val ≠ 3:=by
    intro h;have:=hrow0.2.1 (by rw [h01,hM2_01]);dsimp [M2] at this;rw [if_pos h] at this;omega
  have h02 : M2 (s 0) (t 2)=0:=by dsimp [M2];exact if_neg ht2_ne
  have ht3_eq : (s 0).val+(t 3).val=3 :=
    fin4_sum3_unique (s 0) (t 0) (t 1) (t 2) (t 3) ht10 ht20 ht21 ht30 ht31 ht32 ht0_ne ht1_ne ht2_ne
  have h03 : M2 (s 0) (t 3)=M2 0 3:=by dsimp [M2];rw [if_pos ht3_eq]
  have hrow1:=lex_row01_cond h00' (h01.trans hM2_01.symm) (h02.trans hM2_02.symm) h03 hlt
  have hs1t3_ne : (s 1).val+(t 3).val ≠ 3:=by
    intro h;apply hs10;apply Fin.ext;omega
  have hs1t0_ne : (s 1).val+(t 0).val ≠ 3:=by
    intro h;have:=hrow1.1;dsimp [M2] at this;rw [if_pos h] at this;omega
  have h10 : M2 (s 1) (t 0)=0:=by dsimp [M2];exact if_neg hs1t0_ne
  have hs1t1_ne : (s 1).val+(t 1).val ≠ 3:=by
    intro h;have:=hrow1.2.1 (by rw [h10];rfl);dsimp [M2] at this;rw [if_pos h] at this;omega
  have h11 : M2 (s 1) (t 1)=0:=by dsimp [M2];exact if_neg hs1t1_ne
  have hs1t2_eq : (s 1).val+(t 2).val=3 :=
    fin4_sum3_unique (s 1) (t 0) (t 1) (t 3) (t 2) ht10 ht30 ht31 ht20 ht21 ht32.symm hs1t0_ne hs1t1_ne hs1t3_ne
  have h12 : M2 (s 1) (t 2)=x 2:=by dsimp [M2];exact if_pos hs1t2_eq
  have h13 : M2 (s 1) (t 3)=0:=by dsimp [M2];exact if_neg hs1t3_ne
  have hs2t3_ne : (s 2).val+(t 3).val ≠ 3:=by intro h;apply hs20;apply Fin.ext;omega
  have hs2t2_ne : (s 2).val+(t 2).val ≠ 3:=by intro h;apply hs21;apply Fin.ext;omega
  have hs2t0_ne : (s 2).val+(t 0).val ≠ 3:=by
    intro h
    have h20 : M2 (s 2) (t 0)=x 2:=by dsimp [M2];exact if_pos h
    have hrow2:=lex_row012_cond h00' (h01.trans hM2_01.symm) (h02.trans hM2_02.symm) h03
      (by rw [h10];rfl) (by rw [h11];rfl) (by rw [h12];rfl) (by rw [h13];rfl) hlt
    have hle:=hrow2.1
    rw [h20] at hle
    dsimp [M2] at hle
    omega
  have hs2t1_eq : (s 2).val+(t 1).val=3 :=
    fin4_sum3_unique (s 2) (t 0) (t 2) (t 3) (t 1) ht20 ht30 ht32 ht10 ht21.symm ht31.symm hs2t0_ne hs2t2_ne hs2t3_ne
  have hs3t3_ne : (s 3).val+(t 3).val ≠ 3:=by intro h;apply hs30;apply Fin.ext;omega
  have hs3t2_ne : (s 3).val+(t 2).val ≠ 3:=by intro h;apply hs31;apply Fin.ext;omega
  have hs3t1_ne : (s 3).val+(t 1).val ≠ 3:=by intro h;apply hs32;apply Fin.ext;omega
  have hs3t0_eq : (s 3).val+(t 0).val=3 :=
    fin4_sum3_unique (s 3) (t 1) (t 2) (t 3) (t 0) ht21 ht31 ht32 ht10.symm ht20.symm ht30.symm hs3t1_ne hs3t2_ne hs3t3_ne
  have hM : ∀ i j,M2 (s i) (t j)=M2 i j:=by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [M2]
    · simp [ht0_ne]
    · simp [ht1_ne]
    · simp [ht2_ne]
    · simp [ht3_eq]
    · simp [hs1t0_ne]
    · simp [hs1t1_ne]
    · simp [hs1t2_eq]
    · simp [hs1t3_ne]
    · simp [hs2t0_ne]
    · simp [hs2t1_eq]
    · simp [hs2t2_ne]
    · simp [hs2t3_ne]
    · simp [hs3t0_eq]
    · simp [hs3t1_ne]
    · simp [hs3t2_ne]
    · simp [hs3t3_ne]
  have hfeq : (fun i j => M2 (s i) (t j))=M2:=funext fun i => funext fun j => hM i j
  rw [hfeq] at hlt
  exact lt_irrefl _ hlt
private lemma perm_four_eq (s : Equiv.Perm (Fin 4)) (hz : s 0=0) :
    1 < s 1∨(s 1=1∧2 < s 2)∨s=Equiv.refl _:=by
  have ⟨ne10,ne20,ne21,ne30,ne31,ne32⟩:=perm_fin4_ne (p:=s)
  by_cases h1 : s 1=1
  · by_cases h2 : s 2=2
    · right;right
      have h3 : s 3=3:=by omega
      apply Equiv.ext;intro i;fin_cases i
      · exact hz
      · exact h1
      · exact h2
      · exact h3
    · right;left;exact ⟨h1,by omega⟩
  · left;omega
private lemma row0_eq_of_strict {x : Fin 6→ℕ} (_hx0 : 0 < x 0) (h01 : x 0 < x 1) (h12 : x 1 < x 2)
    {s t : Equiv.Perm (Fin 4)} (hs0 : s 0=0) (ht0 : t 0=0)
    (hlt : OMA.S_oeis_a052281.flat (fun i j => M x (s i) (t j)) < OMA.S_oeis_a052281.flat (M x)) :
    False:=by
  have h00 : M x (s 0) (t 0)=M x 0 0:=by rw [hs0,ht0]
  have hrow0:=lex_row0_cond h00 hlt
  change M x (s 0) (t 1) ≤ x 0∧(M x (s 0) (t 1)=x 0→M x (s 0) (t 2) ≤ x 1) ∧
    (M x (s 0) (t 1)=x 0→M x (s 0) (t 2)=x 1→M x (s 0) (t 3) ≤ x 2) at hrow0
  rcases perm_four_eq t ht0 with ht1 | ⟨ht1,ht2⟩ | rfl
  · have hle:=hrow0.1;rw [hs0] at hle
    rcases fin4_cases (t 1) with hv | hv | hv | hv <;> rw [hv] at ht1 hle <;> dsimp [M] at hle <;> omega
  · have h01' : M x (s 0) (t 1)=x 0:=by rw [hs0,ht1];rfl
    have hle:=hrow0.2.1 h01';rw [hs0] at hle
    rcases fin4_cases (t 2) with hv | hv | hv | hv <;> rw [hv] at ht2 hle <;> dsimp [M] at hle <;> omega
  · rcases perm_four_eq s hs0 with hs1 | ⟨hs1,hs2⟩ | rfl
    · have hrow1:=lex_row01_cond h00 (by rw [hs0];rfl) (by rw [hs0];rfl) (by rw [hs0];rfl) hlt
      have hle:=hrow1.1
      rcases fin4_cases (s 1) with hv | hv | hv | hv <;> rw [hv] at hs1 hle <;> dsimp [M] at hle <;> omega
    · have hrow2:=lex_row012_cond h00 (by rw [hs0];rfl) (by rw [hs0];rfl) (by rw [hs0];rfl)
        (by rw [hs1];rfl) (by rw [hs1];rfl) (by rw [hs1];rfl) (by rw [hs1];rfl) hlt
      have hle:=hrow2.1
      rcases fin4_cases (s 2) with hv | hv | hv | hv <;> rw [hv] at hs2 hle <;> dsimp [M] at hle <;> omega
    · exact lt_irrefl _ hlt
private lemma fin4_miss_3 {w : Fin 4} (h0 : w ≠ 0) (h1 : w ≠ 1) (h2 : w ≠ 2) : w=3:=by
  rcases fin4_cases w with rfl | rfl | rfl | rfl <;> simp_all
private lemma fin4_miss_1 {w : Fin 4} (h0 : w ≠ 0) (h2 : w ≠ 2) (h3 : w ≠ 3) : w=1:=by
  rcases fin4_cases w with rfl | rfl | rfl | rfl <;> simp_all
private lemma fin4_miss_0 {w : Fin 4} (h1 : w ≠ 1) (h2 : w ≠ 2) (h3 : w ≠ 3) : w=0:=by
  rcases fin4_cases w with rfl | rfl | rfl | rfl <;> simp_all
private lemma lex_row012_disj {A B:Mat}
 (h00:A 0 0=B 0 0) (h01:A 0 1=B 0 1) (h02:A 0 2=B 0 2) (h03:A 0 3=B 0 3)
 (h10:A 1 0=B 1 0) (h11:A 1 1=B 1 1) (h12:A 1 2=B 1 2) (h13:A 1 3=B 1 3)
 (h:OMA.S_oeis_a052281.flat A<OMA.S_oeis_a052281.flat B):
 A 2 0<B 2 0∨(A 2 0=B 2 0∧A 2 1<B 2 1)∨(A 2 0=B 2 0∧A 2 1=B 2 1∧A 2 2<B 2 2)∨(A 2 0=B 2 0∧A 2 1=B 2 1∧A 2 2=B 2 2∧A 2 3≤B 2 3):=by
 rw [flat_literal,flat_literal] at h
 simp only [h00,h01,h02,h03,h10,h11,h12,h13,List.cons_lt_cons_self,List.cons_lt_cons_iff] at h
 rcases h with a|⟨a,b|⟨b,c|⟨c,d|⟨d,_⟩⟩⟩⟩
 · exact Or.inl a
 · exact Or.inr (Or.inl ⟨a,b⟩)
 · exact Or.inr (Or.inr (Or.inl ⟨a,b,c⟩))
 · exact Or.inr (Or.inr (Or.inr ⟨a,b,c,by omega⟩))
 · exact Or.inr (Or.inr (Or.inr ⟨a,b,c,by omega⟩))
private def T4 (t:Equiv.Perm (Fin 4)) (b c d e:Fin 4):Prop:=t 0=b∧t 1=c∧t 2=d∧t 3=e
private def R0 (x:Fin 6→ℕ) (s t:Equiv.Perm (Fin 4)):Prop:=
 M x (s 0) (t 0)=M x 0 0∧M x (s 0) (t 1)=M x 0 1∧M x (s 0) (t 2)=M x 0 2∧M x (s 0) (t 3)=M x 0 3
private def R1 (x:Fin 6→ℕ) (s t:Equiv.Perm (Fin 4)):Prop:=
 M x (s 1) (t 0)=M x 1 0∧M x (s 1) (t 1)=M x 1 1∧M x (s 1) (t 2)=M x 1 2∧M x (s 1) (t 3)=M x 1 3
private def LTX (x:Fin 6→ℕ) (s t:Equiv.Perm (Fin 4)):Prop:=
 OMA.S_oeis_a052281.flat (fun i j=>M x (s i) (t j))<OMA.S_oeis_a052281.flat (M x)
private lemma go2 {p:Equiv.Perm (Fin 4)} {a b d e:Fin 4}
 (h0:p 0=a) (h1:p 1=b) (hdisj:∀ z:Fin 4,z≠a→z≠b→z=d∨z=e)
 (fd:p 2=d→p 3=e→False) (fe:p 2=e→p 3=d→False):False:=by
 have h20:=p.injective.ne (show (2:Fin 4)≠0 by decide)
 have h21:=p.injective.ne (show (2:Fin 4)≠1 by decide)
 have h30:=p.injective.ne (show (3:Fin 4)≠0 by decide)
 have h31:=p.injective.ne (show (3:Fin 4)≠1 by decide)
 have h32:=p.injective.ne (show (3:Fin 4)≠2 by decide)
 rcases hdisj (p 2) (by rw [← h0];exact h20) (by rw [← h1];exact h21) with h2|h2
 · rcases hdisj (p 3) (by rw [← h0];exact h30) (by rw [← h1];exact h31) with h3|h3
   · exact h32 (h3.trans h2.symm)
   · exact fd h2 h3
 · rcases hdisj (p 3) (by rw [← h0];exact h30) (by rw [← h1];exact h31) with h3|h3
   · exact fe h2 h3
   · exact h32 (h3.trans h2.symm)
private lemma go3 {p:Equiv.Perm (Fin 4)} {a b c d:Fin 4}
 (h0:p 0=a) (hdisj:∀ z:Fin 4,z≠a→z=b∨z=c∨z=d)
 (fb:p 1=b→False) (fc:p 1=c→False) (fd:p 1=d→False):False:=by
 have h10:=p.injective.ne (show (1:Fin 4)≠0 by decide)
 rcases hdisj (p 1) (by rw [← h0];exact h10) with h|h|h
 · exact fb h
 · exact fc h
 · exact fd h
private lemma d01:∀ z:Fin 4,z≠0→z≠1→z=2∨z=3:=by decide
private lemma d02:∀ z:Fin 4,z≠0→z≠2→z=1∨z=3:=by decide
private lemma d03:∀ z:Fin 4,z≠0→z≠3→z=1∨z=2:=by decide
private lemma d10:∀ z:Fin 4,z≠1→z≠0→z=2∨z=3:=by decide
private lemma d12:∀ z:Fin 4,z≠1→z≠2→z=0∨z=3:=by decide
private lemma d13:∀ z:Fin 4,z≠1→z≠3→z=0∨z=2:=by decide
private lemma d20:∀ z:Fin 4,z≠2→z≠0→z=1∨z=3:=by decide
private lemma d21:∀ z:Fin 4,z≠2→z≠1→z=0∨z=3:=by decide
private lemma d23:∀ z:Fin 4,z≠2→z≠3→z=0∨z=1:=by decide
private lemma d30:∀ z:Fin 4,z≠3→z≠0→z=1∨z=2:=by decide
private lemma d31:∀ z:Fin 4,z≠3→z≠1→z=0∨z=2:=by decide
private lemma d32:∀ z:Fin 4,z≠3→z≠2→z=0∨z=1:=by decide
private lemma t0:∀ z:Fin 4,z≠0→z=1∨z=2∨z=3:=by decide
private lemma t1:∀ z:Fin 4,z≠1→z=0∨z=2∨z=3:=by decide
private lemma t2:∀ z:Fin 4,z≠2→z=0∨z=1∨z=3:=by decide
private lemma t3:∀ z:Fin 4,z≠3→z=0∨z=1∨z=2:=by decide
private lemma r0_i {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b:Fin 4}
 (hs0:s 0=a) (ht0:t 0=b) (h00:M x (s 0) (t 0)=M x 0 0) (hlt:LTX x s t)
 (f:M x a b=0→M x (s 0) (t 1)≤x 0→
 (M x (s 0) (t 1)=M x 0 1→M x (s 0) (t 2)≤x 1)→
 (M x (s 0) (t 1)=M x 0 1→M x (s 0) (t 2)=M x 0 2→M x (s 0) (t 3)≤x 2)→False):False:=by
 have hr:=lex_row0_cond h00 hlt
 have h00v:=h00;rw [hs0,ht0] at h00v
 exact f h00v hr.1 hr.2.1 hr.2.2
private lemma r0_t1 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a c:Fin 4}
 (hs0:s 0=a) (ht1:t 1=c) (hr1:M x (s 0) (t 1)≤x 0)
 (q1:M x a c≤x 0→M x a c=x 0)
 (f:M x a c≤x 0→M x (s 0) (t 1)=M x 0 1→False):False:=by
 rw [hs0,ht1] at hr1
 exact f hr1 (by rw [hs0,ht1];exact q1 hr1)
private lemma k02 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a d:Fin 4}
 (hs0:s 0=a) (ht2:t 2=d) (h01':M x (s 0) (t 1)=M x 0 1)
 (hr2:M x (s 0) (t 1)=M x 0 1→M x (s 0) (t 2)≤x 1) (f:M x a d≤x 1→False):False:=by
 have h:=hr2 h01';rw [hs0,ht2] at h;exact f h
private lemma k03 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a d e:Fin 4}
 (hs0:s 0=a) (ht2:t 2=d) (ht3:t 3=e) (h01':M x (s 0) (t 1)=M x 0 1)
 (hr2:M x (s 0) (t 1)=M x 0 1→M x (s 0) (t 2)≤x 1)
 (hr3:M x (s 0) (t 1)=M x 0 1→M x (s 0) (t 2)=M x 0 2→M x (s 0) (t 3)≤x 2)
 (q2:M x a d≤x 1→M x a d=x 1)
 (f:M x a d≤x 1→M x a e≤x 2→False):False:=by
 have h02v:=hr2 h01';rw [hs0,ht2] at h02v
 have h02':M x (s 0) (t 2)=M x 0 2:=by rw [hs0,ht2];exact q2 h02v
 have h03v:=hr3 h01' h02';rw [hs0,ht3] at h03v
 exact f h02v h03v
private lemma r0_k {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c d e:Fin 4}
 (hs0:s 0=a) (ht0:t 0=b) (ht1:t 1=c) (ht2:t 2=d) (ht3:t 3=e)
 (h00:M x (s 0) (t 0)=M x 0 0) (h01':M x (s 0) (t 1)=M x 0 1)
 (hr2:M x (s 0) (t 1)=M x 0 1→M x (s 0) (t 2)≤x 1)
 (hr3:M x (s 0) (t 1)=M x 0 1→M x (s 0) (t 2)=M x 0 2→M x (s 0) (t 3)≤x 2)
 (q2:M x a d≤x 1→M x a d=x 1)
 (q3:M x a d≤x 1→M x a e≤x 2→M x a e=x 2)
 (f:M x a d≤x 1→M x a e≤x 2→T4 t b c d e→R0 x s t→False):False:=by
 have h02v:=hr2 h01';rw [hs0,ht2] at h02v
 have h02':M x (s 0) (t 2)=M x 0 2:=by rw [hs0,ht2];exact q2 h02v
 have h03v:=hr3 h01' h02';rw [hs0,ht3] at h03v
 have h03':M x (s 0) (t 3)=M x 0 3:=by rw [hs0,ht3];exact q3 h02v h03v
 exact f h02v h03v ⟨ht0,ht1,ht2,ht3⟩ ⟨h00,h01',h02',h03'⟩
private lemma r1k0 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b:Fin 4}
 (hs1:s 1=a) (ht0:t 0=b) (hr0:R0 x s t) (hlt:LTX x s t)
 (f0:M x a b≤M x 1 0→False):False:=by
 rcases hr0 with ⟨h00,h01,h02,h03⟩
 rcases lex_row01_disj h00 h01 h02 h03 hlt with h1|⟨e0,_⟩|⟨e0,_⟩|⟨e0,_⟩
 · rw [hs1,ht0] at h1;exact f0 (Nat.le_of_lt h1)
 · rw [hs1,ht0] at e0;exact f0 (Nat.le_of_eq e0)
 · rw [hs1,ht0] at e0;exact f0 (Nat.le_of_eq e0)
 · rw [hs1,ht0] at e0;exact f0 (Nat.le_of_eq e0)
private lemma r1k1 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c:Fin 4}
 (hs1:s 1=a) (ht0:t 0=b) (ht1:t 1=c) (hr0:R0 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 1 0→False)
 (f1:M x a b=M x 1 0→M x a c≤M x 1 1→False):False:=by
 rcases hr0 with ⟨h00,h01,h02,h03⟩
 rcases lex_row01_disj h00 h01 h02 h03 hlt with h1|⟨e0,h1⟩|⟨e0,e1,_⟩|⟨e0,e1,_⟩
 · rw [hs1,ht0] at h1;exact f0 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at h1;exact f1 e0 (Nat.le_of_lt h1)
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;exact f1 e0 (Nat.le_of_eq e1)
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;exact f1 e0 (Nat.le_of_eq e1)
private lemma r1k2 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c d:Fin 4}
 (hs1:s 1=a) (ht0:t 0=b) (ht1:t 1=c) (ht2:t 2=d) (hr0:R0 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 1 0→False)
 (f1:M x a b=M x 1 0→M x a c<M x 1 1→False)
 (f2:M x a b=M x 1 0→M x a c=M x 1 1→M x a d≤M x 1 2→False):False:=by
 rcases hr0 with ⟨h00,h01,h02,h03⟩
 rcases lex_row01_disj h00 h01 h02 h03 hlt with h1|⟨e0,h1⟩|⟨e0,e1,h1⟩|⟨e0,e1,e2,_⟩
 · rw [hs1,ht0] at h1;exact f0 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at h1;exact f1 e0 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;rw [hs1,ht2] at h1;exact f2 e0 e1 (Nat.le_of_lt h1)
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;rw [hs1,ht2] at e2;exact f2 e0 e1 (Nat.le_of_eq e2)
private lemma r1k3 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c d e:Fin 4}
 (hs1:s 1=a) (ht:T4 t b c d e) (hr0:R0 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 1 0→False)
 (f1:M x a b=M x 1 0→M x a c<M x 1 1→False)
 (f2:M x a b=M x 1 0→M x a c=M x 1 1→M x a d<M x 1 2→False)
 (f3:M x a b=M x 1 0→M x a c=M x 1 1→M x a d=M x 1 2→M x a e≤M x 1 3→False):False:=by
 rcases ht with ⟨ht0,ht1,ht2,ht3⟩;rcases hr0 with ⟨h00,h01,h02,h03⟩
 rcases lex_row01_disj h00 h01 h02 h03 hlt with h1|⟨e0,h1⟩|⟨e0,e1,h1⟩|⟨e0,e1,e2,h1⟩
 · rw [hs1,ht0] at h1;exact f0 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at h1;exact f1 e0 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;rw [hs1,ht2] at h1;exact f2 e0 e1 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;rw [hs1,ht2] at e2;rw [hs1,ht3] at h1;exact f3 e0 e1 e2 h1
private lemma r1s {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c d e:Fin 4}
 (hs1:s 1=a) (ht:T4 t b c d e) (hr0:R0 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 1 0→False)
 (f1:M x a b=M x 1 0→M x a c<M x 1 1→False)
 (f2:M x a b=M x 1 0→M x a c=M x 1 1→M x a d<M x 1 2→False)
 (q3:M x a b=M x 1 0→M x a c=M x 1 1→M x a d=M x 1 2→M x a e≤M x 1 3→M x a e=M x 1 3)
 (hc:M x a b=M x 1 0→M x a c=M x 1 1→M x a d=M x 1 2→M x a e≤M x 1 3→R1 x s t→False):False:=by
 rcases ht with ⟨ht0,ht1,ht2,ht3⟩;rcases hr0 with ⟨h00,h01,h02,h03⟩
 rcases lex_row01_disj h00 h01 h02 h03 hlt with h1|⟨e0,h1⟩|⟨e0,e1,h1⟩|⟨e0,e1,e2,h1⟩
 · rw [hs1,ht0] at h1;exact f0 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at h1;exact f1 e0 h1
 · rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;rw [hs1,ht2] at h1;exact f2 e0 e1 h1
 · have h10':=e0;have h11':=e1;have h12':=e2
   rw [hs1,ht0] at e0;rw [hs1,ht1] at e1;rw [hs1,ht2] at e2;rw [hs1,ht3] at h1
   have h13':M x (s 1) (t 3)=M x 1 3:=by rw [hs1,ht3];exact q3 e0 e1 e2 h1
   exact hc e0 e1 e2 h1 ⟨h10',h11',h12',h13'⟩
private lemma r2k0 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b:Fin 4}
 (hs2:s 2=a) (ht0:t 0=b) (hr0:R0 x s t) (hr1:R1 x s t) (hlt:LTX x s t)
 (f0:M x a b≤M x 2 0→False):False:=by
 rcases hr0 with ⟨h00,h01,h02,h03⟩;rcases hr1 with ⟨h10,h11,h12,h13⟩
 rcases lex_row012_disj h00 h01 h02 h03 h10 h11 h12 h13 hlt with h2|⟨f0',_⟩|⟨f0',_⟩|⟨f0',_⟩
 · rw [hs2,ht0] at h2;exact f0 (Nat.le_of_lt h2)
 · rw [hs2,ht0] at f0';exact f0 (Nat.le_of_eq f0')
 · rw [hs2,ht0] at f0';exact f0 (Nat.le_of_eq f0')
 · rw [hs2,ht0] at f0';exact f0 (Nat.le_of_eq f0')
private lemma r2k1 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c:Fin 4}
 (hs2:s 2=a) (ht0:t 0=b) (ht1:t 1=c) (hr0:R0 x s t) (hr1:R1 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 2 0→False)
 (f1:M x a b=M x 2 0→M x a c≤M x 2 1→False):False:=by
 rcases hr0 with ⟨h00,h01,h02,h03⟩;rcases hr1 with ⟨h10,h11,h12,h13⟩
 rcases lex_row012_disj h00 h01 h02 h03 h10 h11 h12 h13 hlt with h2|⟨f0',h2⟩|⟨f0',f1',_⟩|⟨f0',f1',_⟩
 · rw [hs2,ht0] at h2;exact f0 h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at h2;exact f1 f0' (Nat.le_of_lt h2)
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';exact f1 f0' (Nat.le_of_eq f1')
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';exact f1 f0' (Nat.le_of_eq f1')
private lemma r2k2 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c d:Fin 4}
 (hs2:s 2=a) (ht0:t 0=b) (ht1:t 1=c) (ht2:t 2=d) (hr0:R0 x s t) (hr1:R1 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 2 0→False)
 (f1:M x a b=M x 2 0→M x a c<M x 2 1→False)
 (f2:M x a b=M x 2 0→M x a c=M x 2 1→M x a d≤M x 2 2→False):False:=by
 rcases hr0 with ⟨h00,h01,h02,h03⟩;rcases hr1 with ⟨h10,h11,h12,h13⟩
 rcases lex_row012_disj h00 h01 h02 h03 h10 h11 h12 h13 hlt with h2|⟨f0',h2⟩|⟨f0',f1',h2⟩|⟨f0',f1',f2',_⟩
 · rw [hs2,ht0] at h2;exact f0 h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at h2;exact f1 f0' h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';rw [hs2,ht2] at h2;exact f2 f0' f1' (Nat.le_of_lt h2)
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';rw [hs2,ht2] at f2';exact f2 f0' f1' (Nat.le_of_eq f2')
private lemma r2k3 {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} {a b c d e:Fin 4}
 (hs2:s 2=a) (ht:T4 t b c d e) (hr0:R0 x s t) (hr1:R1 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 2 0→False)
 (f1:M x a b=M x 2 0→M x a c<M x 2 1→False)
 (f2:M x a b=M x 2 0→M x a c=M x 2 1→M x a d<M x 2 2→False)
 (f3:M x a b=M x 2 0→M x a c=M x 2 1→M x a d=M x 2 2→M x a e≤M x 2 3→False):False:=by
 rcases ht with ⟨ht0,ht1,ht2,ht3⟩;rcases hr0 with ⟨h00,h01,h02,h03⟩;rcases hr1 with ⟨h10,h11,h12,h13⟩
 rcases lex_row012_disj h00 h01 h02 h03 h10 h11 h12 h13 hlt with h2|⟨f0',h2⟩|⟨f0',f1',h2⟩|⟨f0',f1',f2',h2⟩
 · rw [hs2,ht0] at h2;exact f0 h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at h2;exact f1 f0' h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';rw [hs2,ht2] at h2;exact f2 f0' f1' h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';rw [hs2,ht2] at f2';rw [hs2,ht3] at h2;exact f3 f0' f1' f2' h2
private lemma r2ac {x:Fin 6→ℕ} {s t:Equiv.Perm (Fin 4)} (a g b c d e:Fin 4)
 (hs2:s 2=a) (hs3:s 3=g) (ht:T4 t b c d e) (hr0:R0 x s t) (hr1:R1 x s t) (hlt:LTX x s t)
 (f0:M x a b<M x 2 0→False)
 (f1:M x a b=M x 2 0→M x a c<M x 2 1→False)
 (f2:M x a b=M x 2 0→M x a c=M x 2 1→M x a d<M x 2 2→False)
 (k:M x a b=M x 2 0→M x a c=M x 2 1→M x a d=M x 2 2→M x a e≤M x 2 3→
   M x a e=M x 2 3∧M x g b=M x 3 0∧M x g c=M x 3 1∧M x g d=M x 3 2∧M x g e=M x 3 3)
 :False:=by
 rcases ht with ⟨ht0,ht1,ht2,ht3⟩;rcases hr0 with ⟨h00,h01,h02,h03⟩;rcases hr1 with ⟨h10,h11,h12,h13⟩
 rcases lex_row012_disj h00 h01 h02 h03 h10 h11 h12 h13 hlt with h2|⟨f0',h2⟩|⟨f0',f1',h2⟩|⟨f0',f1',f2',h2⟩
 · rw [hs2,ht0] at h2;exact f0 h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at h2;exact f1 f0' h2
 · rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';rw [hs2,ht2] at h2;exact f2 f0' f1' h2
 · have h20':=f0';have h21':=f1';have h22':=f2'
   rw [hs2,ht0] at f0';rw [hs2,ht1] at f1';rw [hs2,ht2] at f2';rw [hs2,ht3] at h2
   obtain ⟨hq,j0,j1,j2,j3⟩:=k f0' f1' f2' h2
   have h23':M x (s 2) (t 3)=M x 2 3:=by rw [hs2,ht3];exact hq
   refine flat_eq_false (fun i j=>?_) hlt
   rcases fin4_cases i with rfl|rfl|rfl|rfl
   · rcases fin4_cases j with rfl|rfl|rfl|rfl <;> assumption
   · rcases fin4_cases j with rfl|rfl|rfl|rfl <;> assumption
   · rcases fin4_cases j with rfl|rfl|rfl|rfl <;> assumption
   · rcases fin4_cases j with rfl|rfl|rfl|rfl <;> simp only [hs3,ht0,ht1,ht2,ht3] <;> assumption
private def P3 (x:Fin 6→ℕ):Prop:=
 x 0=0∧0<x 1∧x 1<x 2∧x 3+x 4≤x 1+x 2∧x 3+x 5≤x 0+x 2∧x 4+x 5≤x 0+x 1∧0<x 3∧
 (0<x 4∨(0<x 5∧(x 1<x 3∨(x 1=x 3∧x 5=x 1)))∨(x 5=0∧x 3=x 2))
private def P4 (x:Fin 6→ℕ):Prop:=
 x 0=0∧0<x 1∧x 1=x 2∧x 3+x 4≤x 1+x 2∧x 3+x 5≤x 0+x 2∧x 4+x 5≤x 0+x 1∧
 ((0<x 3∧(x 3<x 4∨(x 3=x 4∧x 0+x 2-(x 3+x 5)≤x 5)))∨(x 3=0∧x 4=x 1∧x 5=0))
private def P5 (x:Fin 6→ℕ):Prop:=
 0<x 0∧x 0=x 1∧x 1=x 2∧x 3+x 4≤x 1+x 2∧x 3+x 5≤x 0+x 2∧x 4+x 5≤x 0+x 1∧
 x 1+x 2≤2*x 3+x 4∧x 1+x 2≤x 3+2*x 4∧x 1+x 2+x 5≤x 0+x 2+x 4∧x 1+x 2≤x 3+x 4+x 5∧x 1+x 2+x 5≤x 0+x 1+x 3∧
 x 3≤x 4∧(x 3=x 4→x 0+x 2≤x 3+2*x 5)∧(x 1+x 5=x 0+x 4→x 4≤x 5)∧(x 1+x 2=2*x 3+x 4→2*x 3+x 5≤x 0+x 2)∧
 (x 1+x 2+x 5=x 0+x 1+x 3→x 3≤x 5)∧(x 3+x 4=x 1+x 2→x 0≤x 3∧x 0≤x 4)
private def P6 (x:Fin 6→ℕ):Prop:=
 0<x 0∧x 0=x 1∧x 1<x 2∧x 3+x 4≤x 1+x 2∧x 3+x 5≤x 0+x 2∧x 4+x 5≤x 0+x 1∧0<x 3∧0<x 4∧
 x 1+x 2≤2*x 3+x 4∧(x 1+x 2=2*x 3+x 4→2*x 3+x 5≤x 0+x 2)∧x 1+x 2+x 5≤x 0+x 2+x 4∧(x 1+x 5=x 0+x 4→x 4≤x 5)∧
 (x 3+x 4=x 1+x 2→x 0≤x 3∧x 0≤x 4)∧(x 3+x 5=x 0+x 2→x 0≤x 3∧x 0≤x 5)∧(x 4+x 5=x 0+x 1→x 0≤x 4∧x 0≤x 5)∧
 (x 5=0→x 0≤x 3∧x 0≤x 4∧x 3≤x 2∧x 4≤x 1∧(x 4=x 0→x 4+x 5=x 1→x 1+x 2≤x 0+x 3+x 4)∧(x 3=x 0→x 3+x 5=x 2→x 1+x 2≤x 0+x 3+x 4))
private def P7 (x:Fin 6→ℕ):Prop:=
 0<x 0∧x 0<x 1∧x 1=x 2∧x 3+x 4≤x 1+x 2∧x 3+x 5≤x 0+x 2∧x 4+x 5≤x 0+x 1∧0<x 4∧
 (x 3<x 4∨(x 3=x 4∧x 0+x 2≤x 3+2*x 5))∧(x 3=0→x 4+x 5=x 0+x 1∧x 0≤x 5∧x 1≤x 4)∧
 (x 5=0→x 0≤x 3∧x 0≤x 4∧x 3≤x 2∧x 4≤x 1∧(x 3=x 0→x 4+x 5=x 1→x 1+x 2≤x 3+2*x 4))∧
 (x 3+x 4=x 1+x 2→x 1≤x 3∧x 1≤x 4∧x 0+x 2≤x 3+2*x 5)∧(x 3+x 5=x 0+x 2→x 0≤x 3∧x 0≤x 5)∧(x 4+x 5=x 0+x 1→x 0≤x 4∧x 0≤x 5)
private def P8 (x:Fin 6→ℕ):Prop:=
 0<x 0∧x 0<x 1∧x 1<x 2∧x 3+x 4≤x 1+x 2∧x 3+x 5≤x 0+x 2∧x 4+x 5≤x 0+x 1∧
 (x 3=0→x 4=x 1∧x 5=x 0)∧(x 4=0→x 1≤x 3∧x 3≤x 2∧x 0≤x 5∧x 5≤x 1∧(x 5=x 0→x 3=x 2))∧
 (x 5=0→x 0≤x 3∧x 3≤x 2∧x 0≤x 4∧x 4≤x 1∧(x 3=x 0→x 4=x 1→x 2≤x 0+x 1))∧
 (x 3+x 4=x 1+x 2→x 1≤x 3∧x 1≤x 4)∧(x 3+x 5=x 0+x 2→x 0≤x 3∧x 0≤x 5)∧(x 4+x 5=x 0+x 1→x 0≤x 4∧x 0≤x 5)
private lemma R3_0_0 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=0) (ht0:t 0=0):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t0 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d01 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>⟨rfl,rfl,rfl,rfl,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R3_0_1 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=0) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 2 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d03 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 1 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,by omega,by omega⟩)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R3_1_0 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=0):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t0 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d01 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d03 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 0 3 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))))
private lemma R3_1_1 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 2 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R3_1_3 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d30 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d12 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 0 3 0 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 0 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R3_2_2 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R3_2_3 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R3_3_1 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d12 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d30 (fun hs2 hs3=>r2ac 1 2 1 2 3 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d13 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d30 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 1 1 3 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))))
private lemma R3_3_2 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d21 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)))))
private lemma R3_3_3 {x:Fin 6→ℕ} (hp:P3 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 1 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))))
private lemma R3_adm {x:Fin 6→ℕ}
 (hx0 : x 0=0) (hx1 : 0 < x 1) (hx12 : x 1 < x 2)
 (hd1 : x 3+x 4 ≤ x 1+x 2) (hd2 : x 3+x 5 ≤ x 0+x 2) (hd3 : x 4+x 5 ≤ x 0+x 1)
 (hx3 : 0 < x 3)
 (hmain : 0 < x 4∨(0 < x 5∧(x 1 < x 3∨(x 1=x 3∧x 5=x 1)))∨(x 5=0∧x 3=x 2))
 :Admissible x:=by
 have hp:P3 x:=⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hmain⟩
 refine ⟨hd1,hd2,hd3,fun s t hlt=>?_⟩
 rw [Mx_eq_M] at hlt
 have h00:M x (s 0) (t 0)=M x 0 0:=by have:=flat_lt_00 hlt;change M x (s 0) (t 0)≤0 at this;change M x (s 0) (t 0)=0;omega
 rcases fin4_cases (s 0) with hs0|hs0|hs0|hs0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact R3_0_0 hp hlt h00 hs0 ht0
   · exact R3_0_1 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact R3_1_0 hp hlt h00 hs0 ht0
   · exact R3_1_1 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R3_1_3 hp hlt h00 hs0 ht0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R3_2_2 hp hlt h00 hs0 ht0
   · exact R3_2_3 hp hlt h00 hs0 ht0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R3_3_1 hp hlt h00 hs0 ht0
   · exact R3_3_2 hp hlt h00 hs0 ht0
   · exact R3_3_3 hp hlt h00 hs0 ht0
private lemma R4_0_0 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=0) (ht0:t 0=0):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t0 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d01 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>⟨rfl,rfl,rfl,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R4_0_1 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=0) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R4_1_0 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=0):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t0 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d01 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>⟨rfl,rfl,rfl,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d02 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 2 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R4_1_1 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R4_1_2 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d20 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 hs3=>r2ac 0 2 2 0 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega))))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R4_2_1 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d13 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d20 (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 1 1 3 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,rfl,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))))
private lemma R4_2_2 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)))))
private lemma R4_2_3 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 3 1 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega))))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))))
private lemma R4_3_2 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)))))
private lemma R4_3_3 {x:Fin 6→ℕ} (hp:P4 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 1 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))))
private lemma R4_adm {x:Fin 6→ℕ}
 (hx0 : x 0=0) (hx1 : 0 < x 1) (hx12 : x 1=x 2)
 (hd1 : x 3+x 4 ≤ x 1+x 2) (hd2 : x 3+x 5 ≤ x 0+x 2) (hd3 : x 4+x 5 ≤ x 0+x 1)
 (hmain : (0 < x 3∧(x 3 < x 4∨(x 3=x 4∧x 0+x 2 - (x 3+x 5) ≤ x 5)))∨(x 3=0∧x 4=x 1∧x 5=0))
 :Admissible x:=by
 have hp:P4 x:=⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩
 refine ⟨hd1,hd2,hd3,fun s t hlt=>?_⟩
 rw [Mx_eq_M] at hlt
 have h00:M x (s 0) (t 0)=M x 0 0:=by have:=flat_lt_00 hlt;change M x (s 0) (t 0)≤0 at this;change M x (s 0) (t 0)=0;omega
 rcases fin4_cases (s 0) with hs0|hs0|hs0|hs0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact R4_0_0 hp hlt h00 hs0 ht0
   · exact R4_0_1 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact R4_1_0 hp hlt h00 hs0 ht0
   · exact R4_1_1 hp hlt h00 hs0 ht0
   · exact R4_1_2 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R4_2_1 hp hlt h00 hs0 ht0
   · exact R4_2_2 hp hlt h00 hs0 ht0
   · exact R4_2_3 hp hlt h00 hs0 ht0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R4_3_2 hp hlt h00 hs0 ht0
   · exact R4_3_3 hp hlt h00 hs0 ht0
private lemma R5_0_0 {x:Fin 6→ℕ} (hp:P5 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=0) (ht0:t 0=0):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t0 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d01 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>⟨rfl,rfl,rfl,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 1 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d03 (fun hs2 hs3=>r2ac 1 2 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 2 1 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,by omega,by omega⟩)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 1 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d03 (fun hs2 hs3=>r2ac 1 2 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 hs3=>r2ac 2 1 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d02 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,rfl,by omega,by omega,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,rfl⟩)) (fun hs2 hs3=>r2ac 3 1 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d03 (fun hs2 hs3=>r2ac 1 2 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 2 1 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,by omega,by omega⟩)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 2 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 0 2 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 2 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 1 0 2 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d03 (fun hs2 hs3=>r2ac 1 2 0 2 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 hs3=>r2ac 2 1 0 2 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d03 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 3 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 0 3 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 3 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 1 0 3 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,rfl,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d03 (fun hs2 hs3=>r2ac 1 2 0 3 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 2 1 0 3 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 3 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,rfl,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 0 3 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 3 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,rfl,by omega⟩)) (fun hs2 hs3=>r2ac 3 1 0 3 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d03 (fun hs2 hs3=>r2ac 1 2 0 3 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 2 1 0 3 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)))))
private lemma R5_1_1 {x:Fin 6→ℕ} (hp:P5 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d12 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d12 (fun hs2 hs3=>r2ac 0 3 1 2 0 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,rfl⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d12 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 0 1 2 3 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d13 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 hs3=>r2ac 0 2 1 3 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 1 3 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)))))
private lemma R5_2_2 {x:Fin 6→ℕ} (hp:P5 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d20 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d20 (fun hs2 hs3=>r2ac 1 3 2 0 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,rfl⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d20 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 1 2 0 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d21 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 hs3=>r2ac 0 3 2 1 0 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,rfl⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 0 2 1 3 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)))))
private lemma R5_3_3 {x:Fin 6→ℕ} (hp:P5 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d30 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d30 (fun hs2 hs3=>r2ac 1 2 3 0 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d30 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 1 3 0 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 hs3=>r2ac 0 2 3 1 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 1 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))))
private lemma R5_adm {x:Fin 6→ℕ}
 (hx0 : 0 < x 0) (hx01 : x 0=x 1) (hx12 : x 1=x 2)
 (hd1 : x 3+x 4 ≤ x 1+x 2) (hd2 : x 3+x 5 ≤ x 0+x 2) (hd3 : x 4+x 5 ≤ x 0+x 1)
 (h1 : x 1+x 2 ≤ 2*x 3+x 4) (h2 : x 1+x 2 ≤ x 3+2*x 4)
 (h3 : x 1+x 2+x 5 ≤ x 0+x 2+x 4)
 (h4 : x 1+x 2 ≤ x 3+x 4+x 5) (h5 : x 1+x 2+x 5 ≤ x 0+x 1+x 3)
 (h6 : x 3 ≤ x 4) (h7 : x 3=x 4→x 0+x 2 ≤ x 3+2*x 5)
 (h8 : x 1+x 5=x 0+x 4→x 4 ≤ x 5)
 (h9 : x 1+x 2=2*x 3+x 4→2*x 3+x 5 ≤ x 0+x 2)
 (h10 : x 1+x 2+x 5=x 0+x 1+x 3→x 3 ≤ x 5)
 (h11 : x 3+x 4=x 1+x 2→x 0 ≤ x 3∧x 0 ≤ x 4)
 :Admissible x:=by
 have hp:P5 x:=⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
 refine ⟨hd1,hd2,hd3,fun s t hlt=>?_⟩
 rw [Mx_eq_M] at hlt
 have h00:M x (s 0) (t 0)=M x 0 0:=by have:=flat_lt_00 hlt;change M x (s 0) (t 0)≤0 at this;change M x (s 0) (t 0)=0;omega
 rcases fin4_cases (s 0) with hs0|hs0|hs0|hs0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact R5_0_0 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R5_1_1 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R5_2_2 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R5_3_3 hp hlt h00 hs0 ht0
private lemma R6_0_0 {x:Fin 6→ℕ} (hp:P6 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=0) (ht0:t 0=0):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t0 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d01 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>⟨rfl,rfl,rfl,rfl,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,rfl,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d02 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,rfl,by omega,by omega,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d02 (fun hs2 hs3=>r2ac 1 3 0 2 1 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R6_1_1 {x:Fin 6→ℕ} (hp:P6 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 2 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d12 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d13 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 hs3=>r2ac 0 2 1 3 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R6_2_2 {x:Fin 6→ℕ} (hp:P6 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d20 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d20 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 1 2 0 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R6_2_3 {x:Fin 6→ℕ} (hp:P6 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d30 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 0 3 1 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R6_3_2 {x:Fin 6→ℕ} (hp:P6 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d21 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 hs3=>r2ac 0 2 2 1 3 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)))))
private lemma R6_3_3 {x:Fin 6→ℕ} (hp:P6 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 1 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 1 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))))
private lemma R6_adm {x:Fin 6→ℕ}
 (hx0 : 0 < x 0) (hx01 : x 0=x 1) (hx12 : x 1 < x 2)
 (hd1 : x 3+x 4 ≤ x 1+x 2) (hd2 : x 3+x 5 ≤ x 0+x 2) (hd3 : x 4+x 5 ≤ x 0+x 1)
 (hx3 : 0 < x 3) (hx4 : 0 < x 4)
 (h1 : x 1+x 2 ≤ 2*x 3+x 4)
 (h2 : x 1+x 2=2*x 3+x 4→2*x 3+x 5 ≤ x 0+x 2)
 (h3 : x 1+x 2+x 5 ≤ x 0+x 2+x 4)
 (h4 : x 1+x 5=x 0+x 4→x 4 ≤ x 5)
 (hc1 : x 3+x 4=x 1+x 2→x 0 ≤ x 3∧x 0 ≤ x 4)
 (hc2 : x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5)
 (hc3 : x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5)
 (hc5 : x 5=0→x 0 ≤ x 3∧x 0 ≤ x 4∧x 3 ≤ x 2∧x 4 ≤ x 1∧(x 4=x 0→x 4+x 5=x 1→x 1+x 2 ≤ x 0+x 3+x 4)∧(x 3=x 0→x 3+x 5=x 2→x 1+x 2 ≤ x 0+x 3+x 4))
 :Admissible x:=by
 have hp:P6 x:=⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
 refine ⟨hd1,hd2,hd3,fun s t hlt=>?_⟩
 rw [Mx_eq_M] at hlt
 have h00:M x (s 0) (t 0)=M x 0 0:=by have:=flat_lt_00 hlt;change M x (s 0) (t 0)≤0 at this;change M x (s 0) (t 0)=0;omega
 rcases fin4_cases (s 0) with hs0|hs0|hs0|hs0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact R6_0_0 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R6_1_1 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R6_2_2 hp hlt h00 hs0 ht0
   · exact R6_2_3 hp hlt h00 hs0 ht0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R6_3_2 hp hlt h00 hs0 ht0
   · exact R6_3_3 hp hlt h00 hs0 ht0
private lemma R7_0_0 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=0) (ht0:t 0=0):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  exact go3 ht0 t0 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d01 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>⟨rfl,rfl,rfl,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t0 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d01 (fun hs2 hs3=>r2ac 2 3 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,rfl,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 0 1 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R7_1_1 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_⟩:=hcd1 (by omega)
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,rfl⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 hs3=>r2ac 3 2 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R7_1_2 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_⟩:=hc3 h00v
  exact go3 ht0 t2 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d20 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 hs3=>r2ac 0 2 2 0 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega))))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R7_2_1 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_⟩:=hc3 h00v
  exact go3 ht0 t1 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d13 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d20 (fun hs2 _=>r2k1 hs2 ht0 ht1 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 1 1 3 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,rfl,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))))
private lemma R7_2_2 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_⟩:=hcd2 (by omega)
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d21 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 hs3=>r2ac 0 3 2 1 0 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,rfl⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 0 2 1 3 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)))))
private lemma R7_2_3 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_,_,_⟩:=hc5 h00v
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R7_3_2 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_,_,_⟩:=hc5 h00v
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))))
private lemma R7_3_3 {x:Fin 6→ℕ} (hp:P7 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_⟩:=hcd3 (by omega)
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 hs3=>r2ac 0 2 3 1 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 1 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,by omega,by omega⟩)) (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 _=>r2k2 hs2 ht0 ht1 ht2 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))))
private lemma R7_adm {x:Fin 6→ℕ}
 (hx0 : 0 < x 0) (hx01 : x 0 < x 1) (hx12 : x 1=x 2)
 (hd1 : x 3+x 4 ≤ x 1+x 2) (hd2 : x 3+x 5 ≤ x 0+x 2) (hd3 : x 4+x 5 ≤ x 0+x 1)
 (hx4 : 0 < x 4)
 (h1 : x 3 < x 4∨(x 3=x 4∧x 0+x 2 ≤ x 3+2*x 5))
 (hc3 : x 3=0→x 4+x 5=x 0+x 1∧x 0 ≤ x 5∧x 1 ≤ x 4)
 (hc5 : x 5=0→x 0 ≤ x 3∧x 0 ≤ x 4∧x 3 ≤ x 2∧x 4 ≤ x 1∧(x 3=x 0→x 4+x 5=x 1→x 1+x 2 ≤ x 3+2*x 4))
 (hcd1 : x 3+x 4=x 1+x 2→x 1 ≤ x 3∧x 1 ≤ x 4∧x 0+x 2 ≤ x 3+2*x 5)
 (hcd2 : x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5)
 (hcd3 : x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5)
 :Admissible x:=by
 have hp:P7 x:=⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
 refine ⟨hd1,hd2,hd3,fun s t hlt=>?_⟩
 rw [Mx_eq_M] at hlt
 have h00:M x (s 0) (t 0)=M x 0 0:=by have:=flat_lt_00 hlt;change M x (s 0) (t 0)≤0 at this;change M x (s 0) (t 0)=0;omega
 rcases fin4_cases (s 0) with hs0|hs0|hs0|hs0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact R7_0_0 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R7_1_1 hp hlt h00 hs0 ht0
   · exact R7_1_2 hp hlt h00 hs0 ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R7_2_1 hp hlt h00 hs0 ht0
   · exact R7_2_2 hp hlt h00 hs0 ht0
   · exact R7_2_3 hp hlt h00 hs0 ht0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R7_3_2 hp hlt h00 hs0 ht0
   · exact R7_3_3 hp hlt h00 hs0 ht0
private lemma R8_1_1 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_⟩:=hcd1 (by omega)
  exact go3 ht0 t1 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d10 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 hs3=>r2ac 2 3 1 0 2 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d10 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 2 1 0 3 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,by omega,rfl,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R8_1_2 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_⟩:=hc3 h00v
  exact go3 ht0 t2 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d20 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 hs3=>r2ac 0 2 2 0 3 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R8_1_3 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=1) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_,_,_⟩:=hc4 h00v
  exact go3 ht0 t3 (fun ht1=>r0_t1 hs0 ht1 hr1 (fun _=>rfl) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d30 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d12 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 0 3 0 1 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t1 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d13 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 0 2 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))))) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega)
private lemma R8_2_1 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_⟩:=hc3 h00v
  exact go3 ht0 t1 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d13 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d20 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 1 1 3 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,by omega,rfl,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R8_2_2 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_⟩:=hcd2 (by omega)
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d21 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 hs3=>r2ac 0 3 2 1 0 3 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,rfl⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 hs3=>r2ac 0 1 2 3 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R8_2_3 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=2) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_,_,_⟩:=hc5 h00v
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d21 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 3 0 3 1 0 2 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨rfl,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega)) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun _=>rfl) (fun u02 h03v=>by dsimp [M] at u02 h03v ⊢;omega) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t2 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun _ _ _ _=>rfl) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d23 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 0 1 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))) (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega))
private lemma R8_3_1 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=1):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_,_,_⟩:=hc4 h00v
  exact go3 ht0 t1 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d12 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d30 (fun hs2 hs3=>r2ac 1 2 1 2 3 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d13 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d30 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 1 1 3 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega))))
private lemma R8_3_2 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=2):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_,_,_,_⟩:=hc5 h00v
  exact go3 ht0 t2 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d21 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 hs3=>r2ac 0 2 2 1 3 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,by omega,rfl,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega))) (fun hs1=>r1k1 hs1 ht0 ht1 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d23 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k2 hs1 ht0 ht1 ht2 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 hs3=>r2ac 0 1 2 3 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,by omega,rfl,by omega,by omega⟩)) (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)))))
private lemma R8_3_3 {x:Fin 6→ℕ} (hp:P8 x) {s t:Equiv.Perm (Fin 4)} (hlt:LTX x s t) (h00:M x (s 0) (t 0)=M x 0 0) (hs0:s 0=3) (ht0:t 0=3):False:=by
 rcases hp with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine r0_i hs0 ht0 h00 hlt fun h00v hr1 hr2 hr3=>by
  dsimp [M] at h00v
  obtain ⟨_,_⟩:=hcd3 (by omega)
  exact go3 ht0 t3 (fun ht1=>by rw [hs0,ht1] at hr1;dsimp [M] at hr1;omega) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d31 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d31 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 2 0 3 1 2 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩))) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)))) (fun ht1=>r0_t1 hs0 ht1 hr1 (fun h01v=>by dsimp [M] at h01v ⊢;omega) fun h01v h01'=>by
   dsimp [M] at h01v
   exact go2 ht0 ht1 d32 (fun ht2 _=>k02 hs0 ht2 h01' hr2 fun h02v=>by dsimp [M] at h02v;omega) (fun ht2 ht3=>r0_k hs0 ht0 ht1 ht2 ht3 h00 h01' hr2 hr3 (fun h02v=>by dsimp [M] at h02v ⊢;omega) (fun _ _=>rfl) fun h02v h03v ht4 hr0=>by
    dsimp [M] at h02v h03v
    exact go3 hs0 t3 (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1k0 hs1 ht0 hr0 hlt (by dsimp [M];omega)) (fun hs1=>r1s hs1 ht4 hr0 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun e0 e1 e2 hlt1=>by dsimp [M] at e0 e1 e2 hlt1 ⊢;omega) fun e0 e1 e2 hlt1 hr1=>by
     dsimp [M] at e0 e1 e2 hlt1
     exact go2 hs0 hs1 d32 (fun hs2 _=>r2k0 hs2 ht0 hr0 hr1 hlt (by dsimp [M];omega)) (fun hs2 hs3=>r2ac 1 0 3 2 1 0 hs2 hs3 ht4 hr0 hr1 hlt (by dsimp [M];omega) (by dsimp [M];omega) (by dsimp [M];omega) (fun f0 f1 f2 hlt2=>by dsimp [M] at f0 f1 f2 hlt2 ⊢;exact ⟨by omega,rfl,by omega,by omega,by omega⟩)))))
private lemma R8_adm {x:Fin 6→ℕ}
 (hx0 : 0 < x 0) (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
 (hd1 : x 3+x 4 ≤ x 1+x 2) (hd2 : x 3+x 5 ≤ x 0+x 2) (hd3 : x 4+x 5 ≤ x 0+x 1)
 (hc3 : x 3=0→x 4=x 1∧x 5=x 0)
 (hc4 : x 4=0→x 1 ≤ x 3∧x 3 ≤ x 2∧x 0 ≤ x 5∧x 5 ≤ x 1∧(x 5=x 0→x 3=x 2))
 (hc5 : x 5=0→x 0 ≤ x 3∧x 3 ≤ x 2∧x 0 ≤ x 4∧x 4 ≤ x 1∧(x 3=x 0→x 4=x 1→x 2 ≤ x 0+x 1))
 (hcd1 : x 3+x 4=x 1+x 2→x 1 ≤ x 3∧x 1 ≤ x 4)
 (hcd2 : x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5)
 (hcd3 : x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5)
 :Admissible x:=by
 have hp:P8 x:=⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3⟩
 refine ⟨hd1,hd2,hd3,fun s t hlt=>?_⟩
 rw [Mx_eq_M] at hlt
 have h00:M x (s 0) (t 0)=M x 0 0:=by have:=flat_lt_00 hlt;change M x (s 0) (t 0)≤0 at this;change M x (s 0) (t 0)=0;omega
 rcases fin4_cases (s 0) with hs0|hs0|hs0|hs0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · exact row0_eq_of_strict hx0 hx01 hx12 hs0 ht0 hlt
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R8_1_1 hp hlt h00 hs0 ht0
   · exact R8_1_2 hp hlt h00 hs0 ht0
   · exact R8_1_3 hp hlt h00 hs0 ht0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R8_2_1 hp hlt h00 hs0 ht0
   · exact R8_2_2 hp hlt h00 hs0 ht0
   · exact R8_2_3 hp hlt h00 hs0 ht0
 · rcases fin4_cases (t 0) with ht0|ht0|ht0|ht0
   · have hv:=h00;rw [hs0,ht0] at hv;dsimp [M] at hv;omega
   · exact R8_3_1 hp hlt h00 hs0 ht0
   · exact R8_3_2 hp hlt h00 hs0 ht0
   · exact R8_3_3 hp hlt h00 hs0 ht0
private def R1Cond (x : Fin 6→ℕ) : Prop :=
  x 0=0∧x 1=0∧x 2=0∧x 3=0∧x 4=0∧x 5=0
private def R2Cond (x : Fin 6→ℕ) : Prop :=
  x 0=0∧x 1=0∧0 < x 2∧x 3=x 2∧x 4=0∧x 5=0
private def R3Cond (x : Fin 6→ℕ) : Prop :=
  x 0=0∧0 < x 1∧x 1 < x 2 ∧
  x 3+x 4 ≤ x 1+x 2∧x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
  0 < x 3∧(0 < x 4∨(0 < x 5∧(x 1 < x 3∨(x 1=x 3∧x 5=x 1)))∨(x 5=0∧x 3=x 2))
private def R4Cond (x : Fin 6→ℕ) : Prop :=
  x 0=0∧0 < x 1∧x 1=x 2 ∧
  x 3+x 4 ≤ x 1+x 2∧x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
  ((0 < x 3∧(x 3 < x 4∨(x 3=x 4∧x 0+x 2 ≤ x 3+2*x 5)))∨(x 3=0∧x 4=x 1∧x 5=0))
private def R5Cond (x : Fin 6→ℕ) : Prop :=
  0 < x 0∧x 0=x 1∧x 1=x 2 ∧
  x 3+x 4 ≤ x 1+x 2∧x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
  x 1+x 2 ≤ 2*x 3+x 4∧x 1+x 2 ≤ x 3+2*x 4 ∧
  x 1+x 2+x 5 ≤ x 0+x 2+x 4∧x 1+x 2 ≤ x 3+x 4+x 5∧x 1+x 2+x 5 ≤ x 0+x 1+x 3 ∧
  x 3 ≤ x 4∧(x 3=x 4→x 0+x 2 ≤ x 3+2*x 5) ∧
  (x 1+x 5=x 0+x 4→x 4 ≤ x 5) ∧
  (x 1+x 2=2*x 3+x 4→2*x 3+x 5 ≤ x 0+x 2) ∧
  (x 1+x 2+x 5=x 0+x 1+x 3→x 3 ≤ x 5) ∧
  (x 3+x 4=x 1+x 2→x 0 ≤ x 3∧x 0 ≤ x 4)
private def R6Cond (x : Fin 6→ℕ) : Prop :=
  0 < x 0∧x 0=x 1∧x 1 < x 2 ∧
  x 3+x 4 ≤ x 1+x 2∧x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
  0 < x 3∧0 < x 4 ∧
  x 1+x 2 ≤ 2*x 3+x 4 ∧
  (x 1+x 2=2*x 3+x 4→2*x 3+x 5 ≤ x 0+x 2) ∧
  x 1+x 2+x 5 ≤ x 0+x 2+x 4 ∧
  (x 1+x 5=x 0+x 4→x 4 ≤ x 5) ∧
  (x 3+x 4=x 1+x 2→x 0 ≤ x 3∧x 0 ≤ x 4) ∧
  (x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5) ∧
  (x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5) ∧
  (x 5=0→x 0 ≤ x 3∧x 0 ≤ x 4∧x 3 ≤ x 2∧x 4 ≤ x 1 ∧
    (x 4=x 0→x 4+x 5=x 1→x 1+x 2 ≤ x 0+x 3+x 4) ∧
    (x 3=x 0→x 3+x 5=x 2→x 1+x 2 ≤ x 0+x 3+x 4))
private def R7Cond (x : Fin 6→ℕ) : Prop :=
  0 < x 0∧x 0 < x 1∧x 1=x 2 ∧
  x 3+x 4 ≤ x 1+x 2∧x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
  0 < x 4 ∧
  (x 3 < x 4∨(x 3=x 4∧x 0+x 2 ≤ x 3+2*x 5)) ∧
  (x 3=0→x 4+x 5=x 0+x 1∧x 0 ≤ x 5∧x 1 ≤ x 4) ∧
  (x 5=0→x 0 ≤ x 3∧x 0 ≤ x 4∧x 3 ≤ x 2∧x 4 ≤ x 1 ∧
    (x 3=x 0→x 4+x 5=x 1→x 1+x 2 ≤ x 3+2*x 4)) ∧
  (x 3+x 4=x 1+x 2→x 1 ≤ x 3∧x 1 ≤ x 4∧x 0+x 2 ≤ x 3+2*x 5) ∧
  (x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5) ∧
  (x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5)
private def R8Cond (x : Fin 6→ℕ) : Prop :=
  0 < x 0∧x 0 < x 1∧x 1 < x 2 ∧
  x 3+x 4 ≤ x 1+x 2∧x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
  (x 3=0→x 4=x 1∧x 5=x 0) ∧
  (x 4=0→x 1 ≤ x 3∧x 3 ≤ x 2∧x 0 ≤ x 5∧x 5 ≤ x 1∧(x 5=x 0→x 3=x 2)) ∧
  (x 5=0→x 0 ≤ x 3∧x 3 ≤ x 2∧x 0 ≤ x 4∧x 4 ≤ x 1∧(x 3=x 0→x 4=x 1→x 2 ≤ x 0+x 1)) ∧
  (x 3+x 4=x 1+x 2→x 1 ≤ x 3∧x 1 ≤ x 4) ∧
  (x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5) ∧
  (x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5) ∧
  (x 3=0∨x 4=0∨x 5=0∨x 3+x 4=x 1+x 2∨x 3+x 5=x 0+x 2∨x 4+x 5=x 0+x 1)
private def Regular (x : Fin 6→ℕ) : Prop :=
  0 < x 0∧x 0 < x 1∧x 1 < x 2∧0 < x 3∧0 < x 4∧0 < x 5 ∧
  x 3+x 4 < x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5 < x 0+x 1
private def ValidB (x : Fin 6→ℕ) : Prop :=
  R1Cond x∨R2Cond x∨R3Cond x∨R4Cond x∨R5Cond x∨R6Cond x∨R7Cond x∨R8Cond x
private def fn4 (a b c d : Fin 4) : Fin 4→Fin 4
  | 0 => a | 1 => b | 2 => c | 3 => d
private lemma o6 {A B C D E F G E0 E1 E2 E3 E4:Prop}
 (h:A∨E0∧(B∨E1∧(C∨E2∧(D∨E3∧(E∨E4∧F))))):
 A∨E0∧(B∨E1∧(C∨E2∧(D∨E3∧(E∨E4∧(F∨G))))):=by
 rcases h with h0|⟨e0,h1|⟨e1,h2|⟨e2,h3|⟨e3,h4|⟨e4,h5⟩⟩⟩⟩⟩
 · exact Or.inl h0
 · exact Or.inr ⟨e0,Or.inl h1⟩
 · exact Or.inr ⟨e0,Or.inr ⟨e1,Or.inl h2⟩⟩
 · exact Or.inr ⟨e0,Or.inr ⟨e1,Or.inr ⟨e2,Or.inl h3⟩⟩⟩
 · exact Or.inr ⟨e0,Or.inr ⟨e1,Or.inr ⟨e2,Or.inr ⟨e3,Or.inl h4⟩⟩⟩⟩
 · exact Or.inr ⟨e0,Or.inr ⟨e1,Or.inr ⟨e2,Or.inr ⟨e3,Or.inr ⟨e4,Or.inl h5⟩⟩⟩⟩⟩
private lemma tri6 {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5:ℕ}
 (hnot:¬(b0<a0∨b0=a0∧(b1<a1∨b1=a1∧(b2<a2∨b2=a2∧(b3<a3∨b3=a3∧(b4<a4∨b4=a4∧(b5<a5))))))):
 a0<b0∨(b0=a0∧a1<b1)∨(b0=a0∧b1=a1∧a2<b2)∨(b0=a0∧b1=a1∧b2=a2∧a3<b3)∨
 (b0=a0∧b1=a1∧b2=a2∧b3=a3∧a4<b4)∨(b0=a0∧b1=a1∧b2=a2∧b3=a3∧b4=a4∧a5≤b5):=by
 rcases Nat.lt_trichotomy b0 a0 with h0|e0|h0
 · exact absurd (Or.inl h0) hnot
 · rcases Nat.lt_trichotomy b1 a1 with h1|e1|h1
   · exact absurd (Or.inr ⟨e0,Or.inl h1⟩) hnot
   · rcases Nat.lt_trichotomy b2 a2 with h2|e2|h2
     · exact absurd (Or.inr ⟨e0,Or.inr ⟨e1,Or.inl h2⟩⟩) hnot
     · rcases Nat.lt_trichotomy b3 a3 with h3|e3|h3
       · exact absurd (Or.inr ⟨e0,Or.inr ⟨e1,Or.inr ⟨e2,Or.inl h3⟩⟩⟩) hnot
       · rcases Nat.lt_trichotomy b4 a4 with h4|e4|h4
         · exact absurd (Or.inr ⟨e0,Or.inr ⟨e1,Or.inr ⟨e2,Or.inr ⟨e3,Or.inl h4⟩⟩⟩⟩) hnot
         · have hle5:a5≤b5:=by by_contra! hlt5;exact hnot (Or.inr ⟨e0,Or.inr ⟨e1,Or.inr ⟨e2,Or.inr ⟨e3,Or.inr ⟨e4,hlt5⟩⟩⟩⟩⟩)
           exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e0,e1,e2,e3,e4,hle5⟩))))
         · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,e3,h4⟩))))
       · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,h3⟩)))
     · exact Or.inr (Or.inr (Or.inl ⟨e0,e1,h2⟩))
   · exact Or.inr (Or.inl ⟨e0,h1⟩)
 · exact Or.inl h0
private lemma w_step {x:Fin 6→ℕ} (h:Admissible x) (s t:Equiv.Perm (Fin 4)) {P Q:Prop}
 (hp:P→OMA.S_oeis_a052281.flat (fun i j=>M x (s i) (t j))<OMA.S_oeis_a052281.flat (M x))
 (htri:¬P→Q):Q:=htri (fun p=>h.2.2.2 s t (by rw [Mx_eq_M];exact hp p))
private lemma w_conj12 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    x 0 < x 1∨(x 1=x 0∧x 1 < x 0)∨(x 1=x 0∧x 0=x 1∧x 0 < x 1)∨(x 1=x 0∧x 0=x 1∧x 1=x 0∧d11 < d22)∨(x 1=x 0∧x 0=x 1∧x 1=x 0∧d22=d11∧x 4 < x 5)∨(x 1=x 0∧x 0=x 1∧x 1=x 0∧d22=d11∧x 5=x 4∧x 1 ≤ x 0):=by
  exact w_step h (perm4 (fn4 0 2 1 3) (fn4 0 2 1 3) (by decide) (by decide)) (perm4 (fn4 0 2 1 3) (fn4 0 2 1 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_conj13 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    x 0 < x 2∨(x 2=x 0∧x 2 < x 0)∨(x 2=x 0∧x 0=x 2∧x 0 < x 2)∨(x 2=x 0∧x 0=x 2∧x 2=x 0∧d11 < d33)∨(x 2=x 0∧x 0=x 2∧x 2=x 0∧d33=d11∧x 3 < x 5)∨(x 2=x 0∧x 0=x 2∧x 2=x 0∧d33=d11∧x 5=x 3∧x 3 ≤ x 5):=by
  exact w_step h (perm4 (fn4 0 3 2 1) (fn4 0 3 2 1) (by decide) (by decide)) (perm4 (fn4 0 3 2 1) (fn4 0 3 2 1) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_d11_0_a {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < d11∨(d11=0∧x 1 < x 3)∨(d11=0∧x 3=x 1∧x 2 < x 4)∨(d11=0∧x 3=x 1∧x 4=x 2∧d11 < 0)∨(d11=0∧x 3=x 1∧x 4=x 2∧0=d11∧x 3 < x 1)∨(d11=0∧x 3=x 1∧x 4=x 2∧0=d11∧x 1=x 3∧x 4 ≤ x 2):=by
  exact w_step h (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_d11_0_b {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < d11∨(d11=0∧x 1 < x 4)∨(d11=0∧x 4=x 1∧x 2 < x 3)∨(d11=0∧x 4=x 1∧x 3=x 2∧d11 < 0)∨(d11=0∧x 4=x 1∧x 3=x 2∧0=d11∧x 3 < x 2)∨(d11=0∧x 4=x 1∧x 3=x 2∧0=d11∧x 2=x 3∧x 4 ≤ x 1):=by
  exact w_step h (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (perm4 (fn4 1 0 3 2) (fn4 1 0 3 2) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_d22_0_b {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < d22∨(d22=0∧x 0 < x 3)∨(d22=0∧x 3=x 0∧x 2 < x 5)∨(d22=0∧x 3=x 0∧x 5=x 2∧x 0 < x 1)∨(d22=0∧x 3=x 0∧x 5=x 2∧x 1=x 0∧d11 < x 0)∨(d22=0∧x 3=x 0∧x 5=x 2∧x 1=x 0∧x 0=d11∧x 3 ≤ 0):=by
  exact w_step h (perm4 (fn4 2 0 1 3) (fn4 1 2 0 3) (by decide) (by decide)) (perm4 (fn4 2 1 0 3) (fn4 2 1 0 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_d22_0_c {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < d22∨(d22=0∧x 0 < x 5)∨(d22=0∧x 5=x 0∧x 2 < x 3)∨(d22=0∧x 5=x 0∧x 3=x 2∧x 0 < x 1)∨(d22=0∧x 5=x 0∧x 3=x 2∧x 1=x 0∧d11 < x 2)∨(d22=0∧x 5=x 0∧x 3=x 2∧x 1=x 0∧x 2=d11∧x 3 ≤ 0):=by
  exact w_step h (perm4 (fn4 2 0 1 3) (fn4 1 2 0 3) (by decide) (by decide)) (perm4 (fn4 2 3 0 1) (fn4 2 3 0 1) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_d33_0_a {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < d33∨(d33=0∧x 0 < x 4)∨(d33=0∧x 4=x 0∧x 1 < x 2)∨(d33=0∧x 4=x 0∧x 2=x 1∧x 2 < x 5)∨(d33=0∧x 4=x 0∧x 2=x 1∧x 5=x 2∧x 0 < x 2)∨(d33=0∧x 4=x 0∧x 2=x 1∧x 5=x 2∧x 2=x 0∧d11 ≤ x 0):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 3 1 0 2) (fn4 2 1 3 0) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_d33_0_b {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < d33∨(d33=0∧x 0 < x 5)∨(d33=0∧x 5=x 0∧x 1 < x 2)∨(d33=0∧x 5=x 0∧x 2=x 1∧x 2 < x 4)∨(d33=0∧x 5=x 0∧x 2=x 1∧x 4=x 2∧x 0 < x 2)∨(d33=0∧x 5=x 0∧x 2=x 1∧x 4=x 2∧x 2=x 0∧d11 ≤ x 1):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 3 2 0 1) (fn4 2 3 1 0) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_r5_d11_x5 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    x 0 < x 2∨(x 2=x 0∧x 2 < x 0)∨(x 2=x 0∧x 0=x 2∧x 0 < x 1)∨(x 2=x 0∧x 0=x 2∧x 1=x 0∧d11 < x 5)∨(x 2=x 0∧x 0=x 2∧x 1=x 0∧x 5=d11∧x 3 < d22)∨(x 2=x 0∧x 0=x 2∧x 1=x 0∧x 5=d11∧d22=x 3∧x 4 ≤ x 3):=by
  exact w_step h (perm4 (fn4 0 2 3 1) (fn4 0 3 1 2) (by decide) (by decide)) (perm4 (fn4 0 3 2 1) (fn4 0 3 2 1) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_swap12 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    x 0 < x 1∨(x 1=x 0∧x 1 < x 0)∨(x 1=x 0∧x 0=x 1∧d11 < x 3)∨(x 1=x 0∧x 0=x 1∧x 3=d11∧x 3 < d11)∨(x 1=x 0∧x 0=x 1∧x 3=d11∧d11=x 3∧x 3 < d22)∨(x 1=x 0∧x 0=x 1∧x 3=d11∧d11=x 3∧d22=x 3∧d22 ≤ x 3):=by
  exact w_step h (perm4 (fn4 0 1 2 3) (fn4 0 1 2 3) (by decide) (by decide)) (perm4 (fn4 0 2 1 3) (fn4 0 2 1 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_swap23 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    x 1 < x 2∨(x 2=x 1∧x 2 < x 1)∨(x 2=x 1∧x 1=x 2∧x 3 < x 4)∨(x 2=x 1∧x 1=x 2∧x 4=x 3∧x 4 < x 3)∨(x 2=x 1∧x 1=x 2∧x 4=x 3∧x 3=x 4∧d22 < x 5)∨(x 2=x 1∧x 1=x 2∧x 4=x 3∧x 3=x 4∧x 5=d22∧x 5 ≤ d22):=by
  exact w_step h (perm4 (fn4 0 1 2 3) (fn4 0 1 2 3) (by decide) (by decide)) (perm4 (fn4 0 1 3 2) (fn4 0 1 3 2) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x3_0_a {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 3∨(x 3=0∧x 1 < d11)∨(x 3=0∧d11=x 1∧x 2 < x 4)∨(x 3=0∧d11=x 1∧x 4=x 2∧x 0 < x 1)∨(x 3=0∧d11=x 1∧x 4=x 2∧x 1=x 0∧d11 < 0)∨(x 3=0∧d11=x 1∧x 4=x 2∧x 1=x 0∧0=d11∧x 3 ≤ x 0):=by
  exact w_step h (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (perm4 (fn4 2 0 1 3) (fn4 1 2 0 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x3_0_b {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 3∨(x 3=0∧x 1 < x 4)∨(x 3=0∧x 4=x 1∧x 2 < d11)∨(x 3=0∧x 4=x 1∧d11=x 2∧x 0 < x 1)∨(x 3=0∧x 4=x 1∧d11=x 2∧x 1=x 0∧d11 < 0)∨(x 3=0∧x 4=x 1∧d11=x 2∧x 1=x 0∧0=d11∧x 3 ≤ x 2):=by
  exact w_step h (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (perm4 (fn4 2 0 3 1) (fn4 1 3 0 2) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x3_0_r02 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 0∨(x 0=0∧x 0 < 0)∨(x 0=0∧0=x 0∧x 0 < x 3)∨(x 0=0∧0=x 0∧x 3=x 0∧d11 < x 1)∨(x 0=0∧0=x 0∧x 3=x 0∧x 1=d11∧x 3 < d22)∨(x 0=0∧0=x 0∧x 3=x 0∧x 1=d11∧d22=x 3∧x 4 ≤ x 5):=by
  exact w_step h (perm4 (fn4 0 2 1 3) (fn4 0 2 1 3) (by decide) (by decide)) (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x3_0_r2c {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 3∨(x 3=0∧x 0 < x 5)∨(x 3=0∧x 5=x 0∧x 2 < d22)∨(x 3=0∧x 5=x 0∧d22=x 2∧d11 < x 2)∨(x 3=0∧x 5=x 0∧d22=x 2∧x 2=d11∧x 3 < 0)∨(x 3=0∧x 5=x 0∧d22=x 2∧x 2=d11∧0=x 3∧x 4 ≤ x 1):=by
  exact w_step h (perm4 (fn4 2 0 1 3) (fn4 1 2 0 3) (by decide) (by decide)) (perm4 (fn4 1 3 0 2) (fn4 2 0 3 1) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x4_0_a {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 4∨(x 4=0∧x 1 < d11)∨(x 4=0∧d11=x 1∧x 2 < x 3)∨(x 4=0∧d11=x 1∧x 3=x 2∧x 0 < x 2)∨(x 4=0∧d11=x 1∧x 3=x 2∧x 2=x 0∧d11 < 0)∨(x 4=0∧d11=x 1∧x 3=x 2∧x 2=x 0∧0=d11∧x 3 ≤ x 0):=by
  exact w_step h (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x4_0_b {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 4∨(x 4=0∧x 1 < x 3)∨(x 4=0∧x 3=x 1∧x 2 < d11)∨(x 4=0∧x 3=x 1∧d11=x 2∧x 0 < x 2)∨(x 4=0∧x 3=x 1∧d11=x 2∧x 2=x 0∧d11 < 0)∨(x 4=0∧x 3=x 1∧d11=x 2∧x 2=x 0∧0=d11∧x 3 ≤ x 1):=by
  exact w_step h (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (perm4 (fn4 3 0 2 1) (fn4 1 3 2 0) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x4_0_r03 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 0∨(x 0=0∧x 0 < 0)∨(x 0=0∧0=x 0∧x 0 < x 4)∨(x 0=0∧0=x 0∧x 4=x 0∧d11 < x 2)∨(x 0=0∧0=x 0∧x 4=x 0∧x 2=d11∧x 3 < x 5)∨(x 0=0∧0=x 0∧x 4=x 0∧x 2=d11∧x 5=x 3∧x 4 ≤ d33):=by
  exact w_step h (perm4 (fn4 0 3 1 2) (fn4 0 2 3 1) (by decide) (by decide)) (perm4 (fn4 1 0 2 3) (fn4 1 0 2 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x4_0_r3b {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 4∨(x 4=0∧x 0 < x 5)∨(x 4=0∧x 5=x 0∧x 1 < x 2)∨(x 4=0∧x 5=x 0∧x 2=x 1∧x 2 < d33)∨(x 4=0∧x 5=x 0∧x 2=x 1∧d33=x 2∧d11 < x 1)∨(x 4=0∧x 5=x 0∧x 2=x 1∧d33=x 2∧x 1=d11∧x 3 ≤ 0):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 1 2 0 3) (fn4 2 0 1 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x4_0_r3c {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 4∨(x 4=0∧x 0 < d33)∨(x 4=0∧d33=x 0∧x 1 < x 2)∨(x 4=0∧d33=x 0∧x 2=x 1∧x 2 < x 5)∨(x 4=0∧d33=x 0∧x 2=x 1∧x 5=x 2∧d11 < x 2)∨(x 4=0∧d33=x 0∧x 2=x 1∧x 5=x 2∧x 2=d11∧x 3 ≤ 0):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 1 3 0 2) (fn4 2 0 3 1) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x4_0_tie {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 4∨(x 4=0∧x 0 < x 5)∨(x 4=0∧x 5=x 0∧x 1 < d33)∨(x 4=0∧x 5=x 0∧d33=x 1∧d11 < x 1)∨(x 4=0∧x 5=x 0∧d33=x 1∧x 1=d11∧x 3 < x 2)∨(x 4=0∧x 5=x 0∧d33=x 1∧x 1=d11∧x 2=x 3∧x 4 ≤ 0):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 1 2 3 0) (fn4 3 0 1 2) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x5_0_a {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 5∨(x 5=0∧x 0 < x 3)∨(x 5=0∧x 3=x 0∧x 2 < d22)∨(x 5=0∧x 3=x 0∧d22=x 2∧x 0 < x 2)∨(x 5=0∧x 3=x 0∧d22=x 2∧x 2=x 0∧d11 < x 0)∨(x 5=0∧x 3=x 0∧d22=x 2∧x 2=x 0∧x 0=d11∧x 3 ≤ 0):=by
  exact w_step h (perm4 (fn4 2 0 1 3) (fn4 1 2 0 3) (by decide) (by decide)) (perm4 (fn4 3 1 0 2) (fn4 2 1 3 0) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x5_0_b {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 5∨(x 5=0∧x 0 < d22)∨(x 5=0∧d22=x 0∧x 2 < x 3)∨(x 5=0∧d22=x 0∧x 3=x 2∧x 0 < x 2)∨(x 5=0∧d22=x 0∧x 3=x 2∧x 2=x 0∧d11 < x 1)∨(x 5=0∧d22=x 0∧x 3=x 2∧x 2=x 0∧x 1=d11∧x 3 ≤ 0):=by
  exact w_step h (perm4 (fn4 2 0 1 3) (fn4 1 2 0 3) (by decide) (by decide)) (perm4 (fn4 3 2 0 1) (fn4 2 3 1 0) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x5_0_c {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 5∨(x 5=0∧x 0 < x 4)∨(x 5=0∧x 4=x 0∧x 1 < x 2)∨(x 5=0∧x 4=x 0∧x 2=x 1∧x 2 < d33)∨(x 5=0∧x 4=x 0∧x 2=x 1∧d33=x 2∧x 0 < x 1)∨(x 5=0∧x 4=x 0∧x 2=x 1∧d33=x 2∧x 1=x 0∧d11 ≤ x 0):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 2 1 0 3) (fn4 2 1 0 3) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x5_0_d {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 5∨(x 5=0∧x 0 < d33)∨(x 5=0∧d33=x 0∧x 1 < x 2)∨(x 5=0∧d33=x 0∧x 2=x 1∧x 2 < x 4)∨(x 5=0∧d33=x 0∧x 2=x 1∧x 4=x 2∧x 0 < x 1)∨(x 5=0∧d33=x 0∧x 2=x 1∧x 4=x 2∧x 1=x 0∧d11 ≤ x 2):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 2 3 0 1) (fn4 2 3 0 1) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x5_0_t1 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 5∨(x 5=0∧x 0 < x 3)∨(x 5=0∧x 3=x 0∧x 2 < d22)∨(x 5=0∧x 3=x 0∧d22=x 2∧x 0 < d33)∨(x 5=0∧x 3=x 0∧d22=x 2∧d33=x 0∧d11 < x 4)∨(x 5=0∧x 3=x 0∧d22=x 2∧d33=x 0∧x 4=d11∧x 3 ≤ x 2):=by
  exact w_step h (perm4 (fn4 2 3 0 1) (fn4 2 3 0 1) (by decide) (by decide)) (perm4 (fn4 3 1 0 2) (fn4 2 1 3 0) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma w_x5_0_t2 {x : Fin 6→ℕ} (h : Admissible x) (d11 d22 d33 : ℕ)
    (hd11 : x 1+x 2 - (x 3+x 4)=d11)
    (hd22 : x 0+x 2 - (x 3+x 5)=d22)
    (hd33 : x 0+x 1 - (x 4+x 5)=d33) :
    0 < x 5∨(x 5=0∧x 0 < x 4)∨(x 5=0∧x 4=x 0∧x 1 < d33)∨(x 5=0∧x 4=x 0∧d33=x 1∧x 0 < x 1)∨(x 5=0∧x 4=x 0∧d33=x 1∧x 1=x 0∧d11 < x 0)∨(x 5=0∧x 4=x 0∧d33=x 1∧x 1=x 0∧x 0=d11∧x 3 ≤ x 2):=by
  exact w_step h (perm4 (fn4 3 0 1 2) (fn4 1 2 3 0) (by decide) (by decide)) (perm4 (fn4 2 1 3 0) (fn4 3 1 0 2) (by decide) (by decide)) (fun hlt=>by rw [flat_literal,flat_literal];simp only [perm4,Equiv.coe_fn_mk,fn4,M,hd11,hd22,hd33,List.cons_lt_cons_self,List.cons_lt_cons_iff];exact o6 hlt) tri6
private lemma valid_to_adm {x : Fin 6→ℕ} (h : ValidB x) : Admissible x∧¬ Regular x:=by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rcases h1 with ⟨hx0,hx1,hx2,hx3,hx4,hx5⟩
    exact ⟨R1_adm hx0 hx1 hx2 (by omega) (by omega) (by omega),fun ⟨_,_,_,_,_,_,_,_,_⟩ => by omega⟩
  · rcases h2 with ⟨hx0,hx1,hx2,hx3,hx4,hx5⟩
    exact ⟨R2_adm hx0 hx1 hx2 hx3 hx4 hx5,fun ⟨_,_,_,_,_,_,_,_,_⟩ => by omega⟩
  · rcases h3 with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hm⟩
    exact ⟨R3_adm hx0 hx1 hx12 hd1 hd2 hd3 hx3 hm,fun ⟨_,_,_,_,_,_,_,_,_⟩ => by omega⟩
  · rcases h4 with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hm⟩
    have hm' : (0 < x 3∧(x 3 < x 4∨(x 3=x 4∧x 0+x 2 - (x 3+x 5) ≤ x 5)))∨(x 3=0∧x 4=x 1∧x 5=0):=by
      rcases hm with ⟨ha,hb | ⟨hc,hd⟩⟩ | hb
      · exact Or.inl ⟨ha,Or.inl hb⟩
      · exact Or.inl ⟨ha,Or.inr ⟨hc,by omega⟩⟩
      · exact Or.inr hb
    exact ⟨R4_adm hx0 hx1 hx12 hd1 hd2 hd3 hm',fun ⟨_,_,_,_,_,_,_,_,_⟩ => by omega⟩
  · rcases h5 with ⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩
    exact ⟨R5_adm hx0 hx01 hx12 hd1 hd2 hd3 h1 h2 h3 h4 h5' h6 h7 h8 h9 h10 h11,fun ⟨_,_,_,_,_,_,_,_,_⟩ => by omega⟩
  · rcases h6 with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩
    exact ⟨R6_adm hx0 hx01 hx12 hd1 hd2 hd3 hx3 hx4 h1 h2 h3 h4 hc1 hc2 hc3 hc5,fun ⟨_,_,_,_,_,_,_,_,_⟩ => by omega⟩
  · rcases h7 with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩
    exact ⟨R7_adm hx0 hx01 hx12 hd1 hd2 hd3 hx4 h1 hc3 hc5 hcd1 hcd2 hcd3,fun ⟨_,_,_,_,_,_,_,_,_⟩ => by omega⟩
  · rcases h8 with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3,hbd⟩
    exact ⟨R8_adm hx0 hx01 hx12 hd1 hd2 hd3 hc3 hc4 hc5 hcd1 hcd2 hcd3,fun ⟨_,_,_,_,_,_,ha,hb,hc⟩ => by omega⟩
private lemma adm_to_valid {x : Fin 6→ℕ} (h : Admissible x) (hnr : ¬ Regular x) : ValidB x:=by
  have hx01 : x 0 ≤ x 1:=adm_x0_le_x1 h
  have hx12 : x 1 ≤ x 2:=adm_x1_le_x2 h
  have hd1 : x 3+x 4 ≤ x 1+x 2:=h.1
  have hd2 : x 3+x 5 ≤ x 0+x 2:=h.2.1
  have hd3 : x 4+x 5 ≤ x 0+x 1:=h.2.2.1
  let d11:=x 1+x 2 - (x 3+x 4)
  let d22:=x 0+x 2 - (x 3+x 5)
  let d33:=x 0+x 1 - (x 4+x 5)
  have ed11 : d11+x 3+x 4=x 1+x 2:=by dsimp [d11];omega
  have ed22 : d22+x 3+x 5=x 0+x 2:=by dsimp [d22];omega
  have ed33 : d33+x 4+x 5=x 0+x 1:=by dsimp [d33];omega
  by_cases hx0z : x 0=0
  · by_cases hx1z : x 1=0
    · by_cases hx2z : x 2=0
      · exact Or.inl ⟨hx0z,hx1z,hx2z,by omega,by omega,by omega⟩
      · have hw:=w_x4_0_tie h d11 d22 d33 rfl rfl rfl
        have hpos : 0 < x 2:=by omega
        exact Or.inr (Or.inl ⟨hx0z,hx1z,hpos,by omega,by omega,by omega⟩)
    · have hx1pos : 0 < x 1:=by omega
      rcases Nat.lt_or_eq_of_le hx12 with hx12lt | hx12eq
      · have hx3pos : 0 < x 3:=by
          have hw:=w_x3_0_r02 h d11 d22 d33 rfl rfl rfl
          omega
        have hmain : 0 < x 4∨(0 < x 5∧(x 1 < x 3∨(x 1=x 3∧x 5=x 1)))∨(x 5=0∧x 3=x 2):=by
          have hw1:=w_x4_0_r03 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x4_0_tie h d11 d22 d33 rfl rfl rfl
          omega
        exact Or.inr (Or.inr (Or.inl ⟨hx0z,hx1pos,hx12lt,hd1,hd2,hd3,hx3pos,hmain⟩))
      · have hmain : (0 < x 3∧(x 3 < x 4∨(x 3=x 4∧x 0+x 2 ≤ x 3+2*x 5)))∨(x 3=0∧x 4=x 1∧x 5=0):=by
          have hw1:=w_swap23 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x3_0_b h d11 d22 d33 rfl rfl rfl
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0z,hx1pos,hx12eq,hd1,hd2,hd3,hmain⟩)))
  · have hx0pos : 0 < x 0:=by omega
    rcases Nat.lt_or_eq_of_le hx01 with hx01lt | hx01eq
    · rcases Nat.lt_or_eq_of_le hx12 with hx12lt | hx12eq
      · -- Case 8
        have hc3 : x 3=0→x 4=x 1∧x 5=x 0:=by
          intro h3z
          have hw1:=w_x3_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x3_0_r2c h d11 d22 d33 rfl rfl rfl
          omega
        have hc4 : x 4=0→x 1 ≤ x 3∧x 3 ≤ x 2∧x 0 ≤ x 5∧x 5 ≤ x 1∧(x 5=x 0→x 3=x 2):=by
          intro h4z
          have hw1:=w_x4_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x4_0_tie h d11 d22 d33 rfl rfl rfl
          have hw3:=w_x4_0_r3c h d11 d22 d33 rfl rfl rfl
          omega
        have hc5 : x 5=0→x 0 ≤ x 3∧x 3 ≤ x 2∧x 0 ≤ x 4∧x 4 ≤ x 1∧(x 3=x 0→x 4=x 1→x 2 ≤ x 0+x 1):=by
          intro h5z
          have hw1:=w_x5_0_c h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x5_0_d h d11 d22 d33 rfl rfl rfl
          have hw3:=w_x5_0_t1 h d11 d22 d33 rfl rfl rfl
          have hw4:=w_x5_0_b h d11 d22 d33 rfl rfl rfl
          omega
        have hcd1 : x 3+x 4=x 1+x 2→x 1 ≤ x 3∧x 1 ≤ x 4:=by
          intro heq
          have hw1:=w_d11_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d11_0_a h d11 d22 d33 rfl rfl rfl
          omega
        have hcd2 : x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5:=by
          intro heq
          have hw1:=w_d22_0_c h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d22_0_b h d11 d22 d33 rfl rfl rfl
          omega
        have hcd3 : x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5:=by
          intro heq
          have hw1:=w_d33_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d33_0_a h d11 d22 d33 rfl rfl rfl
          omega
        have hbd : x 3=0∨x 4=0∨x 5=0∨x 3+x 4=x 1+x 2∨x 3+x 5=x 0+x 2∨x 4+x 5=x 0+x 1:=by
          by_contra! hnot
          apply hnr
          exact ⟨hx0pos,hx01lt,hx12lt,by omega,by omega,by omega,by omega,by omega,by omega⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx0pos,hx01lt,hx12lt,hd1,hd2,hd3,hc3,hc4,hc5,hcd1,hcd2,hcd3,hbd⟩))))))
      · -- Case 7
        have hx4 : 0 < x 4:=by
          have hw1:=w_swap23 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x3_0_b h d11 d22 d33 rfl rfl rfl
          omega
        have h1 : x 3 < x 4∨(x 3=x 4∧x 0+x 2 ≤ x 3+2*x 5):=by
          have hw1:=w_swap23 h d11 d22 d33 rfl rfl rfl
          omega
        have hc3 : x 3=0→x 4+x 5=x 0+x 1∧x 0 ≤ x 5∧x 1 ≤ x 4:=by
          intro h3z
          have hw1:=w_x3_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x3_0_r2c h d11 d22 d33 rfl rfl rfl
          omega
        have hc5 : x 5=0→x 0 ≤ x 3∧x 0 ≤ x 4∧x 3 ≤ x 2∧x 4 ≤ x 1∧(x 3=x 0→x 4+x 5=x 1→x 1+x 2 ≤ x 3+2*x 4):=by
          intro h5z
          have hw1:=w_swap23 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x5_0_t1 h d11 d22 d33 rfl rfl rfl
          have hw3:=w_x5_0_d h d11 d22 d33 rfl rfl rfl
          omega
        have hcd1 : x 3+x 4=x 1+x 2→x 1 ≤ x 3∧x 1 ≤ x 4∧x 0+x 2 ≤ x 3+2*x 5:=by
          intro heq
          have hw1:=w_d11_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d11_0_a h d11 d22 d33 rfl rfl rfl
          omega
        have hcd2 : x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5:=by
          intro heq
          have hw1:=w_swap23 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d22_0_b h d11 d22 d33 rfl rfl rfl
          omega
        have hcd3 : x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5:=by
          intro heq
          have hw1:=w_d33_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d33_0_a h d11 d22 d33 rfl rfl rfl
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0pos,hx01lt,hx12eq,hd1,hd2,hd3,hx4,h1,hc3,hc5,hcd1,hcd2,hcd3⟩))))))
    · rcases Nat.lt_or_eq_of_le hx12 with hx12lt | hx12eq
      · -- Case 6
        have hx3 : 0 < x 3:=by
          have hw1:=w_swap12 h d11 d22 d33 rfl rfl rfl
          omega
        have hx4 : 0 < x 4:=by
          have hw1:=w_conj12 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x4_0_r3b h d11 d22 d33 rfl rfl rfl
          omega
        have h1 : x 1+x 2 ≤ 2*x 3+x 4:=by
          have hw1:=w_swap12 h d11 d22 d33 rfl rfl rfl
          omega
        have h2 : x 1+x 2=2*x 3+x 4→2*x 3+x 5 ≤ x 0+x 2:=by
          intro heq
          have hw1:=w_swap12 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_conj12 h d11 d22 d33 rfl rfl rfl
          omega
        have h3 : x 1+x 2+x 5 ≤ x 0+x 2+x 4:=by
          have hw1:=w_conj12 h d11 d22 d33 rfl rfl rfl
          omega
        have h4 : x 1+x 5=x 0+x 4→x 4 ≤ x 5:=by
          intro heq
          have hw1:=w_conj12 h d11 d22 d33 rfl rfl rfl
          omega
        have hc1 : x 3+x 4=x 1+x 2→x 0 ≤ x 3∧x 0 ≤ x 4:=by
          intro heq
          have hw1:=w_d11_0_b h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d11_0_a h d11 d22 d33 rfl rfl rfl
          omega
        have hc2 : x 3+x 5=x 0+x 2→x 0 ≤ x 3∧x 0 ≤ x 5:=by
          intro heq
          have hw1:=w_d22_0_c h d11 d22 d33 rfl rfl rfl
          have hw2:=w_conj12 h d11 d22 d33 rfl rfl rfl
          omega
        have hc3 : x 4+x 5=x 0+x 1→x 0 ≤ x 4∧x 0 ≤ x 5:=by
          intro heq
          have hw1:=w_swap12 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d33_0_b h d11 d22 d33 rfl rfl rfl
          have hw3:=w_conj12 h d11 d22 d33 rfl rfl rfl
          omega
        have hc5 : x 5=0→x 0 ≤ x 3∧x 0 ≤ x 4∧x 3 ≤ x 2∧x 4 ≤ x 1 ∧
            (x 4=x 0→x 4+x 5=x 1→x 1+x 2 ≤ x 0+x 3+x 4) ∧
            (x 3=x 0→x 3+x 5=x 2→x 1+x 2 ≤ x 0+x 3+x 4):=by
          intro h5z
          have hw1:=w_x5_0_t2 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_x5_0_d h d11 d22 d33 rfl rfl rfl
          have hw3:=w_x5_0_a h d11 d22 d33 rfl rfl rfl
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0pos,hx01eq,hx12lt,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩)))))
      · -- Case 5
        have h1 : x 1+x 2 ≤ 2*x 3+x 4:=by
          have hw1:=w_swap12 h d11 d22 d33 rfl rfl rfl;omega
        have h6 : x 3 ≤ x 4:=by
          have hw1:=w_swap23 h d11 d22 d33 rfl rfl rfl;omega
        have h2 : x 1+x 2 ≤ x 3+2*x 4:=by omega
        have h3 : x 1+x 2+x 5 ≤ x 0+x 2+x 4:=by
          have hw1:=w_conj12 h d11 d22 d33 rfl rfl rfl;omega
        have h4 : x 1+x 2 ≤ x 3+x 4+x 5:=by
          have hw1:=w_r5_d11_x5 h d11 d22 d33 rfl rfl rfl;omega
        have h5' : x 1+x 2+x 5 ≤ x 0+x 1+x 3:=by
          have hw1:=w_conj13 h d11 d22 d33 rfl rfl rfl;omega
        have h7 : x 3=x 4→x 0+x 2 ≤ x 3+2*x 5:=by
          intro heq;have hw1:=w_swap23 h d11 d22 d33 rfl rfl rfl;omega
        have h8 : x 1+x 5=x 0+x 4→x 4 ≤ x 5:=by
          intro heq;have hw1:=w_conj12 h d11 d22 d33 rfl rfl rfl;omega
        have h9 : x 1+x 2=2*x 3+x 4→2*x 3+x 5 ≤ x 0+x 2:=by
          intro heq
          have hw1:=w_swap12 h d11 d22 d33 rfl rfl rfl
          have hw2:=w_conj12 h d11 d22 d33 rfl rfl rfl
          omega
        have h10 : x 1+x 2+x 5=x 0+x 1+x 3→x 3 ≤ x 5:=by
          intro heq;have hw1:=w_conj13 h d11 d22 d33 rfl rfl rfl;omega
        have h11 : x 3+x 4=x 1+x 2→x 0 ≤ x 3∧x 0 ≤ x 4:=by
          intro heq
          have hw1:=w_d11_0_a h d11 d22 d33 rfl rfl rfl
          have hw2:=w_d11_0_b h d11 d22 d33 rfl rfl rfl
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0pos,hx01eq,hx12eq,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩))))
noncomputable section
private def vec6 (a b c d e f : ℕ) : Fin 6→ℕ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
@[simp] private lemma vec6_0 (a b c d e f : ℕ) : vec6 a b c d e f 0=a:=rfl
@[simp] private lemma vec6_1 (a b c d e f : ℕ) : vec6 a b c d e f 1=b:=rfl
@[simp] private lemma vec6_2 (a b c d e f : ℕ) : vec6 a b c d e f 2=c:=rfl
@[simp] private lemma vec6_3 (a b c d e f : ℕ) : vec6 a b c d e f 3=d:=rfl
@[simp] private lemma vec6_4 (a b c d e f : ℕ) : vec6 a b c d e f 4=e:=rfl
@[simp] private lemma vec6_5 (a b c d e f : ℕ) : vec6 a b c d e f 5=f:=rfl
private lemma coeff_G_eq (w k n : ℕ) :
    PC n (G w k)=if w ∣ n then (Nat.choose (n / w+k) k : ℤ) else 0:=by
  rw [G,PowerSeries.coeff_mk]
private lemma coeff_X_pow_G1 (c w k n : ℕ) (hw : 0 < w) :
    PC n (PX ^ c*G w k) =
      ∑ a ∈ ((rn n)).filter (fun a => w*a+c=n),(Nat.choose (a+k) k : ℤ):=by
  rw [coeff_X_pow_mul,coeff_G_eq]
  split_ifs with hcn hdiv
  · symm
    apply Finset.sum_eq_single ((n - c) / w)
    · intro a ha hne
      simp only [mf,mr] at ha
      exfalso;apply hne
      have h1 : w*a=n - c:=by omega
      rw [← h1,Nat.mul_div_cancel_left a hw]
    · intro hnot
      exfalso;apply hnot
      simp only [mf,mr]
      refine ⟨Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (by omega)),?_⟩
      rw [Nat.mul_div_cancel' hdiv];omega
  · symm
    apply Finset.sum_eq_zero
    intro a ha
    simp only [mf] at ha
    exfalso;apply hdiv
    exact ⟨a,by omega⟩
  · symm
    apply Finset.sum_eq_zero
    intro a ha
    simp only [mf] at ha
    omega
private lemma coeff_X_pow_G2 (c w1 k1 w2 k2 n : ℕ) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    PC n (PX ^ c*(G w1 k1*G w2 k2)) =
      ∑ p ∈ (R2 n).filter (fun p => w1*p.1+w2*p.2+c=n),
        (Nat.choose (p.1+k1) k1 : ℤ)*(Nat.choose (p.2+k2) k2 : ℤ):=by
  rw [coeff_X_pow_mul]
  split_ifs with hcn
  · rw [coeff_G_mul w1 k1 hw1]
    simp only [coeff_G_eq,mul_ite,mul_zero]
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun p _ => p.1)
    · intro p hp
      simp only [mf,mp,mr] at hp ⊢
      have hp1_le : p.1 ≤ w1*p.1:=Nat.le_mul_of_pos_left p.1 hw1
      have hp2_le : p.2 ≤ w2*p.2:=Nat.le_mul_of_pos_left p.2 hw2
      have hm : w1*p.1 ≤ n - c:=by omega
      have hq : p.1 ≤ (n - c) / w1:=(Nat.le_div_iff_mul_le hw1).mpr (by rw [mul_comm];exact hm)
      refine ⟨Nat.lt_succ_of_le hq,⟨p.2,by omega⟩⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [mf] at hp1 hp2
      have hmul : w1*p1.1=w1*p2.1:=congrArg (w1*·) heq
      ext
      · exact heq
      · have : w2*p1.2=w2*p2.2:=by omega
        exact Nat.eq_of_mul_eq_mul_left hw2 this
    · intro a ha
      simp only [mf,mr] at ha
      obtain ⟨b,hb⟩:=ha.2
      have hb_le : b ≤ w2*b:=Nat.le_mul_of_pos_left b hw2
      have ha_le : a ≤ w1*a:=Nat.le_mul_of_pos_left a hw1
      have hwa : w1*a ≤ n - c:=by
        calc w1*a=a*w1:=mul_comm _ _
        _ ≤ ((n - c) / w1)*w1:=Nat.mul_le_mul_right w1 (Nat.lt_succ_iff.mp ha.1)
        _ ≤ n - c:=Nat.div_mul_le_self _ _
      refine ⟨(a,b),?_,rfl⟩
      simp only [mf,mp,mr]
      refine ⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩
    · intro p hp
      simp only [mf] at hp
      have : n - c - w1*p.1=w2*p.2:=by omega
      rw [this,Nat.mul_div_cancel_left p.2 hw2]
  · symm
    apply Finset.sum_eq_zero
    intro p hp
    simp only [mf] at hp
    omega
private lemma coeff_X_pow_G3 (c w1 k1 w2 k2 w3 k3 n : ℕ) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    PC n (PX ^ c*(G w1 k1*G w2 k2*G w3 k3)) =
      ∑ p ∈ (R3 n).filter
        (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n),
        (Nat.choose (p.1+k1) k1 : ℤ)*(Nat.choose (p.2.1+k2) k2 : ℤ)*(Nat.choose (p.2.2+k3) k3 : ℤ):=by
  rw [mul_assoc (G w1 k1),coeff_X_pow_mul]
  split_ifs with hcn
  · rw [coeff_G_mul w1 k1 hw1]
    have hsub : ∀ a ∈ range ((n - c) / w1+1),
        (Nat.choose (a+k1) k1 : ℤ)*PC (n - c - w1*a) (G w2 k2*G w3 k3) =
        ∑ q ∈ (R2 n).filter (fun q => w2*q.1+w3*q.2+(w1*a+c)=n),
          (Nat.choose (a+k1) k1 : ℤ)*(Nat.choose (q.1+k2) k2 : ℤ)*(Nat.choose (q.2+k3) k3 : ℤ):=by
      intro a ha
      rw [mr] at ha
      have hwa : w1*a ≤ n - c:=by
        calc w1*a=a*w1:=mul_comm _ _
        _ ≤ ((n - c) / w1)*w1:=Nat.mul_le_mul_right w1 (Nat.lt_succ_iff.mp ha)
        _ ≤ n - c:=Nat.div_mul_le_self _ _
      have h0:=coeff_X_pow_G2 0 w2 k2 w3 k3 (n - c - w1*a) hw2 hw3
      simp only [pow_zero,one_mul,add_zero] at h0
      rw [h0,Finset.mul_sum]
      symm
      apply Finset.sum_bij (fun q _ => q)
      · intro q hq
        simp only [mf,mp,mr] at hq ⊢
        have hq1 : q.1 ≤ w2*q.1:=Nat.le_mul_of_pos_left q.1 hw2
        have hq2 : q.2 ≤ w3*q.2:=Nat.le_mul_of_pos_left q.2 hw3
        exact ⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩
      · intro q1 _ q2 _ heq;exact heq
      · intro q hq
        simp only [mf,mp,mr] at hq
        have hq1 : q.1 ≤ w2*q.1:=Nat.le_mul_of_pos_left q.1 hw2
        have hq2 : q.2 ≤ w3*q.2:=Nat.le_mul_of_pos_left q.2 hw3
        refine ⟨q,?_,rfl⟩
        simp only [mf,mp,mr]
        exact ⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩
      · intro q _;ring
    rw [Finset.sum_congr rfl hsub,Finset.sum_sigma']
    symm
    apply Finset.sum_bij (fun p _ => ⟨p.1,p.2⟩)
    · intro p hp
      simp only [mf,mp,mr,mem_sigma] at hp ⊢
      have hq : p.1 ≤ (n - c) / w1:=(Nat.le_div_iff_mul_le hw1).mpr (by rw [mul_comm];omega)
      refine ⟨Nat.lt_succ_of_le hq,⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩⟩
    · intro p1 _ p2 _ heq
      rcases p1 with ⟨a1,b1,c1⟩;rcases p2 with ⟨a2,b2,c2⟩
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨rfl,hbc⟩:=heq
      rw [heq_iff_eq] at hbc
      rw [hbc]
    · intro ⟨a,q⟩ hq
      simp only [mem_sigma,mf,mp,mr] at hq
      have ha_le : a ≤ w1*a:=Nat.le_mul_of_pos_left a hw1
      have hq1 : q.1 ≤ w2*q.1:=Nat.le_mul_of_pos_left q.1 hw2
      have hq2 : q.2 ≤ w3*q.2:=Nat.le_mul_of_pos_left q.2 hw3
      refine ⟨(a,q),?_,rfl⟩
      simp only [mf,mp,mr]
      exact ⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩
    · intro p _;rfl
  · symm
    apply Finset.sum_eq_zero
    intro p hp;simp only [mf] at hp;omega
private lemma coeff_X_pow_G4 (c w1 k1 w2 k2 w3 k3 w4 k4 n : ℕ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) :
    PC n (PX ^ c*(G w1 k1*G w2 k2*G w3 k3*G w4 k4)) =
      ∑ p ∈ (R4 n).filter
        (fun p => w1*p.1+w2*p.2.1+w3*p.2.2.1+w4*p.2.2.2+c=n),
        (Nat.choose (p.1+k1) k1 : ℤ)*(Nat.choose (p.2.1+k2) k2 : ℤ) *
        (Nat.choose (p.2.2.1+k3) k3 : ℤ)*(Nat.choose (p.2.2.2+k4) k4 : ℤ):=by
  have hassoc : G w1 k1*G w2 k2*G w3 k3*G w4 k4=G w1 k1*(G w2 k2*G w3 k3*G w4 k4):=by ring
  rw [hassoc,coeff_X_pow_mul]
  split_ifs with hcn
  · rw [coeff_G_mul w1 k1 hw1]
    have hsub : ∀ a ∈ range ((n - c) / w1+1),
        (Nat.choose (a+k1) k1 : ℤ)*PC (n - c - w1*a) (G w2 k2*G w3 k3*G w4 k4) =
        ∑ q ∈ (R3 n).filter
          (fun q => w2*q.1+w3*q.2.1+w4*q.2.2+(w1*a+c)=n),
          (Nat.choose (a+k1) k1 : ℤ)*(Nat.choose (q.1+k2) k2 : ℤ) *
          (Nat.choose (q.2.1+k3) k3 : ℤ)*(Nat.choose (q.2.2+k4) k4 : ℤ):=by
      intro a ha
      rw [mr] at ha
      have hwa : w1*a ≤ n - c:=by
        calc w1*a=a*w1:=mul_comm _ _
        _ ≤ ((n - c) / w1)*w1:=Nat.mul_le_mul_right w1 (Nat.lt_succ_iff.mp ha)
        _ ≤ n - c:=Nat.div_mul_le_self _ _
      have h0:=coeff_X_pow_G3 0 w2 k2 w3 k3 w4 k4 (n - c - w1*a) hw2 hw3 hw4
      simp only [pow_zero,one_mul,add_zero] at h0
      rw [h0,Finset.mul_sum]
      symm
      apply Finset.sum_bij (fun q _ => q)
      · intro q hq
        simp only [mf,mp,mr] at hq ⊢
        have hq1 : q.1 ≤ w2*q.1:=Nat.le_mul_of_pos_left q.1 hw2
        have hq2 : q.2.1 ≤ w3*q.2.1:=Nat.le_mul_of_pos_left q.2.1 hw3
        have hq3 : q.2.2 ≤ w4*q.2.2:=Nat.le_mul_of_pos_left q.2.2 hw4
        exact ⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩
      · intro q1 _ q2 _ heq;exact heq
      · intro q hq
        simp only [mf,mp,mr] at hq
        have hq1 : q.1 ≤ w2*q.1:=Nat.le_mul_of_pos_left q.1 hw2
        have hq2 : q.2.1 ≤ w3*q.2.1:=Nat.le_mul_of_pos_left q.2.1 hw3
        have hq3 : q.2.2 ≤ w4*q.2.2:=Nat.le_mul_of_pos_left q.2.2 hw4
        refine ⟨q,?_,rfl⟩
        simp only [mf,mp,mr]
        exact ⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩
      · intro q _;ring
    rw [Finset.sum_congr rfl hsub,Finset.sum_sigma']
    symm
    apply Finset.sum_bij (fun p _ => ⟨p.1,p.2⟩)
    · intro p hp
      simp only [mf,mp,mr,mem_sigma] at hp ⊢
      have hq : p.1 ≤ (n - c) / w1:=(Nat.le_div_iff_mul_le hw1).mpr (by rw [mul_comm];omega)
      refine ⟨Nat.lt_succ_of_le hq,⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩⟩
    · intro p1 _ p2 _ heq
      rcases p1 with ⟨a1,b1,c1,d1⟩;rcases p2 with ⟨a2,b2,c2,d2⟩
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨rfl,hbc⟩:=heq
      rw [heq_iff_eq] at hbc
      rw [hbc]
    · intro ⟨a,q⟩ hq
      simp only [mem_sigma,mf,mp,mr] at hq
      have ha_le : a ≤ w1*a:=Nat.le_mul_of_pos_left a hw1
      have hq1 : q.1 ≤ w2*q.1:=Nat.le_mul_of_pos_left q.1 hw2
      have hq2 : q.2.1 ≤ w3*q.2.1:=Nat.le_mul_of_pos_left q.2.1 hw3
      have hq3 : q.2.2 ≤ w4*q.2.2:=Nat.le_mul_of_pos_left q.2.2 hw4
      refine ⟨(a,q),?_,rfl⟩
      simp only [mf,mp,mr]
      exact ⟨⟨Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega),Nat.lt_succ_of_le (by omega)⟩,by omega⟩
    · intro p _;rfl
  · symm
    apply Finset.sum_eq_zero
    intro p hp;simp only [mf] at hp;omega
private lemma set_ncard_eq_card_image {α β : Type*} (S : Set α) (F : Finset β) (f : β→α)
    (hinj : ∀ a ∈ F,∀ b ∈ F,f a=f b→a=b)
    (hsurj : S=f '' (F : Set β)) :
    (S.ncard : ℤ)=(F.card : ℤ):=by
  rw [hsurj,Set.InjOn.ncard_image (fun a ha b hb => hinj a ha b hb),Set.ncard_coe_finset]
private lemma sum_sq_range (a : ℕ) :
    ∑ k ∈ range (a+1),(((a+1 - k : ℕ) : ℤ) ^ 2) =
      2*(Nat.choose (a+3) 3 : ℤ) - (Nat.choose (a+2) 2 : ℤ):=by
  have h1 : ∑ k ∈ range (a+1),(((a+1 - k : ℕ) : ℤ) ^ 2) =
      ∑ m ∈ range (a+1),(2*(Nat.choose (m+2) 2 : ℤ) - (Nat.choose (m+1) 1 : ℤ)):=by
    rw [← Finset.sum_range_reflect (fun m => 2*(Nat.choose (m+2) 2 : ℤ) - (Nat.choose (m+1) 1 : ℤ)) (a+1)]
    apply Finset.sum_congr rfl
    intro k hk;rw [mr] at hk
    have h2 : 2*Nat.choose (a - k+2) 2=(a - k+2)*(a - k+1):=by
      have:=choose_two_mul (a - k+1);omega
    have h2z : 2*(Nat.choose (a - k+2) 2 : ℤ)=(((a - k : ℕ) : ℤ)+2)*(((a - k : ℕ) : ℤ)+1):=by
      exact_mod_cast h2
    have h1r : (Nat.choose (a - k+1) 1 : ℤ)=((a - k : ℕ) : ℤ)+1:=by
      simp [Nat.choose_one_right]
    have hsub : ((a+1 - k : ℕ) : ℤ)=((a - k : ℕ) : ℤ)+1:=by omega
    have hidx : a+1 - 1 - k=a - k:=by omega
    rw [hidx,hsub,h2z,h1r]
    ring
  rw [h1,Finset.sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    sum_range_choose_add (a+1) 2,sum_range_choose_add (a+1) 1]
private lemma sum_range_self (m : ℕ) :
    ∑ u ∈ range (m+1),u=Nat.choose (m+1) 2:=by
  induction m with
  | zero => simp
  | succ m ih =>
    calc ∑ u ∈ range (m+1+1),u
       =∑ u ∈ range (m+1),u+(m+1):=sum_range_succ _ _
      _=Nat.choose (m+1) 2+Nat.choose (m+1) 1:=by rw [ih,Nat.choose_one_right]
      _=Nat.choose (m+2) 2:=by rw [Nat.add_comm];exact (Nat.choose_succ_succ (m+1) 1).symm
private def S_R1 (n : ℕ) : Set (Fin 6→ℕ):={x | R1Cond x∧x 0+x 1+x 2=n}
private def S_R2 (n : ℕ) : Set (Fin 6→ℕ):={x | R2Cond x∧x 0+x 1+x 2=n}
private def S_R3 (n : ℕ) : Set (Fin 6→ℕ):={x | R3Cond x∧x 0+x 1+x 2=n}
private def S_R4 (n : ℕ) : Set (Fin 6→ℕ):={x | R4Cond x∧x 0+x 1+x 2=n}
private def S_R5 (n : ℕ) : Set (Fin 6→ℕ):={x | R5Cond x∧x 0+x 1+x 2=n}
private def S_R6 (n : ℕ) : Set (Fin 6→ℕ):={x | R6Cond x∧x 0+x 1+x 2=n}
private def S_R7 (n : ℕ) : Set (Fin 6→ℕ):={x | R7Cond x∧x 0+x 1+x 2=n}
private def S_R8 (n : ℕ) : Set (Fin 6→ℕ):={x | R8Cond x∧x 0+x 1+x 2=n}
private def U_R1 : PowerSeries ℤ:=1
private def U_R2 : PowerSeries ℤ:=PX*G 1 0
private def U_R3 : PowerSeries ℤ :=
  PX ^ 3*(2*PX ^ 2*G 2 3*G 1 0+G 2 2*(G 1 1+G 1 0)) +
  PX ^ 6*G 3 2*G 2 0 +
  PX ^ 4*(G 3 2*G 1 0+PX*G 3 1*G 1 1) +
  PX ^ 3*G 3 0*G 1 0 +
  PX ^ 3*G 2 0*G 1 0
private def U_R4 : PowerSeries ℤ :=
  PX ^ 2*G 2 0+PX ^ 4*G 2 3+PX ^ 2*(G 2 1*G 4 0)
private def U_R5 : PowerSeries ℤ :=
  (PX ^ 3*G 3 0+PX ^ 6)*G 6 0 +
  PX ^ 9*(G 9 0*G 6 0*G 3 0) +
  (PX ^ 6+PX ^ 12)*(G 9 0*G 3 2)
private lemma ncard_R1 (n : ℕ) : ((S_R1 n).ncard : ℤ)=PC n U_R1:=by
  rw [U_R1,PowerSeries.coeff_one]
  by_cases hn : n=0
  · subst hn
    have hset : S_R1 0={fun _ => 0}:=by
      ext x;simp only [S_R1,mo,Set.mem_singleton_iff,R1Cond]
      constructor
      · rintro ⟨⟨h0,h1,h2,h3,h4,h5⟩,_⟩
        funext i;fin_cases i <;> assumption
      · rintro rfl;exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    rw [hset,Set.ncard_singleton];norm_num
  · have hset : S_R1 n=∅:=by
      ext x;simp only [S_R1,mo,Set.mem_empty_iff_false,iff_false,R1Cond]
      rintro ⟨⟨h0,h1,h2,_⟩,hs⟩;omega
    rw [hset,Set.ncard_empty,if_neg hn];rfl
private lemma ncard_R2 (n : ℕ) : ((S_R2 n).ncard : ℤ)=PC n U_R2:=by
  rw [U_R2]
  have hp : PX*G 1 0=PX ^ 1*G 1 0:=by rw [pow_one]
  rw [hp,coeff_X_pow_G1 1 1 0 n (by norm_num)]
  by_cases hn : 1 ≤ n
  · have hset : S_R2 n={vec6 0 0 n n 0 0}:=by
      ext x;simp only [S_R2,mo,Set.mem_singleton_iff,R2Cond]
      constructor
      · rintro ⟨⟨h0,h1,h2,h3,h4,h5⟩,hs⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> (try omega)
      · rintro rfl;exact ⟨⟨rfl,rfl,hn,rfl,rfl,rfl⟩,by simp [vec6_0,vec6_1,vec6_2]⟩
    have hflt : ((rn n)).filter (fun a => 1*a+1=n)={n - 1}:=by
      ext a;simp only [mf,mr,mem_singleton];omega
    rw [hset,Set.ncard_singleton,hflt,Finset.sum_singleton,Nat.choose_zero_right]
  · have hset : S_R2 n=∅:=by
      ext x;simp only [S_R2,mo,Set.mem_empty_iff_false,iff_false,R2Cond]
      rintro ⟨⟨h0,h1,h2,_⟩,hs⟩;omega
    have hflt : ((rn n)).filter (fun a => 1*a+1=n)=∅:=by
      ext a;simp only [mf,mr,Finset.notMem_empty,iff_false];omega
    rw [hset,Set.ncard_empty,hflt,Finset.sum_empty];rfl
private lemma ncard_R4 (n : ℕ) : ((S_R4 n).ncard : ℤ)=PC n U_R4:=by
  let S4a : Set (Fin 6→ℕ):={x ∈ S_R4 n | x 3=0}
  let S4b : Set (Fin 6→ℕ):={x ∈ S_R4 n | 0 < x 3∧x 3 < x 4}
  let S4c : Set (Fin 6→ℕ):={x ∈ S_R4 n | 0 < x 3∧x 3=x 4}
  have hfin : (S_R4 n).Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,_⟩,hs⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hfa : S4a.Finite:=hfin.subset (fun x hx => hx.1)
  have hfb : S4b.Finite:=hfin.subset (fun x hx => hx.1)
  have hfc : S4c.Finite:=hfin.subset (fun x hx => hx.1)
  have hu1 : S_R4 n=S4a ∪ (S4b ∪ S4c):=by
    ext x;simp only [S4a,S4b,S4c,Set.mem_union,mo]
    constructor
    · intro hx
      have hmem:=hx
      rcases hx.1 with ⟨hx0,hx1,hx12,hd1,hd2,hd3,⟨h3,hlt | heq⟩ | h3⟩
      · exact Or.inr (Or.inl ⟨hmem,h3,hlt⟩)
      · exact Or.inr (Or.inr ⟨hmem,h3,heq.1⟩)
      · exact Or.inl ⟨hmem,h3.1⟩
    · rintro (hx | hx | hx) <;> exact hx.1
  have hd_ab : Disjoint S4a (S4b ∪ S4c):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [S4a,S4b,S4c,mo] at hx hy <;> omega
  have hd_bc : Disjoint S4b S4c:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [S4b,S4c,mo] at hx hy;omega
  have hsplit : ((S_R4 n).ncard : ℤ)=(S4a.ncard : ℤ)+(S4b.ncard : ℤ)+(S4c.ncard : ℤ):=by
    rw [hu1,su hd_ab hfa (hfb.union hfc),su hd_bc hfb hfc]
    omega
  have hc4a : (S4a.ncard : ℤ)=PC n (PX ^ 2*G 2 0):=by
    rw [coeff_X_pow_G1 2 2 0 n (by norm_num)]
    let F:=((rn n)).filter (fun a => 2*a+2=n)
    have hcard : (S4a.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S4a F (fun a => vec6 0 (a+1) (a+1) 0 (a+1) 0)
      · intro a _ b _ heq
        have:=congrFun heq 1;dsimp [vec6] at this;omega
      · ext x;simp only [S4a,S_R4,R4Cond,mo,mi,mc,F,mf,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩,hs⟩,hx3⟩
          rcases hmain with ⟨hpos,_⟩ | ⟨_,hx4,hx5⟩
          · omega
          · refine ⟨x 1 - 1,⟨by omega,by omega⟩,?_⟩
            funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨a,⟨_,ha⟩,rfl⟩
          exact ⟨⟨⟨rfl,by dsimp [vec6];omega,rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            Or.inr ⟨rfl,rfl,rfl⟩⟩,by dsimp [vec6];omega⟩,rfl⟩
    rw [hcard,Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro a _;simp
  have hc4b : (S4b.ncard : ℤ)=PC n (PX ^ 4*G 2 3):=by
    rw [coeff_X_pow_G1 4 2 3 n (by norm_num)]
    let Fb:=((rn n)).filter (fun b => 2*b+4=n)
    let F:=(Fb×ˢ(rn n)×ˢ(rn n)×ˢ(rn n)).filter
      (fun p => 1 ≤ p.2.1∧p.2.1 < p.2.2.1∧p.2.2.1+p.2.2.2 ≤ p.1+2)
    have hcard : (S4b.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S4b F (fun p => vec6 0 (p.1+2) (p.1+2) p.2.1 p.2.2.1 p.2.2.2)
      · intro p1 _ p2 _ heq
        rcases p1 with ⟨b1,x31,x41,x51⟩;rcases p2 with ⟨b2,x32,x42,x52⟩
        have h1:=congrFun heq 1;have h3:=congrFun heq 3;have h4:=congrFun heq 4;have h5:=congrFun heq 5
        dsimp [vec6] at h1 h3 h4 h5
        simp only [Prod.mk.injEq];exact ⟨by omega,h3,h4,h5⟩
      · ext x;simp only [S4b,S_R4,R4Cond,mo,mi,mc,F,Fb,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,_⟩,hs⟩,hx3,h34⟩
          refine ⟨(x 1 - 2,x 3,x 4,x 5),⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,
            by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
            by dsimp only;exact hx3,by dsimp only;exact h34,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨b,x3,x4,x5⟩,⟨⟨⟨_,hb⟩,_,_,_⟩,h3,h34,h45⟩,rfl⟩
          dsimp only at hb h3 h34 h45 ⊢
          exact ⟨⟨⟨rfl,by dsimp [vec6];omega,rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            Or.inl ⟨by dsimp [vec6];omega,Or.inl (by dsimp [vec6];exact h34)⟩⟩,by dsimp [vec6];omega⟩,
            by dsimp [vec6];omega,by dsimp [vec6];exact h34⟩
    rw [hcard]
    have hfib : (F.card : ℤ)=∑ b ∈ Fb,(Nat.choose (b+3) 3 : ℤ):=by
      have hf1 : F.card=∑ b ∈ Fb,
          ((R3 n).filter
            (fun q => 1 ≤ q.1∧q.1 < q.2.1∧q.2.1+q.2.2 ≤ b+2)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun p _ => ⟨p.1,p.2⟩)
        · intro p hp;simp only [F,mf,mp,mr,mem_sigma] at hp ⊢
          exact ⟨hp.1.1,hp.1.2,hp.2⟩
        · intro p1 _ p2 _ heq;rcases p1 with ⟨a1,b1⟩;rcases p2 with ⟨a2,b2⟩
          simp only [Sigma.mk.inj_iff] at heq;obtain ⟨rfl,hb⟩:=heq;rw [heq_iff_eq] at hb;rw [hb]
        · intro ⟨b,q⟩ hq;simp only [mem_sigma,mf,mp,mr] at hq
          exact ⟨(b,q),by simp only [F,mf,mp,mr];exact ⟨⟨hq.1,hq.2.1⟩,hq.2.2⟩,rfl⟩
      rw [hf1,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [Fb,mf,mr] at hb
      congr 1
      have hinner : ((R3 n).filter
          (fun q => 1 ≤ q.1∧q.1 < q.2.1∧q.2.1+q.2.2 ≤ b+2)).card =
          ∑ v ∈ range (b+1),(v+1)*(b+1 - v):=by
        have hbij : ((R3 n).filter
            (fun q => 1 ≤ q.1∧q.1 < q.2.1∧q.2.1+q.2.2 ≤ b+2)).card =
            ((range (b+1)).sigma (fun v => range (v+1)×ˢrange (b+1 - v))).card:=by
          apply Finset.card_bij (fun q _ => ⟨q.2.1 - 2,(q.1 - 1,q.2.2)⟩)
          · intro q hq;simp only [mf,mp,mr,mem_sigma] at hq ⊢
            exact ⟨by omega,by omega,by omega⟩
          · intro q1 h1 q2 h2 heq
            rcases q1 with ⟨a1,b1,c1⟩;rcases q2 with ⟨a2,b2,c2⟩
            simp only [mf] at h1 h2;dsimp only at h1 h2 heq
            have hvf:=congrArg Sigma.fst heq;dsimp only at hvf
            have hbeq : b1=b2:=by omega
            subst hbeq
            have hrest:=eq_of_heq (Sigma.mk.inj heq).2
            simp only [Prod.mk.injEq] at hrest
            exact Prod.ext (by omega) (Prod.ext rfl hrest.2)
          · intro ⟨v,u,x5⟩ h
            simp only [mem_sigma,mp,mr] at h
            refine ⟨(u+1,v+2,x5),?_,?_⟩
            · simp only [mf,mp,mr]
              exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega,by omega⟩
            · ext <;> (try simp)
        rw [hbij,Finset.card_sigma]
        apply Finset.sum_congr rfl;intro v _;simp [Finset.card_product]
      rw [hinner,sum_range_mul_sub (b+1)]
    rw [hfib]
  have hc4c : (S4c.ncard : ℤ)=PC n (PX ^ 2*(G 2 1*G 4 0)):=by
    rw [coeff_X_pow_G2 2 2 1 4 0 n (by norm_num) (by norm_num)]
    let F:=(R3 n).filter
      (fun p => 4*p.1+2*p.2.1+2*p.2.2+2=n)
    have hcard : (S4c.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S4c F
        (fun p => vec6 0 (1+2*p.1+p.2.1+p.2.2) (1+2*p.1+p.2.1+p.2.2) (1+p.2.2) (1+p.2.2) (p.1+p.2.1))
      · intro p1 _ p2 _ heq
        rcases p1 with ⟨w1,p1',r1⟩;rcases p2 with ⟨w2,p2',r2⟩
        have h1:=congrFun heq 1;have h3:=congrFun heq 3;have h5:=congrFun heq 5
        dsimp [vec6] at h1 h3 h5
        simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega⟩
      · ext x;simp only [S4c,S_R4,R4Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,hmain⟩,hs⟩,hx3pos,hx34⟩
          have hle : x 1 ≤ x 3+2*x 5:=by
            rcases hmain with ⟨_,hlt | heq⟩ | ⟨h3,_⟩
            · omega
            · have:=heq.2;omega
            · omega
          refine ⟨(x 1 - x 3 - x 5,2*x 5+x 3 - x 1,x 3 - 1),
            ⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨w,p,r⟩,⟨⟨_,_,_⟩,hw⟩,rfl⟩
          dsimp only at hw ⊢
          exact ⟨⟨⟨rfl,by dsimp [vec6];omega,rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            Or.inl ⟨by dsimp [vec6];omega,Or.inr ⟨rfl,by dsimp [vec6];omega⟩⟩⟩,by dsimp [vec6];omega⟩,
            by dsimp [vec6];omega,rfl⟩
    rw [hcard]
    let Gset:=(R2 n).filter (fun q => 2*q.1+4*q.2+2=n)
    have hbij : (F.card : ℤ)=∑ q ∈ Gset,(Nat.choose (q.1+1) 1 : ℤ)*(Nat.choose (q.2+0) 0 : ℤ):=by
      have hf1 : F.card=∑ q ∈ Gset,(range (q.1+1)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun p _ => ⟨(p.2.1+p.2.2,p.1),p.2.1⟩)
        · intro p hp;simp only [F,Gset,mf,mp,mr,mem_sigma] at hp ⊢
          exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩
        · intro p1 _ p2 _ heq
          rcases p1 with ⟨w1,p1',r1⟩;rcases p2 with ⟨w2,p2',r2⟩
          dsimp only at heq
          have hq : (p1'+r1,w1)=(p2'+r2,w2):=congrArg Sigma.fst heq
          simp only [Prod.mk.injEq] at hq
          have hp12 : p1'=p2':=eq_of_heq (Sigma.mk.inj heq).2
          subst hp12
          exact Prod.ext hq.2 (Prod.ext rfl (by dsimp only;omega))
        · intro ⟨⟨m,w⟩,p⟩ hp
          simp only [mem_sigma,Gset,mf,mp,mr] at hp
          refine ⟨(w,p,m - p),?_,?_⟩
          · simp only [F,mf,mp,mr]
            exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
          · refine Sigma.ext (Prod.ext (by dsimp only;omega) rfl) (heq_of_eq rfl)
      rw [hf1,Nat.cast_sum]
      apply Finset.sum_congr rfl;intro q _;simp [Nat.choose_one_right,Nat.choose_zero_right]
    rw [hbij]
  rw [hsplit,hc4a,hc4b,hc4c,U_R4,map_add,map_add]
private lemma ncard_R5 (n : ℕ) : ((S_R5 n).ncard : ℤ)=PC n U_R5:=by
  let S5d0a : Set (Fin 6→ℕ):={x ∈ S_R5 n | x 3+x 4=x 1+x 2∧2*(x 0 - x 5) < x 0}
  let S5d0b : Set (Fin 6→ℕ):={x ∈ S_R5 n | x 3+x 4=x 1+x 2∧2*(x 0 - x 5)=x 0}
  let S5eq  : Set (Fin 6→ℕ):={x ∈ S_R5 n | x 3+x 4 < x 1+x 2∧x 3=x 4}
  let S5lt0 : Set (Fin 6→ℕ):={x ∈ S_R5 n | x 3+x 4 < x 1+x 2∧x 3 < x 4∧(x 4 - x 3 - 1) % 2=0}
  let S5lt1 : Set (Fin 6→ℕ):={x ∈ S_R5 n | x 3+x 4 < x 1+x 2∧x 3 < x 4∧(x 4 - x 3 - 1) % 2=1}
  have hfin : (S_R5 n).Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf1 : S5d0a.Finite:=hfin.subset (fun _ h => h.1)
  have hf2 : S5d0b.Finite:=hfin.subset (fun _ h => h.1)
  have hf3 : S5eq.Finite:=hfin.subset (fun _ h => h.1)
  have hf4 : S5lt0.Finite:=hfin.subset (fun _ h => h.1)
  have hf5 : S5lt1.Finite:=hfin.subset (fun _ h => h.1)
  have hu : S_R5 n=S5d0a ∪ (S5d0b ∪ (S5eq ∪ (S5lt0 ∪ S5lt1))):=by
    ext x;simp only [S5d0a,S5d0b,S5eq,S5lt0,S5lt1,Set.mem_union,mo]
    constructor
    · intro hx
      have hmem:=hx
      obtain ⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩,hs⟩:=hx
      rcases Nat.lt_or_eq_of_le hd1 with hlt | heq
      · rcases Nat.lt_or_eq_of_le h6 with h34 | h34
        · by_cases hp : (x 4 - x 3 - 1) % 2=0
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmem,hlt,h34,hp⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hmem,hlt,h34,by omega⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hmem,hlt,h34⟩))
      · have hle : x 0 ≤ x 3∧x 0 ≤ x 4:=h11 heq
        have hx34 : x 3=x 0∧x 4=x 0:=by omega
        have hx5 : x 0 ≤ 2*x 5:=by have:=h7 (hx34.1.trans hx34.2.symm);omega
        have h2u : 2*(x 0 - x 5) ≤ x 0:=by omega
        rcases Nat.lt_or_eq_of_le h2u with h2lt | h2eq
        · exact Or.inl ⟨hmem,heq,h2lt⟩
        · exact Or.inr (Or.inl ⟨hmem,heq,h2eq⟩)
    · rintro (h | h | h | h | h) <;> exact h.1
  have hd12 : Disjoint S5d0a (S5d0b ∪ (S5eq ∪ (S5lt0 ∪ S5lt1))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy) <;> simp only [S5d0a,S5d0b,S5eq,S5lt0,S5lt1,mo] at hx hy <;> omega
  have hd23 : Disjoint S5d0b (S5eq ∪ (S5lt0 ∪ S5lt1)):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy) <;> simp only [S5d0b,S5eq,S5lt0,S5lt1,mo] at hx hy <;> omega
  have hd34 : Disjoint S5eq (S5lt0 ∪ S5lt1):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [S5eq,S5lt0,S5lt1,mo] at hx hy <;> omega
  have hd45 : Disjoint S5lt0 S5lt1:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [S5lt0,S5lt1,mo] at hx hy;omega
  have hsplit : ((S_R5 n).ncard : ℤ) =
      (S5d0a.ncard : ℤ)+(S5d0b.ncard : ℤ)+(S5eq.ncard : ℤ)+(S5lt0.ncard : ℤ)+(S5lt1.ncard : ℤ):=by
    rw [hu,su hd12 hf1 (hf2.union (hf3.union (hf4.union hf5))),
      su hd23 hf2 (hf3.union (hf4.union hf5)),
      su hd34 hf3 (hf4.union hf5),
      su hd45 hf4 hf5]
    omega
  have hc1 : (S5d0a.ncard : ℤ)=PC n (PX ^ 3*(G 3 0*G 6 0)):=by
    rw [coeff_X_pow_G2 3 3 0 6 0 n (by norm_num) (by norm_num)]
    let F:=(R2 n).filter (fun p => 3*p.1+6*p.2+3=n)
    have hcard : (S5d0a.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S5d0a F
        (fun p => let a:=1+p.1+2*p.2;vec6 a a a a a (1+p.1+p.2))
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨v1,u1⟩;rcases p2 with ⟨v2,u2⟩
        simp only [F,mf] at hp1 hp2;try dsimp only at hp1 hp2
        have h0:=congrFun heq 0;have h5:=congrFun heq 5
        dsimp [vec6] at h0 h5
        simp only [Prod.mk.injEq];exact ⟨by omega,by omega⟩
      · ext x;simp only [S5d0a,S_R5,R5Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩,hs⟩,heq,h2lt⟩
          have hle:=h11 heq
          refine ⟨(x 0 - 1 - 2*(x 0 - x 5),x 0 - x 5),⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨v,u⟩,⟨⟨_,_⟩,hvu⟩,rfl⟩
          try dsimp only at hvu ⊢
          refine ⟨⟨?_,by simp only [vec6_0,vec6_1,vec6_2];omega⟩,
            by simp only [vec6_1,vec6_2,vec6_3,vec6_4],
            by simp only [vec6_0,vec6_5];omega⟩
          try dsimp only [R5Cond]
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨by omega,trivial,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
            le_rfl,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => ⟨le_rfl,le_rfl⟩⟩
    rw [hcard,Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro p _;simp
  have hc2 : (S5d0b.ncard : ℤ)=PC n (PX ^ 6*G 6 0):=by
    rw [coeff_X_pow_G1 6 6 0 n (by norm_num)]
    let F:=((rn n)).filter (fun u => 6*u+6=n)
    have hcard : (S5d0b.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S5d0b F
        (fun u => vec6 (2+2*u) (2+2*u) (2+2*u) (2+2*u) (2+2*u) (1+u))
      · intro u1 _ u2 _ heq;have h5:=congrFun heq 5;dsimp [vec6] at h5;omega
      · ext x;simp only [S5d0b,S_R5,R5Cond,mo,mi,mc,F,mf,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩,hs⟩,heq,h2eq⟩
          have hle:=h11 heq
          refine ⟨x 5 - 1,⟨by omega,by omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨u,⟨_,hu⟩,rfl⟩
          try dsimp only at hu ⊢
          refine ⟨⟨?_,by simp only [vec6_0,vec6_1,vec6_2];omega⟩,
            by simp only [vec6_1,vec6_2,vec6_3,vec6_4],
            by simp only [vec6_0,vec6_5];omega⟩
          try dsimp only [R5Cond]
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨by omega,trivial,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
            le_rfl,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => ⟨le_rfl,le_rfl⟩⟩
    rw [hcard,Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro u _;simp
  have hc3 : (S5eq.ncard : ℤ)=PC n (PX ^ 9*(G 9 0*G 6 0*G 3 0)):=by
    rw [coeff_X_pow_G3 9 9 0 6 0 3 0 n (by norm_num) (by norm_num) (by norm_num)]
    let F:=(R3 n).filter
      (fun p => 9*p.1+6*p.2.1+3*p.2.2+9=n)
    have hcard : (S5eq.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S5eq F
        (fun p => let x3:=2+2*p.1+2*p.2.1+p.2.2;let a:=x3+1+p.1
          vec6 a a a x3 x3 (x3 - p.2.1))
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨k1,u1,v1⟩;rcases p2 with ⟨k2,u2,v2⟩
        simp only [F,mf] at hp1 hp2;try dsimp only at hp1 hp2
        have h0:=congrFun heq 0;have h3:=congrFun heq 3;have h5:=congrFun heq 5
        dsimp [vec6] at h0 h3 h5
        simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega⟩
      · ext x;simp only [S5eq,S_R5,R5Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩,hs⟩,hlt,hx34⟩
          have h2x5 : x 0+x 2 ≤ x 3+2*x 5:=h7 hx34
          refine ⟨(x 0 - x 3 - 1,x 3 - x 5,2*x 5+x 3 - 2*x 0),
            ⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨k,u,v⟩,⟨⟨_,_,_⟩,hk⟩,rfl⟩
          try dsimp only at hk ⊢
          refine ⟨⟨?_,by simp only [vec6_0,vec6_1,vec6_2];omega⟩,
            by simp only [vec6_1,vec6_2,vec6_3,vec6_4];(try omega),rfl⟩
          try dsimp only [R5Cond]
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨by omega,trivial,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
            le_rfl,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega⟩
    rw [hcard,Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro p _;simp
  have hc4 : (S5lt0.ncard : ℤ)=PC n (PX ^ 6*(G 9 0*G 3 2)):=by
    rw [coeff_X_pow_G2 6 9 0 3 2 n (by norm_num) (by norm_num)]
    let F:=(R4 n).filter
      (fun p => 9*p.1+3*p.2.1+3*p.2.2.1+3*p.2.2.2+6=n)
    have hcard : (S5lt0.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S5lt0 F
        (fun p => let k:=p.1;let j:=p.2.1;let r:=p.2.2.1;let s:=p.2.2.2
          let a:=2+3*k+j+r+s;let x3:=1+2*k+r+s
          vec6 a a a x3 (x3+1+2*j) (1+2*k+r))
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨k1,j1,r1,s1⟩;rcases p2 with ⟨k2,j2,r2,s2⟩
        simp only [F,mf] at hp1 hp2;try dsimp only at hp1 hp2
        have h0:=congrFun heq 0;have h3:=congrFun heq 3;have h4:=congrFun heq 4;have h5:=congrFun heq 5
        dsimp [vec6] at h0 h3 h4 h5
        simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega,by omega⟩
      · ext x;simp only [S5lt0,S_R5,R5Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩,hs⟩,hlt,h34,heven⟩
          set d:=x 1+x 2 - (x 3+x 4)
          set k:=(d - 1) / 2
          set j:=(x 4 - x 3 - 1) / 2
          set r:=x 5 - d
          set s:=x 3 - x 5
          have hk : 2*k+1=d:=by omega
          have hj : 2*j+1=x 4 - x 3:=by omega
          have hsum_k : 9*k+3*j+3*r+3*s+6=n:=by omega
          refine ⟨(k,j,r,s),⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;exact hsum_k⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨k,j,r,s⟩,⟨⟨_,_,_,_⟩,hsum⟩,rfl⟩
          try dsimp only at hsum ⊢
          refine ⟨⟨?_,by simp only [vec6_0,vec6_1,vec6_2];omega⟩,
            by simp only [vec6_1,vec6_2,vec6_3,vec6_4];(try omega),
            by simp only [vec6_3,vec6_4];omega,
            by simp only [vec6_3,vec6_4];omega⟩
          try dsimp only [R5Cond]
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨by omega,trivial,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
            by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega⟩
    rw [hcard]
    let Gset:=(R2 n).filter (fun q => 9*q.1+3*q.2+6=n)
    have hbij : (F.card : ℤ)=∑ q ∈ Gset,(Nat.choose (q.1+0) 0 : ℤ)*(Nat.choose (q.2+2) 2 : ℤ):=by
      have hf1 : F.card=∑ q ∈ Gset,
          ((R3 n).filter
            (fun t => t.1+t.2.1+t.2.2=q.2)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun p _ => ⟨(p.1,p.2.1+p.2.2.1+p.2.2.2),p.2⟩)
        · intro p hp;simp only [F,Gset,mf,mp,mr,mem_sigma] at hp ⊢
          exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,⟨⟨by omega,by omega,by omega⟩,trivial⟩⟩
        · intro p1 _ p2 _ heq
          rcases p1 with ⟨k1,t1⟩;rcases p2 with ⟨k2,t2⟩
          dsimp only at heq
          have hq : (k1,t1.1+t1.2.1+t1.2.2)=(k2,t2.1+t2.2.1+t2.2.2):=congrArg Sigma.fst heq
          simp only [Prod.mk.injEq] at hq
          have ht : t1=t2:=eq_of_heq (Sigma.mk.inj heq).2
          exact Prod.ext hq.1 ht
        · intro ⟨⟨k,m⟩,t⟩ hp
          simp only [mem_sigma,Gset,mf,mp,mr] at hp
          refine ⟨(k,t),?_,?_⟩
          · simp only [F,mf,mp,mr]
            exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩
          · refine Sigma.ext (Prod.ext rfl (by dsimp only;exact hp.2.2)) (heq_of_eq rfl)
      rw [hf1,Nat.cast_sum]
      apply Finset.sum_congr rfl;intro q hq
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
      congr 1
      have hm : ((R3 n).filter
          (fun t => t.1+t.2.1+t.2.2=q.2)).card =
          ∑ j ∈ range (q.2+1),(q.2 - j+1):=by
        have hb : ((R3 n).filter
            (fun t => t.1+t.2.1+t.2.2=q.2)).card =
            ((range (q.2+1)).sigma (fun j => range (q.2 - j+1))).card:=by
          simp only [Gset,mf] at hq
          apply Finset.card_bij (fun t _ => ⟨t.1,t.2.1⟩)
          · intro t ht;simp only [mf,mp,mr,mem_sigma] at ht ⊢
            exact ⟨by omega,by omega⟩
          · intro t1 h1 t2 h2 heq
            rcases t1 with ⟨j1,r1,s1⟩;rcases t2 with ⟨j2,r2,s2⟩
            simp only [mf] at h1 h2;dsimp only at h1 h2 heq
            have hj : j1=j2:=congrArg Sigma.fst heq;subst hj
            have hr : r1=r2:=eq_of_heq (Sigma.mk.inj heq).2;subst hr
            exact Prod.ext rfl (Prod.ext rfl (by dsimp only;omega))
          · intro ⟨j,r⟩ h;simp only [mem_sigma,mr] at h
            refine ⟨(j,r,q.2 - j - r),?_,rfl⟩
            simp only [mf,mp,mr]
            exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
        rw [hb,Finset.card_sigma]
        apply Finset.sum_congr rfl;intro j _;simp
      rw [hm]
      have hsum : ∑ j ∈ range (q.2+1),(q.2 - j+1)=∑ v ∈ range (q.2+1),Nat.choose (v+1) 1:=by
        rw [← Finset.sum_range_reflect (fun v => Nat.choose (v+1) 1) (q.2+1)]
        apply Finset.sum_congr rfl;intro j hj;rw [mr] at hj
        simp only [Nat.choose_one_right];omega
      rw [hsum,sum_range_choose_add]
    rw [hbij]
  have hc5 : (S5lt1.ncard : ℤ)=PC n (PX ^ 12*(G 9 0*G 3 2)):=by
    rw [coeff_X_pow_G2 12 9 0 3 2 n (by norm_num) (by norm_num)]
    let F:=(R4 n).filter
      (fun p => 9*p.1+3*p.2.1+3*p.2.2.1+3*p.2.2.2+12=n)
    have hcard : (S5lt1.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S5lt1 F
        (fun p => let k:=p.1;let j:=p.2.1;let r:=p.2.2.1;let s:=p.2.2.2
          let a:=4+3*k+j+r+s;let x3:=2+2*k+r+s
          vec6 a a a x3 (x3+2+2*j) (2+2*k+r))
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨k1,j1,r1,s1⟩;rcases p2 with ⟨k2,j2,r2,s2⟩
        simp only [F,mf] at hp1 hp2;try dsimp only at hp1 hp2
        have h0:=congrFun heq 0;have h3:=congrFun heq 3;have h4:=congrFun heq 4;have h5:=congrFun heq 5
        dsimp [vec6] at h0 h3 h4 h5
        simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega,by omega⟩
      · ext x;simp only [S5lt1,S_R5,R5Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,h1,h2,h3,h4,h5',h6,h7,h8,h9,h10,h11⟩,hs⟩,hlt,h34,hodd⟩
          set d:=x 1+x 2 - (x 3+x 4)
          set k:=(d - 2) / 2
          set j:=(x 4 - x 3 - 2) / 2
          set r:=x 5 - d
          set s:=x 3 - x 5
          have hk : 2*k+2=d:=by omega
          have hj : 2*j+2=x 4 - x 3:=by omega
          have hsum_k : 9*k+3*j+3*r+3*s+12=n:=by omega
          refine ⟨(k,j,r,s),⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;exact hsum_k⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨k,j,r,s⟩,⟨⟨_,_,_,_⟩,hsum⟩,rfl⟩
          try dsimp only at hsum ⊢
          refine ⟨⟨?_,by simp only [vec6_0,vec6_1,vec6_2];omega⟩,
            by simp only [vec6_1,vec6_2,vec6_3,vec6_4];(try omega),
            by simp only [vec6_3,vec6_4];omega,
            by simp only [vec6_3,vec6_4];omega⟩
          try dsimp only [R5Cond]
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨by omega,trivial,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
            by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega⟩
    rw [hcard]
    let Gset:=(R2 n).filter (fun q => 9*q.1+3*q.2+12=n)
    have hbij : (F.card : ℤ)=∑ q ∈ Gset,(Nat.choose (q.1+0) 0 : ℤ)*(Nat.choose (q.2+2) 2 : ℤ):=by
      have hf1 : F.card=∑ q ∈ Gset,
          ((R3 n).filter
            (fun t => t.1+t.2.1+t.2.2=q.2)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun p _ => ⟨(p.1,p.2.1+p.2.2.1+p.2.2.2),p.2⟩)
        · intro p hp;simp only [F,Gset,mf,mp,mr,mem_sigma] at hp ⊢
          exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,⟨⟨by omega,by omega,by omega⟩,trivial⟩⟩
        · intro p1 _ p2 _ heq
          rcases p1 with ⟨k1,t1⟩;rcases p2 with ⟨k2,t2⟩
          dsimp only at heq
          have hq : (k1,t1.1+t1.2.1+t1.2.2)=(k2,t2.1+t2.2.1+t2.2.2):=congrArg Sigma.fst heq
          simp only [Prod.mk.injEq] at hq
          have ht : t1=t2:=eq_of_heq (Sigma.mk.inj heq).2
          exact Prod.ext hq.1 ht
        · intro ⟨⟨k,m⟩,t⟩ hp
          simp only [mem_sigma,Gset,mf,mp,mr] at hp
          refine ⟨(k,t),?_,?_⟩
          · simp only [F,mf,mp,mr]
            exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩
          · refine Sigma.ext (Prod.ext rfl (by dsimp only;exact hp.2.2)) (heq_of_eq rfl)
      rw [hf1,Nat.cast_sum]
      apply Finset.sum_congr rfl;intro q hq
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
      congr 1
      have hm : ((R3 n).filter
          (fun t => t.1+t.2.1+t.2.2=q.2)).card =
          ∑ j ∈ range (q.2+1),(q.2 - j+1):=by
        have hb : ((R3 n).filter
            (fun t => t.1+t.2.1+t.2.2=q.2)).card =
            ((range (q.2+1)).sigma (fun j => range (q.2 - j+1))).card:=by
          simp only [Gset,mf] at hq
          apply Finset.card_bij (fun t _ => ⟨t.1,t.2.1⟩)
          · intro t ht;simp only [mf,mp,mr,mem_sigma] at ht ⊢
            exact ⟨by omega,by omega⟩
          · intro t1 h1 t2 h2 heq
            rcases t1 with ⟨j1,r1,s1⟩;rcases t2 with ⟨j2,r2,s2⟩
            simp only [mf] at h1 h2;dsimp only at h1 h2 heq
            have hj : j1=j2:=congrArg Sigma.fst heq;subst hj
            have hr : r1=r2:=eq_of_heq (Sigma.mk.inj heq).2;subst hr
            exact Prod.ext rfl (Prod.ext rfl (by dsimp only;omega))
          · intro ⟨j,r⟩ h;simp only [mem_sigma,mr] at h
            refine ⟨(j,r,q.2 - j - r),?_,rfl⟩
            simp only [mf,mp,mr]
            exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
        rw [hb,Finset.card_sigma]
        apply Finset.sum_congr rfl;intro j _;simp
      rw [hm]
      have hsum : ∑ j ∈ range (q.2+1),(q.2 - j+1)=∑ v ∈ range (q.2+1),Nat.choose (v+1) 1:=by
        rw [← Finset.sum_range_reflect (fun v => Nat.choose (v+1) 1) (q.2+1)]
        apply Finset.sum_congr rfl;intro j hj;rw [mr] at hj
        simp only [Nat.choose_one_right];omega
      rw [hsum,sum_range_choose_add]
    rw [hbij]
  rw [hsplit,hc1,hc2,hc3,hc4,hc5,U_R5]
  have h1 : (PX ^ 3*G 3 0+PX ^ 6)*G 6 0 =
      PX ^ 3*(G 3 0*G 6 0)+PX ^ 6*G 6 0:=by ring
  have h2 : (PX ^ 6+PX ^ 12)*(G 9 0*G 3 2) =
      PX ^ 6*(G 9 0*G 3 2)+PX ^ 12*(G 9 0*G 3 2):=by ring
  rw [h1,h2];simp only [map_add];ring
private lemma ncard_R3 (n : ℕ) : ((S_R3 n).ncard : ℤ)=PC n U_R3:=by
  let S3a  : Set (Fin 6→ℕ):={x ∈ S_R3 n | 0 < x 4}
  let S3b1 : Set (Fin 6→ℕ):={x ∈ S_R3 n | x 4=0∧0 < x 5∧x 1 < x 3∧x 2 ≤ 2*x 1}
  let S3b2 : Set (Fin 6→ℕ):={x ∈ S_R3 n | x 4=0∧0 < x 5∧x 1 < x 3∧2*x 1 < x 2}
  let S3c  : Set (Fin 6→ℕ):={x ∈ S_R3 n | x 4=0∧0 < x 5∧x 1=x 3}
  let S3d  : Set (Fin 6→ℕ):={x ∈ S_R3 n | x 4=0∧x 5=0}
  have hfin : (S_R3 n).Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,_⟩,hs⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf1 : S3a.Finite :=hfin.subset (fun _ h => h.1)
  have hf2 : S3b1.Finite:=hfin.subset (fun _ h => h.1)
  have hf3 : S3b2.Finite:=hfin.subset (fun _ h => h.1)
  have hf4 : S3c.Finite :=hfin.subset (fun _ h => h.1)
  have hf5 : S3d.Finite :=hfin.subset (fun _ h => h.1)
  have hu : S_R3 n=S3a ∪ (S3b1 ∪ (S3b2 ∪ (S3c ∪ S3d))):=by
    ext x;simp only [S3a,S3b1,S3b2,S3c,S3d,Set.mem_union,mo]
    constructor
    · intro hx
      have hmem:=hx
      rcases hx.1 with ⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hm⟩
      by_cases h4 : 0 < x 4
      · exact Or.inl ⟨hmem,h4⟩
      · have h4z : x 4=0:=by omega
        rcases hm with hm4 | ⟨h5,h13 | ⟨h13,h51⟩⟩ | ⟨h5,h32⟩
        · omega
        · by_cases hle : x 2 ≤ 2*x 1
          · exact Or.inr (Or.inl ⟨hmem,h4z,h5,h13,hle⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hmem,h4z,h5,h13,by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmem,h4z,h5,h13⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hmem,h4z,h5⟩)))
    · rintro (h | h | h | h | h) <;> exact h.1
  have hd12 : Disjoint S3a (S3b1 ∪ (S3b2 ∪ (S3c ∪ S3d))):=by
    rw [Set.disjoint_left]
    rintro x hx (hy | hy | hy | hy) <;> simp only [S3a,S3b1,S3b2,S3c,S3d,mo] at hx hy <;> omega
  have hd23 : Disjoint S3b1 (S3b2 ∪ (S3c ∪ S3d)):=by
    rw [Set.disjoint_left]
    rintro x hx (hy | hy | hy) <;> simp only [S3b1,S3b2,S3c,S3d,mo] at hx hy <;> omega
  have hd34 : Disjoint S3b2 (S3c ∪ S3d):=by
    rw [Set.disjoint_left]
    rintro x hx (hy | hy) <;> simp only [S3b2,S3c,S3d,mo] at hx hy <;> omega
  have hd45 : Disjoint S3c S3d:=by
    rw [Set.disjoint_left]
    rintro x hx hy;simp only [S3c,S3d,mo] at hx hy;omega
  have hsplit : ((S_R3 n).ncard : ℤ) =
      (S3a.ncard : ℤ)+(S3b1.ncard : ℤ)+(S3b2.ncard : ℤ)+(S3c.ncard : ℤ)+(S3d.ncard : ℤ):=by
    rw [hu,su hd12 hf1 (hf2.union (hf3.union (hf4.union hf5))),
      su hd23 hf2 (hf3.union (hf4.union hf5)),
      su hd34 hf3 (hf4.union hf5),
      su hd45 hf4 hf5]
    omega
  have hc3a : (S3a.ncard : ℤ)=PC n
      (2*PX ^ 5*(G 2 3*G 1 0)+PX ^ 3*(G 2 2*G 1 1)+PX ^ 3*(G 2 2*G 1 0)):=by
    let Fab:=(R2 n).filter (fun p => 2*p.1+p.2+3=n)
    let F:=(Fab×ˢ(rn n)×ˢ(rn n)×ˢ(rn n)).filter
      (fun p => p.2.1 < p.1.1+p.1.2+2∧p.2.2.1 < p.1.1+1∧p.2.2.2 < min p.2.1 p.2.2.1+1)
    have hcard : (S3a.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S3a F
        (fun p => vec6 0 (1+p.1.1) (2+p.1.1+p.1.2) (2+p.1.1+p.1.2 - p.2.1) (1+p.1.1 - p.2.2.1) p.2.2.2)
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨⟨a1,b1⟩,u1,v1,z1⟩;rcases p2 with ⟨⟨a2,b2⟩,u2,v2,z2⟩
        simp only [F,Fab,mf,mp,mr] at hp1 hp2;try dsimp only at hp1 hp2
        have h1:=congrFun heq 1;have h2:=congrFun heq 2;have h3:=congrFun heq 3
        have h4:=congrFun heq 4;have h5:=congrFun heq 5
        dsimp [vec6] at h1 h2 h3 h4 h5
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega,by omega,h5⟩
      · ext x;simp only [S3a,S_R3,R3Cond,mo,mi,mc,F,Fab,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,_⟩,hs⟩,hx4⟩
          set a:=x 1 - 1;set b:=x 2 - x 1 - 1;set u:=x 2 - x 3;set v:=x 1 - x 4;set z:=x 5
          refine ⟨((a,b),u,v,z),?_,?_⟩
          · try dsimp only
            exact ⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega,by omega,by omega⟩,by omega,by omega,by omega⟩
          · funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨a,b⟩,u,v,z⟩,⟨⟨⟨⟨_,_⟩,hab⟩,_,_,_⟩,hu,hv,hz⟩,rfl⟩
          dsimp only at hab hu hv hz ⊢
          refine ⟨⟨⟨rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,Or.inl (by dsimp [vec6];omega)⟩,by dsimp [vec6];omega⟩,
            by dsimp [vec6];omega⟩
    have hfib : (F.card : ℤ)=∑ p ∈ Fab,
        (2*(Nat.choose (p.1+2) 3 : ℤ)+((p.2 : ℤ)+2)*(Nat.choose (p.1+2) 2 : ℤ)):=by
      have hf1 : F.card=∑ p ∈ Fab,
          ∑ u ∈ range (p.1+p.2+2),∑ v ∈ range (p.1+1),(min u v+1):=by
        have hsig : F.card=∑ p ∈ Fab,
            ((range (p.1+p.2+2)×ˢrange (p.1+1)).sigma (fun uv => range (min uv.1 uv.2+1))).card:=by
          rw [← Finset.card_sigma]
          apply Finset.card_bij (fun q _ => ⟨q.1,⟨(q.2.1,q.2.2.1),q.2.2.2⟩⟩)
          · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢
            exact ⟨hq.1.1,⟨hq.2.1,hq.2.2.1⟩,hq.2.2.2⟩
          · intro q1 _ q2 _ heq
            rcases q1 with ⟨ab1,u1,v1,z1⟩;rcases q2 with ⟨ab2,u2,v2,z2⟩
            have hab : ab1=ab2:=congrArg Sigma.fst heq;subst hab
            have hrest:=eq_of_heq (Sigma.mk.inj heq).2
            have huv : (u1,v1)=(u2,v2):=congrArg Sigma.fst hrest
            simp only [Prod.mk.injEq] at huv;obtain ⟨rfl,rfl⟩:=huv
            have hz : z1=z2:=eq_of_heq (Sigma.mk.inj hrest).2;rw [hz]
          · intro ⟨⟨a,b⟩,⟨⟨u,v⟩,z⟩⟩ hq
            simp only [Fab,mem_sigma,mf,mp,mr] at hq
            refine ⟨((a,b),u,v,z),?_,rfl⟩
            simp only [F,Fab,mf,mp,mr]
            exact ⟨⟨hq.1,by omega,by omega,by omega⟩,hq.2.1.1,hq.2.1.2,hq.2.2⟩
        rw [hsig]
        apply Finset.sum_congr rfl;intro p _
        rw [Finset.card_sigma,Finset.sum_product]
        simp only [Finset.card_range]
      rw [hf1,Nat.cast_sum];simp only [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro ⟨a,b⟩ _
      dsimp only
      have hmin_eq : ∀ u v : ℕ,v < a+1 →
          ((min u v+1 : ℕ) : ℤ)=∑ k ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0):=by
        intro u v hv
        rw [← Finset.sum_filter]
        have hflt : (range (a+1)).filter (fun k => k ≤ u∧k ≤ v)=range (min u v+1):=by
          ext k;simp only [mf,mr];omega
        rw [hflt,Finset.sum_const,Finset.card_range];norm_num
      have hsplit_u : ∑ u ∈ range (a+b+2),∑ v ∈ range (a+1),((min u v+1 : ℕ) : ℤ) =
          (∑ u ∈ range (a+1),∑ v ∈ range (a+1),((min u v+1 : ℕ) : ℤ)) +
          ∑ k ∈ range (b+1),∑ v ∈ range (a+1),((v+1 : ℕ) : ℤ):=by
        rw [show a+b+2=(a+1)+(b+1) by omega,Finset.sum_range_add]
        congr 1
        apply Finset.sum_congr rfl;intro k _
        apply Finset.sum_congr rfl;intro v hv;rw [mr] at hv
        congr 1;omega
      have hsq : ∑ u ∈ range (a+1),∑ v ∈ range (a+1),((min u v+1 : ℕ) : ℤ) =
          2*(Nat.choose (a+3) 3 : ℤ) - (Nat.choose (a+2) 2 : ℤ):=by
        have hs1 : ∑ u ∈ range (a+1),∑ v ∈ range (a+1),((min u v+1 : ℕ) : ℤ) =
            ∑ u ∈ range (a+1),∑ v ∈ range (a+1),∑ k ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0):=by
          apply Finset.sum_congr rfl;intro u _;apply Finset.sum_congr rfl;intro v hv
          rw [mr] at hv;exact hmin_eq u v hv
        have hs3 : ∑ u ∈ range (a+1),∑ v ∈ range (a+1),∑ k ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0) =
            ∑ k ∈ range (a+1),(((a+1 - k : ℕ) : ℤ) ^ 2):=by
          have hswap1 : ∑ u ∈ range (a+1),∑ v ∈ range (a+1),∑ k ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0) =
              ∑ k ∈ range (a+1),∑ u ∈ range (a+1),∑ v ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0):=by
            calc ∑ u ∈ range (a+1),∑ v ∈ range (a+1),∑ k ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0)
               =∑ u ∈ range (a+1),∑ k ∈ range (a+1),∑ v ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0):=by
                    apply Finset.sum_congr rfl;intro u _;exact Finset.sum_comm
              _=∑ k ∈ range (a+1),∑ u ∈ range (a+1),∑ v ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0) :=
                    Finset.sum_comm
          rw [hswap1]
          apply Finset.sum_congr rfl;intro k hk;rw [mr] at hk
          have hprod : ∀ u ∈ range (a+1),∀ v ∈ range (a+1),
              (if k ≤ u∧k ≤ v then (1 : ℤ) else 0) =
              (if k ≤ u then (1 : ℤ) else 0)*(if k ≤ v then (1 : ℤ) else 0):=by
            intro u _ v _;by_cases hu : k ≤ u <;> by_cases hv : k ≤ v <;> simp [hu,hv]
          have hinner : ∑ u ∈ range (a+1),∑ v ∈ range (a+1),(if k ≤ u∧k ≤ v then (1 : ℤ) else 0) =
              (∑ u ∈ range (a+1),(if k ≤ u then (1 : ℤ) else 0)) *
              (∑ v ∈ range (a+1),(if k ≤ v then (1 : ℤ) else 0)):=by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl;intro u hu
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl;intro v hv
            exact hprod u hu v hv
          rw [hinner,← Finset.sum_filter]
          have hf : (range (a+1)).filter (fun u => k ≤ u)=Ico k (a+1):=by
            ext u;simp only [mf,mr,mem_Ico];omega
          rw [hf,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one];ring
        rw [hs1,hs3,sum_sq_range a]
      have htail : ∑ k ∈ range (b+1),∑ v ∈ range (a+1),((v+1 : ℕ) : ℤ) =
          ((b : ℤ)+1)*(Nat.choose (a+2) 2 : ℤ):=by
        rw [Finset.sum_const,Finset.card_range]
        have hv : ∑ v ∈ range (a+1),((v+1 : ℕ) : ℤ)=(Nat.choose (a+2) 2 : ℤ):=by
          have : ∑ v ∈ range (a+1),(v+1)=∑ v ∈ range (a+1),Nat.choose (v+1) 1:=by
            apply Finset.sum_congr rfl;intro v _;simp [Nat.choose_one_right]
          rw [← Nat.cast_sum,this,sum_range_choose_add]
        rw [hv,nsmul_eq_mul];push_cast;ring
      have hch : (Nat.choose (a+3) 3 : ℤ)=(Nat.choose (a+2) 3 : ℤ)+(Nat.choose (a+2) 2 : ℤ):=by
        have hnat : Nat.choose (a+3) 3=Nat.choose (a+2) 3+Nat.choose (a+2) 2:=by
          rw [show a+3=(a+2)+1 by omega,Nat.choose_succ_succ (a+2) 2,add_comm]
        exact_mod_cast hnat
      rw [hsplit_u,hsq,htail,hch];ring
    rw [hcard,hfib]
    have hsum1 : ∑ p ∈ Fab,(2*(Nat.choose (p.1+2) 3 : ℤ)) =
        PC n (2*PX ^ 5*(G 2 3*G 1 0)):=by
      have hm : 2*PX ^ 5*(G 2 3*G 1 0)=(2 : ℤ) • (PX ^ 5*(G 2 3*G 1 0)):=by
        rw [zsmul_eq_mul];ring
      rw [hm,map_zsmul,coeff_X_pow_G2 5 2 3 1 0 n (by norm_num) (by norm_num),zsmul_eq_mul,Finset.mul_sum]
      let Fab_pos:=Fab.filter (fun p => 1 ≤ p.1)
      have hdrop : ∑ p ∈ Fab,(2 : ℤ)*(Nat.choose (p.1+2) 3 : ℤ) =
          ∑ p ∈ Fab_pos,(2 : ℤ)*(Nat.choose (p.1+2) 3 : ℤ):=by
        dsimp only [Fab_pos]
        rw [Finset.sum_filter (s:=Fab) (p:=fun (p : ℕ × ℕ) => 1 ≤ p.1)]
        apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
        by_cases ha : 1 ≤ a
        · simp [ha]
        · have ha0 : a=0:=by omega
          simp [ha0]
      rw [hdrop]
      apply Finset.sum_bij (fun p _ => (p.1 - 1,p.2))
      · intro ⟨a,b⟩ hp;simp only [Fab_pos,Fab,mf,mp,mr] at hp ⊢
        exact ⟨⟨by omega,by omega⟩,by omega⟩
      · intro ⟨a1,b1⟩ h1 ⟨a2,b2⟩ h2 heq
        simp only [Fab_pos,Fab,mf] at h1 h2
        simp only [Prod.mk.injEq] at heq ⊢;exact ⟨by omega,heq.2⟩
      · intro ⟨a',b⟩ hq;simp only [mf,mp,mr] at hq
        refine ⟨(a'+1,b),?_,by simp⟩
        simp only [Fab_pos,Fab,mf,mp,mr]
        exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩
      · intro ⟨a,b⟩ hp;simp only [Fab_pos,mf] at hp
        have ha1 : a - 1+3=a+2:=by omega
        simp [ha1,Nat.choose_zero_right]
    have hsum2 : ∑ p ∈ Fab,(((p.2 : ℤ)+2)*(Nat.choose (p.1+2) 2 : ℤ)) =
        PC n (PX ^ 3*(G 2 2*G 1 1)+PX ^ 3*(G 2 2*G 1 0)):=by
      have hfab1 : Fab=(R2 n).filter (fun p => 2*p.1+1*p.2+3=n):=by
        ext p;simp only [Fab,mf,mp,mr,one_mul]
      rw [map_add,coeff_X_pow_G2 3 2 2 1 1 n (by norm_num) (by norm_num),
        coeff_X_pow_G2 3 2 2 1 0 n (by norm_num) (by norm_num),← Finset.sum_add_distrib,hfab1]
      apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
      simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
    rw [Finset.sum_add_distrib,hsum1,hsum2];simp only [map_add];ring
  have hc3b1 : (S3b1.ncard : ℤ)=PC n (PX ^ 6*G 3 2*G 2 0):=by
    rw [mul_assoc,coeff_X_pow_G2 6 3 2 2 0 n (by norm_num) (by norm_num)]
    let Fbd:=(R2 n).filter (fun p => 3*p.1+2*p.2+3=n)
    let F:=(Fbd×ˢ(rn n)×ˢ(rn n)).filter
      (fun q => q.2.1 < q.1.1+1∧1 ≤ q.2.2∧q.2.2 ≤ q.2.1)
    have hcard : (S3b1.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S3b1 F
        (fun q => let b:=q.1.1;let d:=q.1.2;let u:=q.2.1;let x5:=q.2.2
          let a:=b+d;vec6 0 (1+a) (2+a+b) (2+a+b - u) 0 x5)
      · intro q1 h1 q2 h2 heq
        rcases q1 with ⟨⟨b1,d1⟩,u1,z1⟩;rcases q2 with ⟨⟨b2,d2⟩,u2,z2⟩
        simp only [F,Fbd,mf,mp,mr] at h1 h2;try dsimp only at h1 h2
        have hb1:=congrFun heq 1;have hb2:=congrFun heq 2;have hb3:=congrFun heq 3;have hb5:=congrFun heq 5
        dsimp [vec6] at hb1 hb2 hb3 hb5
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega,hb5⟩
      · ext x;simp only [S3b1,S_R3,R3Cond,mo,mi,mc,F,Fbd,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hm⟩,hs⟩,hx4,hx5,h13,h2le⟩
          set b:=x 2 - x 1 - 1;set d:=(x 1 - 1) - b;set u:=x 2 - x 3;set z:=x 5
          refine ⟨((b,d),u,z),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
            by dsimp only;omega,by dsimp only;omega⟩,
            by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨b,d⟩,u,z⟩,⟨⟨⟨⟨_,_⟩,hbd⟩,_,_⟩,hu,hz1,hzu⟩,rfl⟩
          dsimp only at hbd hu hz1 hzu ⊢
          refine ⟨⟨⟨rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,Or.inr (Or.inl ⟨by dsimp [vec6];omega,Or.inl (by dsimp [vec6];omega)⟩)⟩,
            by dsimp [vec6];omega⟩,rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega⟩
    have hfib : (F.card : ℤ)=∑ p ∈ Fbd,(Nat.choose (p.1+1) 2 : ℤ):=by
      have hf1 : F.card=∑ p ∈ Fbd,∑ u ∈ range (p.1+1),u:=by
        have hsig : F.card=∑ p ∈ Fbd,((range (p.1+1)).sigma (fun u => Ico 1 (u+1))).card:=by
          rw [← Finset.card_sigma]
          apply Finset.card_bij (fun q _ => ⟨q.1,⟨q.2.1,q.2.2⟩⟩)
          · intro q hq;simp only [F,mf,mp,mr,mem_sigma,mem_Ico] at hq ⊢
            exact ⟨hq.1.1,hq.2.1,hq.2.2.1,by omega⟩
          · intro q1 _ q2 _ heq
            rcases q1 with ⟨bd1,u1,z1⟩;rcases q2 with ⟨bd2,u2,z2⟩
            have hbd : bd1=bd2:=congrArg Sigma.fst heq;subst hbd
            have hrest:=eq_of_heq (Sigma.mk.inj heq).2
            have hu : u1=u2:=congrArg Sigma.fst hrest;subst hu
            have hz : z1=z2:=eq_of_heq (Sigma.mk.inj hrest).2;rw [hz]
          · intro ⟨⟨b,d⟩,⟨u,z⟩⟩ hq
            simp only [Fbd,mem_sigma,mf,mp,mr,mem_Ico] at hq
            refine ⟨((b,d),u,z),?_,rfl⟩
            simp only [F,Fbd,mf,mp,mr]
            exact ⟨⟨hq.1,by omega,by omega⟩,hq.2.1,hq.2.2.1,by omega⟩
        rw [hsig]
        apply Finset.sum_congr rfl;intro p _
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl;intro u _;simp [Nat.card_Ico]
      rw [hf1,Nat.cast_sum];simp only [Nat.cast_sum]
      apply Finset.sum_congr rfl;intro ⟨b,d⟩ _
      dsimp only;rw [← Nat.cast_sum,sum_range_self]
    rw [hcard,hfib]
    let Fbd_pos:=Fbd.filter (fun p => 1 ≤ p.1)
    have hdrop : ∑ p ∈ Fbd,(Nat.choose (p.1+1) 2 : ℤ)=∑ p ∈ Fbd_pos,(Nat.choose (p.1+1) 2 : ℤ):=by
      dsimp only [Fbd_pos]
      rw [Finset.sum_filter (s:=Fbd) (p:=fun (p : ℕ × ℕ) => 1 ≤ p.1)]
      apply Finset.sum_congr rfl;intro ⟨b,d⟩ _
      by_cases hb : 1 ≤ b
      · simp [hb]
      · have hb0 : b=0:=by omega
        simp [hb0]
    rw [hdrop]
    apply Finset.sum_bij (fun p _ => (p.1 - 1,p.2))
    · intro ⟨b,d⟩ hp;simp only [Fbd_pos,Fbd,mf,mp,mr] at hp ⊢
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · intro ⟨b1,d1⟩ h1 ⟨b2,d2⟩ h2 heq
      simp only [Fbd_pos,Fbd,mf] at h1 h2
      simp only [Prod.mk.injEq] at heq ⊢;exact ⟨by omega,heq.2⟩
    · intro ⟨b',d⟩ hq;simp only [mf,mp,mr] at hq
      refine ⟨(b'+1,d),?_,by simp⟩
      simp only [Fbd_pos,Fbd,mf,mp,mr]
      exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩
    · intro ⟨b,d⟩ hp;simp only [Fbd_pos,mf] at hp
      have hb1 : b - 1+2=b+1:=by omega
      simp [hb1,Nat.choose_zero_right]
  have hc3b2 : (S3b2.ncard : ℤ)=PC n
      (PX ^ 4*(G 3 2*G 1 0)+PX ^ 5*(G 3 1*G 1 1)):=by
    let Fad:=(R2 n).filter (fun p => 3*p.1+p.2+4=n)
    let F:=(Fad×ˢ(rn n)×ˢ(rn n)).filter
      (fun q => q.2.1 < q.1.1+q.1.2+2∧1 ≤ q.2.2∧q.2.2 ≤ min q.2.1 (q.1.1+1))
    have hcard : (S3b2.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S3b2 F
        (fun q => let a:=q.1.1;let d:=q.1.2;let u:=q.2.1;let x5:=q.2.2
          let b:=a+1+d;vec6 0 (1+a) (2+a+b) (2+a+b - u) 0 x5)
      · intro q1 h1 q2 h2 heq
        rcases q1 with ⟨⟨a1,d1⟩,u1,z1⟩;rcases q2 with ⟨⟨a2,d2⟩,u2,z2⟩
        simp only [F,Fad,mf,mp,mr] at h1 h2;try dsimp only at h1 h2
        have hb1:=congrFun heq 1;have hb2:=congrFun heq 2;have hb3:=congrFun heq 3;have hb5:=congrFun heq 5
        dsimp [vec6] at hb1 hb2 hb3 hb5
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega,hb5⟩
      · ext x;simp only [S3b2,S_R3,R3Cond,mo,mi,mc,F,Fad,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hm⟩,hs⟩,hx4,hx5,h13,h2gt⟩
          set a:=x 1 - 1;set d:=x 2 - 2*x 1 - 1;set u:=x 2 - x 3;set z:=x 5
          refine ⟨((a,d),u,z),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
            by dsimp only;omega,by dsimp only;omega⟩,
            by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨a,d⟩,u,z⟩,⟨⟨⟨⟨_,_⟩,had⟩,_,_⟩,hu,hz1,hzu⟩,rfl⟩
          dsimp only at had hu hz1 hzu ⊢
          refine ⟨⟨⟨rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,Or.inr (Or.inl ⟨by dsimp [vec6];omega,Or.inl (by dsimp [vec6];omega)⟩)⟩,
            by dsimp [vec6];omega⟩,rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega⟩
    have hfib : (F.card : ℤ)=∑ p ∈ Fad,((Nat.choose (p.1+2) 2 : ℤ)+(p.2 : ℤ)*((p.1 : ℤ)+1)):=by
      have hf1 : F.card=∑ p ∈ Fad,∑ u ∈ range (p.1+p.2+2),min u (p.1+1):=by
        have hsig : F.card=∑ p ∈ Fad,((range (p.1+p.2+2)).sigma (fun u => Ico 1 (min u (p.1+1)+1))).card:=by
          rw [← Finset.card_sigma]
          apply Finset.card_bij (fun q _ => ⟨q.1,⟨q.2.1,q.2.2⟩⟩)
          · intro q hq;simp only [F,mf,mp,mr,mem_sigma,mem_Ico] at hq ⊢
            exact ⟨hq.1.1,hq.2.1,hq.2.2.1,by omega⟩
          · intro q1 _ q2 _ heq
            rcases q1 with ⟨ad1,u1,z1⟩;rcases q2 with ⟨ad2,u2,z2⟩
            have had : ad1=ad2:=congrArg Sigma.fst heq;subst had
            have hrest:=eq_of_heq (Sigma.mk.inj heq).2
            have hu : u1=u2:=congrArg Sigma.fst hrest;subst hu
            have hz : z1=z2:=eq_of_heq (Sigma.mk.inj hrest).2;rw [hz]
          · intro ⟨⟨a,d⟩,⟨u,z⟩⟩ hq
            simp only [Fad,mem_sigma,mf,mp,mr,mem_Ico] at hq
            refine ⟨((a,d),u,z),?_,rfl⟩
            simp only [F,Fad,mf,mp,mr]
            exact ⟨⟨hq.1,by omega,by omega⟩,hq.2.1,hq.2.2.1,by omega⟩
        rw [hsig]
        apply Finset.sum_congr rfl;intro p _
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl;intro u _;simp [Nat.card_Ico]
      rw [hf1,Nat.cast_sum];simp only [Nat.cast_sum]
      apply Finset.sum_congr rfl;intro ⟨a,d⟩ _
      dsimp only
      rw [show a+d+2=(a+2)+d by omega,Finset.sum_range_add]
      have h1 : ∑ u ∈ range (a+2),min u (a+1)=Nat.choose (a+2) 2:=by
        have : ∑ u ∈ range (a+2),min u (a+1)=∑ u ∈ range (a+2),u:=by
          apply Finset.sum_congr rfl;intro u hu;rw [mr] at hu;omega
        rw [this,sum_range_self (a+1)]
      have h2 : ∑ k ∈ range d,min (a+2+k) (a+1)=d*(a+1):=by
        have : ∑ k ∈ range d,min (a+2+k) (a+1)=∑ _k ∈ range d,(a+1):=by
          apply Finset.sum_congr rfl;intro k _;omega
        rw [this,Finset.sum_const,Finset.card_range,smul_eq_mul]
      have h1z : ∑ u ∈ range (a+2),((min u (a+1) : ℕ) : ℤ)=(Nat.choose (a+2) 2 : ℤ):=by
        exact_mod_cast h1
      have h2z : ∑ k ∈ range d,((min (a+2+k) (a+1) : ℕ) : ℤ)=(d : ℤ)*((a : ℕ)+1):=by
        exact_mod_cast h2
      rw [h1z,h2z]
    rw [hcard,hfib,Finset.sum_add_distrib,map_add,
      coeff_X_pow_G2 4 3 2 1 0 n (by norm_num) (by norm_num),
      coeff_X_pow_G2 5 3 1 1 1 n (by norm_num) (by norm_num)]
    have hFad1 : Fad=(R2 n).filter (fun p => 3*p.1+1*p.2+4=n):=by
      ext p;simp only [Fad,mf,mp,mr,one_mul]
    congr 1
    · rw [hFad1]
      apply Finset.sum_congr rfl;intro ⟨a,d⟩ _;simp [Nat.choose_zero_right]
    · let Fad_pos:=Fad.filter (fun p => 1 ≤ p.2)
      have hdrop : ∑ p ∈ Fad,(p.2 : ℤ)*((p.1 : ℤ)+1)=∑ p ∈ Fad_pos,(p.2 : ℤ)*((p.1 : ℤ)+1):=by
        dsimp only [Fad_pos]
        rw [Finset.sum_filter (s:=Fad) (p:=fun (p : ℕ × ℕ) => 1 ≤ p.2)]
        apply Finset.sum_congr rfl;intro ⟨a,d⟩ _
        by_cases hd : 1 ≤ d
        · simp [hd]
        · have hd0 : d=0:=by omega
          simp [hd0]
      rw [hdrop]
      apply Finset.sum_bij (fun p _ => (p.1,p.2 - 1))
      · intro ⟨a,d⟩ hp;simp only [Fad_pos,Fad,mf,mp,mr] at hp ⊢
        exact ⟨⟨by omega,by omega⟩,by omega⟩
      · intro ⟨a1,d1⟩ h1 ⟨a2,d2⟩ h2 heq
        simp only [Fad_pos,Fad,mf] at h1 h2
        simp only [Prod.mk.injEq] at heq ⊢;exact ⟨heq.1,by omega⟩
      · intro ⟨a,d'⟩ hq;simp only [mf,mp,mr] at hq
        refine ⟨(a,d'+1),?_,by simp⟩
        simp only [Fad_pos,Fad,mf,mp,mr]
        exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩
      · intro ⟨a,d⟩ hp;simp only [Fad_pos,mf] at hp
        have hd : 1 ≤ d:=hp.2
        have hd' : ((d - 1 : ℕ) : ℤ)+1=(d : ℤ):=by omega
        simp [Nat.choose_one_right,hd'];ring
  have hc3c : (S3c.ncard : ℤ)=PC n (PX ^ 3*G 3 0*G 1 0):=by
    rw [mul_assoc,coeff_X_pow_G2 3 3 0 1 0 n (by norm_num) (by norm_num)]
    let F:=(R2 n).filter (fun p => 3*p.1+p.2+3=n)
    have hcard : (S3c.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S3c F
        (fun p => vec6 0 (1+p.1) (2+2*p.1+p.2) (1+p.1) 0 (1+p.1))
      · intro p1 _ p2 _ heq
        rcases p1 with ⟨a1,d1⟩;rcases p2 with ⟨a2,d2⟩
        have hb1:=congrFun heq 1;have hb2:=congrFun heq 2;dsimp [vec6] at hb1 hb2
        simp only [Prod.mk.injEq];exact ⟨by omega,by omega⟩
      · ext x;simp only [S3c,S_R3,R3Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hm⟩,hs⟩,hx4,hx5,h13⟩
          have hx5eq : x 5=x 1:=by
            rcases hm with hm4 | ⟨_,hlt | ⟨_,h51⟩⟩ | ⟨_,_⟩ <;> omega
          refine ⟨(x 1 - 1,x 2 - 2*x 1),⟨⟨by omega,by omega⟩,by omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨a,d⟩,⟨⟨_,_⟩,had⟩,rfl⟩
          refine ⟨⟨⟨rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,Or.inr (Or.inl ⟨by dsimp [vec6];omega,Or.inr ⟨rfl,rfl⟩⟩)⟩,
            by dsimp [vec6];omega⟩,rfl,by dsimp [vec6];omega,rfl⟩
    have hF1 : F=(R2 n).filter (fun p => 3*p.1+1*p.2+3=n):=by
      ext p;simp only [F,mf,mp,mr,one_mul]
    rw [hcard,Finset.card_eq_sum_ones,Nat.cast_sum,hF1]
    apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
  have hc3d : (S3d.ncard : ℤ)=PC n (PX ^ 3*G 2 0*G 1 0):=by
    rw [mul_assoc,coeff_X_pow_G2 3 2 0 1 0 n (by norm_num) (by norm_num)]
    let F:=(R2 n).filter (fun p => 2*p.1+p.2+3=n)
    have hcard : (S3d.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S3d F
        (fun p => vec6 0 (1+p.1) (2+p.1+p.2) (2+p.1+p.2) 0 0)
      · intro p1 _ p2 _ heq
        rcases p1 with ⟨a1,b1⟩;rcases p2 with ⟨a2,b2⟩
        have hb1:=congrFun heq 1;have hb2:=congrFun heq 2;dsimp [vec6] at hb1 hb2
        simp only [Prod.mk.injEq];exact ⟨by omega,by omega⟩
      · ext x;simp only [S3d,S_R3,R3Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx1,hx12,hd1,hd2,hd3,hx3,hm⟩,hs⟩,hx4,hx5⟩
          have hx32 : x 3=x 2:=by
            rcases hm with hm4 | ⟨h5,_⟩ | ⟨_,h32⟩ <;> omega
          refine ⟨(x 1 - 1,x 2 - x 1 - 1),⟨⟨by omega,by omega⟩,by omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨a,b⟩,⟨⟨_,_⟩,hab⟩,rfl⟩
          refine ⟨⟨⟨rfl,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,by dsimp [vec6];omega,by dsimp [vec6];omega,
            by dsimp [vec6];omega,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩,
            by dsimp [vec6];omega⟩,rfl,rfl⟩
    have hF1 : F=(R2 n).filter (fun p => 2*p.1+1*p.2+3=n):=by
      ext p;simp only [F,mf,mp,mr,one_mul]
    rw [hcard,Finset.card_eq_sum_ones,Nat.cast_sum,hF1]
    apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
  rw [hsplit,hc3a,hc3b1,hc3b2,hc3c,hc3d,U_R3]
  have h1 : PX ^ 3*(2*PX ^ 2*G 2 3*G 1 0+G 2 2*(G 1 1+G 1 0)) +
      PX ^ 6*G 3 2*G 2 0 +
      PX ^ 4*(G 3 2*G 1 0+PX*G 3 1*G 1 1) +
      PX ^ 3*G 3 0*G 1 0+PX ^ 3*G 2 0*G 1 0 =
      (2*PX ^ 5*(G 2 3*G 1 0)+PX ^ 3*(G 2 2*G 1 1)+PX ^ 3*(G 2 2*G 1 0)) +
      PX ^ 6*G 3 2*G 2 0 +
      (PX ^ 4*(G 3 2*G 1 0)+PX ^ 5*(G 3 1*G 1 1)) +
      PX ^ 3*G 3 0*G 1 0+PX ^ 3*G 2 0*G 1 0:=by ring
  rw [h1];simp only [map_add]
private def M0_R6 : PowerSeries ℤ:=G 3 0*G 3 0*G 6 0*G 2 0
private def M1_R6 : PowerSeries ℤ :=
  G 3 0*(G 3 1*G 6 0*G 2 0+G 3 0*G 6 1*G 2 0+G 3 0*G 6 0*G 2 1 - 2*G 3 0*G 6 0*G 2 0)
private def M2_R6 : PowerSeries ℤ:=M1_R6+M0_R6
private def M3_R6 : PowerSeries ℤ:=M1_R6+2*M0_R6
private def U_R6 : PowerSeries ℤ :=
  PX ^ 4*(2*G 3 0*G 1 0+PX ^ 4*G 4 0*G 3 0*G 1 0) +
  PX ^ 4*G 3 0*G 1 0 +
  (PX ^ 4+PX ^ 5+PX ^ 7)*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0) +
  PX ^ 8*(G 6 1*G 2 0+G 6 0*G 2 1) +
  (PX ^ 7+PX ^ 8+PX ^ 10)*M2_R6 +
  PX ^ 11*M3_R6 +
  (PX ^ 8+PX ^ 10+PX ^ 11)*M2_R6 +
  PX ^ 7*M1_R6 +
  G 3 0*G 6 0*G 1 0*((PX ^ 7+PX ^ 10)+(PX ^ 10+PX ^ 13)*G 4 0)
private lemma sum_add_one_G6_G2 (c n : ℕ) :
    ∑ p ∈ (R2 n).filter (fun p => 6*p.1+2*p.2+c=n),
      ((p.1 : ℤ)+(p.2 : ℤ)+1) =
      PC n (PX ^ c*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0)):=by
  have hmul : PX ^ c*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0) =
      PX ^ c*(G 6 1*G 2 0)+PX ^ c*(G 6 0*G 2 1) -
      PX ^ c*(G 6 0*G 2 0):=by ring
  rw [hmul,map_sub,map_add,
    coeff_X_pow_G2 c 6 1 2 0 n (by norm_num) (by norm_num),
    coeff_X_pow_G2 c 6 0 2 1 n (by norm_num) (by norm_num),
    coeff_X_pow_G2 c 6 0 2 0 n (by norm_num) (by norm_num),
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
  simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
private lemma sum_add_two_G6_G2 (c n : ℕ) :
    ∑ p ∈ (R2 n).filter (fun p => 6*p.1+2*p.2+c=n),
      ((p.1 : ℤ)+(p.2 : ℤ)+2) =
      PC n (PX ^ c*(G 6 1*G 2 0+G 6 0*G 2 1)):=by
  have hmul : PX ^ c*(G 6 1*G 2 0+G 6 0*G 2 1) =
      PX ^ c*(G 6 1*G 2 0)+PX ^ c*(G 6 0*G 2 1):=by ring
  rw [hmul,map_add,
    coeff_X_pow_G2 c 6 1 2 0 n (by norm_num) (by norm_num),
    coeff_X_pow_G2 c 6 0 2 1 n (by norm_num) (by norm_num),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
  simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
private lemma sum_M1_R6 (c n : ℕ) :
    ∑ p ∈ (R4 n).filter
      (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+c=n),
      ((p.2.1 : ℤ)+(p.2.2.1 : ℤ)+(p.2.2.2 : ℤ)+1) =
      PC n (PX ^ c*M1_R6):=by
  have hmul : PX ^ c*M1_R6 =
      PX ^ c*(G 3 0*G 3 1*G 6 0*G 2 0) +
      PX ^ c*(G 3 0*G 3 0*G 6 1*G 2 0) +
      PX ^ c*(G 3 0*G 3 0*G 6 0*G 2 1) -
      (2 : ℤ) • (PX ^ c*(G 3 0*G 3 0*G 6 0*G 2 0)):=by
    rw [M1_R6,zsmul_eq_mul];ring
  rw [hmul,map_sub,map_add,map_add,map_zsmul,zsmul_eq_mul,
    coeff_X_pow_G4 c 3 0 3 1 6 0 2 0 n (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G4 c 3 0 3 0 6 1 2 0 n (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G4 c 3 0 3 0 6 0 2 1 n (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G4 c 3 0 3 0 6 0 2 0 n (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro ⟨p,q,v0,s⟩ _
  simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
private lemma sum_M2_R6 (c n : ℕ) :
    ∑ p ∈ (R4 n).filter
      (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+c=n),
      ((p.2.1 : ℤ)+(p.2.2.1 : ℤ)+(p.2.2.2 : ℤ)+2) =
      PC n (PX ^ c*M2_R6):=by
  have hmul : PX ^ c*M2_R6=PX ^ c*M1_R6+PX ^ c*M0_R6:=by
    rw [M2_R6];ring
  rw [hmul,map_add,← sum_M1_R6 c n,M0_R6,
    coeff_X_pow_G4 c 3 0 3 0 6 0 2 0 n (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨p,q,v0,s⟩ _
  simp only [Nat.choose_zero_right];push_cast;ring
private lemma sum_M3_R6 (c n : ℕ) :
    ∑ p ∈ (R4 n).filter
      (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+c=n),
      ((p.2.1 : ℤ)+(p.2.2.1 : ℤ)+(p.2.2.2 : ℤ)+3) =
      PC n (PX ^ c*M3_R6):=by
  have hmul : PX ^ c*M3_R6=PX ^ c*M1_R6+(2 : ℤ) • (PX ^ c*M0_R6):=by
    rw [M3_R6,zsmul_eq_mul];ring
  rw [hmul,map_add,map_zsmul,zsmul_eq_mul,← sum_M1_R6 c n,M0_R6,
    coeff_X_pow_G4 c 3 0 3 0 6 0 2 0 n (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨p,q,v0,s⟩ _
  simp only [Nat.choose_zero_right];push_cast;ring
private lemma ncard_R6b (n : ℕ) :
    (({x ∈ S_R6 n | x 5=0} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 4*(2*G 3 0*G 1 0+PX ^ 4*G 4 0*G 3 0*G 1 0)):=by
  let S6b : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5=0}
  let Fac:=(R2 n).filter (fun p => 3*p.1+p.2+4=n)
  let F:=(Fac×ˢ(rn n)).filter (fun q => q.1.2 - q.1.1 ≤ q.2∧q.2 ≤ q.1.2+1)
  have hcard : (S6b.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S6b F
      (fun q => vec6 (1+q.1.1) (1+q.1.1) (2+q.1.1+q.1.2) (1+q.1.1+q.2) (1+q.1.1) 0)
    · intro q1 h1 q2 h2 heq
      rcases q1 with ⟨⟨a1,c1⟩,b1⟩;rcases q2 with ⟨⟨a2,c2⟩,b2⟩
      have h0:=congrFun heq 0;have h2':=congrFun heq 2;have h3:=congrFun heq 3
      dsimp [vec6] at h0 h2' h3
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega⟩
    · ext x;simp only [S6b,S_R6,R6Cond,mo,mi,mc,F,Fac,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,h1,h2,h3,h4,hc1,hc2,hc3,hc5⟩,hs⟩,hx5⟩
        obtain ⟨h3lo,h4lo,h3hi,h4hi,h40,_⟩:=hc5 hx5
        have hx4eq : x 4=x 0:=by omega
        have hx2le : x 1+x 2 ≤ x 0+x 3+x 4:=h40 hx4eq (by omega)
        set a:=x 0 - 1;set c:=x 2 - x 0 - 1;set b:=x 3 - x 0
        refine ⟨((a,c),b),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
          by dsimp only;omega⟩,by dsimp only;omega,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,c⟩,b⟩,⟨⟨⟨⟨_,_⟩,hac⟩,_⟩,hblo,hbhi⟩,rfl⟩
        try dsimp only at hac hblo hbhi ⊢
        refine ⟨⟨?_,by simp only [vec6_0,vec6_1,vec6_2];omega⟩,rfl⟩
        try dsimp only [R6Cond]
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨by omega,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,by omega,fun _ => by omega,fun _ => ⟨by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,fun _ => by omega,
          fun _ => ⟨by omega,by omega,by omega,by omega,fun _ _ => by omega,fun _ _ => by omega⟩⟩
  have hfib : (F.card : ℤ)=∑ p ∈ Fac,((min p.1 p.2 : ℤ)+2):=by
    have hf1 : F.card=∑ p ∈ Fac,(min p.1 p.2+2):=by
      have hsig : F.card=∑ p ∈ Fac,(Icc (p.2 - p.1) (p.2+1)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma,mem_Icc] at hq ⊢
          exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,b1⟩;rcases q2 with ⟨p2,b2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
        · intro ⟨⟨a,c⟩,b⟩ hq
          simp only [Fac,mem_sigma,mf,mp,mr,mem_Icc] at hq
          refine ⟨((a,c),b),?_,rfl⟩
          simp only [F,Fac,mf,mp,mr]
          exact ⟨⟨hq.1,by omega⟩,hq.2⟩
      rw [hsig]
      apply Finset.sum_congr rfl;intro ⟨a,c⟩ _;simp [Nat.card_Icc];omega
    rw [hf1,Nat.cast_sum];push_cast;rfl
  have hmin : ∑ p ∈ Fac,((min p.1 p.2 : ℤ)+2) =
      ∑ p ∈ Fac,(2 : ℤ)+∑ p ∈ Fac,(min p.1 p.2 : ℤ):=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro ⟨a,c⟩ _;ring
  have ht1 : ∑ p ∈ Fac,(2 : ℤ)=PC n (PX ^ 4*(2*G 3 0*G 1 0)):=by
    have hm : PX ^ 4*(2*G 3 0*G 1 0)=(2 : ℤ) • (PX ^ 4*(G 3 0*G 1 0)):=by
      rw [zsmul_eq_mul];ring
    have hFac : Fac=(R2 n).filter (fun p => 3*p.1+1*p.2+4=n):=by
      ext p;simp only [Fac,mf,mp,mr,one_mul]
    rw [hm,map_zsmul,zsmul_eq_mul,coeff_X_pow_G2 4 3 0 1 0 n (by norm_num) (by norm_num),
      Finset.mul_sum,hFac]
    apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
  have ht2 : ∑ p ∈ Fac,(min p.1 p.2 : ℤ)=PC n (PX ^ 8*(G 4 0*G 3 0*G 1 0)):=by
    rw [coeff_X_pow_G3 8 4 0 3 0 1 0 n (by norm_num) (by norm_num) (by norm_num)]
    let F3:=(R3 n).filter
      (fun q => 4*q.1+3*q.2.1+1*q.2.2+8=n)
    have hnat : ∑ p ∈ Fac,min p.1 p.2=F3.card:=by
      have hf : ∑ p ∈ Fac,min p.1 p.2=((Fac.sigma (fun p => range (min p.1 p.2)))).card:=by
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl;intro p _;simp
      rw [hf]
      apply Finset.card_bij (fun ⟨⟨a,c⟩,k⟩ _ => (k,a - 1 - k,c - 1 - k))
      · intro ⟨⟨a,c⟩,k⟩ hk;simp only [Fac,mem_sigma,mf,mp,mr] at hk
        simp only [F3,mf,mp,mr]
        exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
      · intro ⟨⟨a1,c1⟩,k1⟩ h1 ⟨⟨a2,c2⟩,k2⟩ h2 heq
        simp only [Fac,mem_sigma,mf,mp,mr] at h1 h2
        simp only [Prod.mk.injEq] at heq
        have hk : k1=k2:=heq.1
        have ha : a1=a2:=by omega
        have hc : c1=c2:=by omega
        subst hk ha hc;rfl
      · intro ⟨k,d1,d2⟩ hq
        simp only [F3,mf,mp,mr] at hq
        refine ⟨⟨(1+k+d1,1+k+d2),k⟩,?_,?_⟩
        · simp only [Fac,mem_sigma,mf,mp,mr]
          exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩
        · simp only [Prod.mk.injEq];exact ⟨trivial,by omega,by omega⟩
    rw [show (∑ p ∈ Fac,(min p.1 p.2 : ℤ))=((∑ p ∈ Fac,min p.1 p.2 : ℕ) : ℤ) by push_cast;rfl,
      hnat,Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro q _;simp [Nat.choose_zero_right]
  have hmul : PX ^ 4*(2*G 3 0*G 1 0+PX ^ 4*G 4 0*G 3 0*G 1 0) =
      PX ^ 4*(2*G 3 0*G 1 0)+PX ^ 8*(G 4 0*G 3 0*G 1 0):=by ring
  rw [hcard,hfib,hmin,ht1,ht2,hmul,map_add]
private lemma card_filter_F2_range (n c m : ℕ) (hmc : m ≤ c) :
    ((((R2 n).filter (fun p => 6*p.1+2*p.2+c=n) ×ˢ
        (rn n)).filter (fun q => q.2 < q.1.1+q.1.2+m)).card : ℤ) =
      ∑ p ∈ (R2 n).filter (fun p => 6*p.1+2*p.2+c=n),
        ((p.1 : ℤ)+(p.2 : ℤ)+m):=by
  let F2:=(R2 n).filter (fun p => 6*p.1+2*p.2+c=n)
  let F:=(F2×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2+m)
  have hsig : F.card=∑ p ∈ F2,(range (p.1+p.2+m)).card:=by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
    · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢
      exact ⟨hq.1.1,hq.2⟩
    · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,j1⟩;rcases q2 with ⟨p2,j2⟩
      have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
      exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
    · intro ⟨p,j⟩ hq
      simp only [F2,mem_sigma,mf,mp,mr] at hq
      refine ⟨(p,j),?_,rfl⟩
      simp only [F,F2,mf,mp,mr]
      exact ⟨⟨hq.1,by omega⟩,hq.2⟩
  have hnat : F.card=∑ p ∈ F2,(p.1+p.2+m):=by
    rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
  rw [hnat,Nat.cast_sum];push_cast;rfl
private lemma card_filter_F4_range (n c m : ℕ) (hmc : m ≤ c) :
    ((((R4 n).filter
        (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+c=n) ×ˢ
        (rn n)).filter (fun q => q.2 < q.1.2.1+q.1.2.2.1+q.1.2.2.2+m)).card : ℤ) =
      ∑ p ∈ (R4 n).filter
        (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+c=n),
        ((p.2.1 : ℤ)+(p.2.2.1 : ℤ)+(p.2.2.2 : ℤ)+m):=by
  let F4:=(R4 n).filter
    (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+c=n)
  let F:=(F4×ˢ(rn n)).filter (fun q => q.2 < q.1.2.1+q.1.2.2.1+q.1.2.2.2+m)
  have hsig : F.card=∑ p ∈ F4,(range (p.2.1+p.2.2.1+p.2.2.2+m)).card:=by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
    · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢
      exact ⟨hq.1.1,hq.2⟩
    · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,j1⟩;rcases q2 with ⟨p2,j2⟩
      have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
      exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
    · intro ⟨p,j⟩ hq
      simp only [F4,mem_sigma,mf,mp,mr] at hq
      refine ⟨(p,j),?_,rfl⟩
      simp only [F,F4,mf,mp,mr]
      exact ⟨⟨hq.1,by omega⟩,hq.2⟩
  have hnat : F.card=∑ p ∈ F4,(p.2.1+p.2.2.1+p.2.2.2+m):=by
    rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
  rw [hnat,Nat.cast_sum];push_cast;rfl
private lemma r6a_d33_0_mod_card (n c m a0 c0 d0 rv rt : ℕ)
    (hrv : rv < 2) (hrt : rt < 2) (_hm1 : 1 ≤ m) (hmc : m ≤ c)
    (h1 : c0=d0+m) (h2 : 2*d0=c0+rt) (h3 : a0=1+rv) (h4 : c=2*a0+c0)
    (h5 : a0+1 ≤ c0) (h6 : 2*m+rt ≤ 2+rv+1∧2+rv ≤ 2*m+rt) :
    (({x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
        (x 5 - 1) % 2=rv∧(2*x 3+x 4 - x 0 - x 2) % 2=rt} : Set (Fin 6→ℕ)).ncard : ℤ) =
      ∑ p ∈ (R2 n).filter (fun p => 6*p.1+2*p.2+c=n),
        ((p.1 : ℤ)+(p.2 : ℤ)+m):=by
  let S:={x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
    (x 5 - 1) % 2=rv∧(2*x 3+x 4 - x 0 - x 2) % 2=rt}
  let F2:=(R2 n).filter (fun p => 6*p.1+2*p.2+c=n)
  let F:=(F2×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2+m)
  rw [← card_filter_F2_range n c m hmc]
  apply set_ncard_eq_card_image S F
    (fun q => vec6 (a0+2*q.1.1) (a0+2*q.1.1) (c0+2*q.1.1+2*q.1.2)
      (d0+q.1.1+q.1.2+q.2) (a0+2*q.1.1) (a0+2*q.1.1))
  · intro q1 _ q2 _ heq
    rcases q1 with ⟨⟨v1,s1⟩,j1⟩;rcases q2 with ⟨⟨v2,s2⟩,j2⟩
    have hv:=congrFun heq 0;have hs:=congrFun heq 2;have hj:=congrFun heq 3
    dsimp [vec6] at hv hs hj
    simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega⟩
  · ext x;simp only [S,S_R6,R6Cond,mo,mi,mc,
      F,F2,mf,mp,mr]
    constructor
    · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,hl1,hl2,hl3,hl4,hc1,hc2,hc3,hc5⟩,hsum⟩,
        hx5,hd33eq,hd11lt,hrv_x,hrt_x⟩
      obtain ⟨hx4lo,hx5lo⟩:=hc3 hd33eq
      have hx45 : x 4=x 0∧x 5=x 0:=by omega
      let v0:=(x 5 - 1) / 2
      let d1:=x 0+x 2 - x 3 - x 4 - 1
      let j:=(2*x 3+x 4 - x 0 - x 2) / 2
      let s':=d1+j+1 - v0 - m
      have hv0 : 2*v0+rv=x 5 - 1:=by dsimp [v0];omega
      have hj : 2*j+rt=2*x 3+x 4 - x 0 - x 2:=by dsimp [j];omega
      have hs_ge : v0+m ≤ d1+j+1:=by omega
      refine ⟨((v0,s'),j),⟨⟨⟨⟨by dsimp [v0];omega,by dsimp [s',d1,j,v0];omega⟩,
        by dsimp [s',d1,j,v0];omega⟩,by dsimp [j];omega⟩,by dsimp [s',d1,j,v0];omega⟩,?_⟩
      funext i;fin_cases i <;> dsimp [vec6,s',d1,j,v0] <;> omega
    · rintro ⟨⟨⟨v0,s'⟩,j⟩,⟨⟨⟨⟨_,_⟩,hsum⟩,_⟩,hj⟩,rfl⟩
      try dsimp only at hsum hj ⊢
      simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
      refine ⟨⟨⟨by omega,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        fun _ => by omega,by omega,fun _ => by omega,fun _ => ⟨by omega,by omega⟩,
        fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
        fun _ => ⟨by omega,by omega,by omega,by omega,fun _ _ => by omega,fun _ _ => by omega⟩⟩,
        by omega⟩,by omega,trivial,by omega,by omega,by omega⟩
private lemma ncard_R6a_d33_0 (n : ℕ) :
    (({x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 4*G 3 0*G 1 0 +
        (PX ^ 4+PX ^ 5+PX ^ 7)*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0) +
        PX ^ 8*(G 6 1*G 2 0+G 6 0*G 2 1)):=by
  let S0 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1}
  let Sd0 : Set (Fin 6→ℕ):={x ∈ S0 | x 3+x 4=x 1+x 2}
  let S00 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
    (x 5 - 1) % 2=0∧(2*x 3+x 4 - x 0 - x 2) % 2=0}
  let S01 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
    (x 5 - 1) % 2=0∧(2*x 3+x 4 - x 0 - x 2) % 2=1}
  let S10 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
    (x 5 - 1) % 2=1∧(2*x 3+x 4 - x 0 - x 2) % 2=0}
  let S11 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
    (x 5 - 1) % 2=1∧(2*x 3+x 4 - x 0 - x 2) % 2=1}
  have hfin : S0.Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf0 : Sd0.Finite:=hfin.subset (fun _ h => h.1)
  have hf1 : S00.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have hf2 : S01.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have hf3 : S10.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have hf4 : S11.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have hu : S0=Sd0 ∪ (S00 ∪ (S01 ∪ (S10 ∪ S11))):=by
    ext x;simp only [S0,Sd0,S00,S01,S10,S11,Set.mem_union,mo]
    constructor
    · rintro ⟨⟨hr6,hs⟩,hx5,hd33⟩
      have hd1 : x 3+x 4 ≤ x 1+x 2:=hr6.2.2.2.1
      by_cases hd1e : x 3+x 4=x 1+x 2
      · exact Or.inl ⟨⟨⟨hr6,hs⟩,hx5,hd33⟩,hd1e⟩
      · have hd1lt : x 3+x 4 < x 1+x 2:=by omega
        have hr1 : (x 5 - 1) % 2=0∨(x 5 - 1) % 2=1:=by omega
        have hr2 : (2*x 3+x 4 - x 0 - x 2) % 2=0∨(2*x 3+x 4 - x 0 - x 2) % 2=1:=by omega
        rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
        · exact Or.inr (Or.inl ⟨⟨hr6,hs⟩,hx5,hd33,hd1lt,h1,h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hr6,hs⟩,hx5,hd33,hd1lt,h1,h2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hr6,hs⟩,hx5,hd33,hd1lt,h1,h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hr6,hs⟩,hx5,hd33,hd1lt,h1,h2⟩)))
    · rintro (h | h | h | h | h)
      · exact h.1
      · exact ⟨h.1,h.2.1,h.2.2.1⟩
      · exact ⟨h.1,h.2.1,h.2.2.1⟩
      · exact ⟨h.1,h.2.1,h.2.2.1⟩
      · exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hdisj1 : Disjoint Sd0 (S00 ∪ (S01 ∪ (S10 ∪ S11))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy) <;> simp only [Sd0,S00,S01,S10,S11,mo] at hx hy <;> omega
  have hdisj2 : Disjoint S00 (S01 ∪ (S10 ∪ S11)):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy) <;> simp only [S00,S01,S10,S11,mo] at hx hy <;> omega
  have hdisj3 : Disjoint S01 (S10 ∪ S11):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [S01,S10,S11,mo] at hx hy <;> omega
  have hdisj4 : Disjoint S10 S11:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [S10,S11,mo] at hx hy;omega
  have hsplit : (S0.ncard : ℤ)=(Sd0.ncard : ℤ)+(S00.ncard : ℤ)+(S01.ncard : ℤ)+(S10.ncard : ℤ)+(S11.ncard : ℤ):=by
    rw [hu,su hdisj1 hf0 (hf1.union (hf2.union (hf3.union hf4))),
      su hdisj2 hf1 (hf2.union (hf3.union hf4)),
      su hdisj3 hf2 (hf3.union hf4),
      su hdisj4 hf3 hf4]
    omega
  have hcd0 : (Sd0.ncard : ℤ)=PC n (PX ^ 4*G 3 0*G 1 0):=by
    let F:=(R2 n).filter (fun p => 3*p.1+1*p.2+4=n)
    have hcard : (Sd0.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image Sd0 F
        (fun p => vec6 (1+p.1) (1+p.1) (2+p.1+p.2) (2+p.1+p.2) (1+p.1) (1+p.1))
      · intro p1 _ p2 _ heq;rcases p1 with ⟨v1,m1⟩;rcases p2 with ⟨v2,m2⟩
        have h0:=congrFun heq 0;have h2:=congrFun heq 2;dsimp [vec6] at h0 h2
        exact Prod.ext (by omega) (by omega)
      · ext x;simp only [Sd0,S0,S_R6,R6Cond,mo,mi,mc,F,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,hl1,hl2,hl3,hl4,hc1,hc2,hc3,hc5⟩,hsum⟩,hx5,hd33⟩,hd11⟩
          obtain ⟨hx4lo,hx5lo⟩:=hc3 hd33
          have hx45 : x 4=x 0∧x 5=x 0:=by omega
          set v:=x 0 - 1;set m:=x 2 - x 0 - 1
          refine ⟨(v,m),⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨v,m⟩,⟨⟨_,_⟩,hvm⟩,rfl⟩
          try dsimp only at hvm ⊢
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨⟨⟨⟨by omega,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
            fun _ => by omega,by omega,fun _ => by omega,fun _ => ⟨by omega,by omega⟩,
            fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
            fun _ => ⟨by omega,by omega,by omega,by omega,fun _ _ => by omega,fun _ _ => by omega⟩⟩,
            by omega⟩,by omega,trivial⟩,by omega⟩
    rw [hcard,mul_assoc,coeff_X_pow_G2 4 3 0 1 0 n (by norm_num) (by norm_num),
      Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
  have hc00 : (S00.ncard : ℤ)=PC n (PX ^ 4*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0)):=by
    rw [← sum_add_one_G6_G2 4 n]
    exact r6a_d33_0_mod_card n 4 1 1 2 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc01 : (S01.ncard : ℤ)=PC n (PX ^ 5*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0)):=by
    rw [← sum_add_one_G6_G2 5 n]
    exact r6a_d33_0_mod_card n 5 1 1 3 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc10 : (S10.ncard : ℤ)=PC n (PX ^ 8*(G 6 1*G 2 0+G 6 0*G 2 1)):=by
    rw [← sum_add_two_G6_G2 8 n]
    exact r6a_d33_0_mod_card n 8 2 2 4 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc11 : (S11.ncard : ℤ)=PC n (PX ^ 7*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0)):=by
    rw [← sum_add_one_G6_G2 7 n]
    exact r6a_d33_0_mod_card n 7 1 2 3 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hps : PX ^ 4*G 3 0*G 1 0 +
      (PX ^ 4+PX ^ 5+PX ^ 7)*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0) +
      PX ^ 8*(G 6 1*G 2 0+G 6 0*G 2 1) =
      PX ^ 4*G 3 0*G 1 0 +
      PX ^ 4*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0) +
      PX ^ 5*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0) +
      PX ^ 8*(G 6 1*G 2 0+G 6 0*G 2 1) +
      PX ^ 7*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0):=by ring
  rw [hps,map_add,map_add,map_add,map_add,← hcd0,← hc00,← hc01,← hc10,← hc11]
  exact hsplit
private lemma r6a_pos_d11_0_p0_card (n c u0 : ℕ) (hu : u0 ≤ 1) (hc : c=7+3*u0) :
    (({x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
        (x 4 - x 5) % 2=1 - u0∧x 4=x 0} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ c*G 3 0*G 6 0*G 1 0):=by
  let S:={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
    (x 4 - x 5) % 2=1 - u0∧x 4=x 0}
  let F:=(R3 n).filter
    (fun p => 3*p.1+6*p.2.1+1*p.2.2+c=n)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun p => vec6 (2+u0+p.1+2*p.2.1) (2+u0+p.1+2*p.2.1)
        (3+u0+p.1+2*p.2.1+p.2.2) (3+u0+p.1+2*p.2.1+p.2.2)
        (2+u0+p.1+2*p.2.1) (1+p.1))
    · intro p1 _ p2 _ heq;rcases p1 with ⟨v1,q1,k1⟩;rcases p2 with ⟨v2,q2,k2⟩
      have h5:=congrFun heq 5;have h0:=congrFun heq 0;have h2:=congrFun heq 2
      dsimp [vec6] at h5 h0 h2
      simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega⟩
    · ext x;simp only [S,S_R6,R6Cond,mo,mi,mc,F,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,hl1,hl2,hl3,hl4,hc1,hc2,hc3,hc5⟩,hsum⟩,
          hx5,hd33,hd11,hpar,hx40⟩
        let v:=x 5 - 1
        let q:=(x 0+x 1 - x 4 - x 5 - (1+u0)) / 2
        let k:=x 3 - (3+u0+v+2*q)
        have hq_eq : 2*q=x 0+x 1 - x 4 - x 5 - (1+u0):=by dsimp [q];omega
        have hk_ge : 3+u0+v+2*q ≤ x 3:=by dsimp [v];omega
        refine ⟨(v,q,k),⟨⟨by dsimp [v];omega,by dsimp [q];omega,by dsimp [k,v,q];omega⟩,
          by dsimp [k,v,q];omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6,k,v,q] <;> omega
      · rintro ⟨⟨v,q,k⟩,⟨⟨_,_,_⟩,hsum⟩,rfl⟩
        try dsimp only at hsum ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,by omega,fun _ => by omega,fun _ => ⟨by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          fun _ => ⟨by omega,by omega,by omega,by omega,fun _ _ => by omega,fun _ _ => by omega⟩⟩,
          by omega⟩,by omega,by omega,by omega,by omega,trivial⟩
  have hm : PX ^ c*G 3 0*G 6 0*G 1 0 =
      PX ^ c*(G 3 0*G 6 0*G 1 0):=by ring
  rw [hcard,hm,coeff_X_pow_G3 c 3 0 6 0 1 0 n (by norm_num) (by norm_num) (by norm_num),
    Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
private lemma r6a_pos_d11_0_p1_card (n c u0 : ℕ) (hu : u0 ≤ 1) (hc : c=10+3*u0) :
    (({x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
        (x 4 - x 5) % 2=1 - u0∧x 0 < x 4} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ c*G 3 0*G 6 0*G 4 0*G 1 0):=by
  let S:={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
    (x 4 - x 5) % 2=1 - u0∧x 0 < x 4}
  let F:=(R4 n).filter
    (fun p => 3*p.1+6*p.2.1+4*p.2.2.1+1*p.2.2.2+c=n)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun p => vec6 (3+u0+p.1+2*p.2.1+p.2.2.1) (3+u0+p.1+2*p.2.1+p.2.2.1)
        (4+u0+p.1+2*p.2.1+2*p.2.2.1+p.2.2.2)
        (3+u0+p.1+2*p.2.1+p.2.2.1+p.2.2.2)
        (4+u0+p.1+2*p.2.1+2*p.2.2.1) (1+p.1))
    · intro p1 _ p2 _ heq;rcases p1 with ⟨v1,q1,p1',k1⟩;rcases p2 with ⟨v2,q2,p2',k2⟩
      have h5:=congrFun heq 5;have h0:=congrFun heq 0;have h4:=congrFun heq 4;have h3:=congrFun heq 3
      dsimp [vec6] at h5 h0 h4 h3
      simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega,by omega⟩
    · ext x;simp only [S,S_R6,R6Cond,mo,mi,mc,F,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,hl1,hl2,hl3,hl4,hc1,hc2,hc3,hc5⟩,hsum⟩,
          hx5,hd33,hd11,hpar,hx04⟩
        obtain ⟨hx3lo,_⟩:=hc1 hd11
        have hx54 : x 5 ≤ x 4:=by omega
        obtain ⟨v,hv_eq⟩ : ∃ v,1+v=x 5:=⟨x 5 - 1,by omega⟩
        obtain ⟨q,hq_eq⟩ : ∃ q,2*q=x 0+x 1 - x 4 - x 5 - (1+u0) :=
          ⟨(x 0+x 1 - x 4 - x 5 - (1+u0)) / 2,by omega⟩
        obtain ⟨p,hp_eq⟩ : ∃ p,2*p=x 4 - x 5 - (1 - u0) :=
          ⟨(x 4 - x 5 - (1 - u0)) / 2,by omega⟩
        have hx0_eq : x 0=2+v+p+q:=by omega
        obtain ⟨p'',hp''_eq⟩ : ∃ p'',p''+q+1+u0=p:=⟨p - q - 1 - u0,by omega⟩
        obtain ⟨k,hk_eq⟩ : ∃ k,k+(3+u0+v+2*q+p'')=x 3 :=
          ⟨x 3 - (3+u0+v+2*q+p''),by omega⟩
        refine ⟨(v,q,p'',k),⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega,
          by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨v,q,p'',k⟩,⟨⟨_,_,_,_⟩,hsum⟩,rfl⟩
        try dsimp only at hsum ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,trivial,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,by omega,fun _ => by omega,fun _ => ⟨by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          fun _ => ⟨by omega,by omega,by omega,by omega,fun _ _ => by omega,fun _ _ => by omega⟩⟩,
          by omega⟩,by omega,by omega,by omega,by omega,by omega⟩
  have hm : PX ^ c*G 3 0*G 6 0*G 4 0*G 1 0 =
      PX ^ c*(G 3 0*G 6 0*G 4 0*G 1 0):=by ring
  rw [hcard,hm,coeff_X_pow_G4 c 3 0 6 0 4 0 1 0 n (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
private lemma ncard_R6a_pos_d11_0 (n : ℕ) :
    (({x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (G 3 0*G 6 0*G 1 0 *
        ((PX ^ 7+PX ^ 10)+(PX ^ 10+PX ^ 13)*G 4 0)):=by
  let S0 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2}
  let Sa0 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
    (x 4 - x 5) % 2=0∧x 4=x 0}
  let Sa1 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
    (x 4 - x 5) % 2=0∧x 0 < x 4}
  let Sb0 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
    (x 4 - x 5) % 2=1∧x 4=x 0}
  let Sb1 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2 ∧
    (x 4 - x 5) % 2=1∧x 0 < x 4}
  have hfin : S0.Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf1 : Sa0.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hf2 : Sa1.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hf3 : Sb0.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hf4 : Sb1.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hu : S0=Sa0 ∪ (Sa1 ∪ (Sb0 ∪ Sb1)):=by
    ext x;simp only [S0,Sa0,Sa1,Sb0,Sb1,Set.mem_union,mo]
    constructor
    · rintro ⟨hr6,hx5,hd33,hd11⟩
      rcases hr6.1 with ⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,hl1,hl2,hl3,hl4,hc1,hc2,hc3,hc5⟩
      obtain ⟨_,hx40⟩:=hc1 hd11
      have hpar : (x 4 - x 5) % 2=0∨(x 4 - x 5) % 2=1:=by omega
      rcases hpar with hpar | hpar <;> by_cases hx4eq : x 4=x 0
      · exact Or.inl ⟨hr6,hx5,hd33,hd11,hpar,hx4eq⟩
      · exact Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,hpar,by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,hpar,hx4eq⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hr6,hx5,hd33,hd11,hpar,by omega⟩))
    · rintro (h | h | h | h) <;> exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hdisj1 : Disjoint Sa0 (Sa1 ∪ (Sb0 ∪ Sb1)):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy) <;> simp only [Sa0,Sa1,Sb0,Sb1,mo] at hx hy <;> omega
  have hdisj2 : Disjoint Sa1 (Sb0 ∪ Sb1):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [Sa1,Sb0,Sb1,mo] at hx hy <;> omega
  have hdisj3 : Disjoint Sb0 Sb1:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [Sb0,Sb1,mo] at hx hy;omega
  have hsplit : (S0.ncard : ℤ)=(Sa0.ncard : ℤ)+(Sa1.ncard : ℤ)+(Sb0.ncard : ℤ)+(Sb1.ncard : ℤ):=by
    rw [hu,su hdisj1 hf1 (hf2.union (hf3.union hf4)),
      su hdisj2 hf2 (hf3.union hf4),
      su hdisj3 hf3 hf4]
    omega
  have ha0:=r6a_pos_d11_0_p0_card n 10 1 (by norm_num) (by norm_num)
  have ha1:=r6a_pos_d11_0_p1_card n 13 1 (by norm_num) (by norm_num)
  have hb0:=r6a_pos_d11_0_p0_card n 7 0 (by norm_num) (by norm_num)
  have hb1:=r6a_pos_d11_0_p1_card n 10 0 (by norm_num) (by norm_num)
  have hps : G 3 0*G 6 0*G 1 0 *
      ((PX ^ 7+PX ^ 10)+(PX ^ 10+PX ^ 13)*G 4 0) =
      PX ^ 10*G 3 0*G 6 0*G 1 0 +
      PX ^ 13*G 3 0*G 6 0*G 4 0*G 1 0 +
      PX ^ 7*G 3 0*G 6 0*G 1 0 +
      PX ^ 10*G 3 0*G 6 0*G 4 0*G 1 0:=by ring
  rw [hps,map_add,map_add,map_add]
  have hSa0 : (Sa0.ncard : ℤ)=PC n (PX ^ 10*G 3 0*G 6 0*G 1 0):=by
    simpa only [Nat.sub_self,zero_add] using ha0
  have hSa1 : (Sa1.ncard : ℤ)=PC n (PX ^ 13*G 3 0*G 6 0*G 4 0*G 1 0):=by
    simpa only [Nat.sub_self] using ha1
  have hSb0 : (Sb0.ncard : ℤ)=PC n (PX ^ 7*G 3 0*G 6 0*G 1 0):=by
    simpa only [Nat.sub_zero] using hb0
  have hSb1 : (Sb1.ncard : ℤ)=PC n (PX ^ 10*G 3 0*G 6 0*G 4 0*G 1 0):=by
    simpa only [Nat.sub_zero] using hb1
  rw [hsplit,hSa0,hSa1,hSb0,hSb1]
private lemma r6a_pos_d11_pos_card (n c m a0 c0 d0 e0 f0 r1 r2 r3 : ℕ)
    (hr1 : r1 < 2) (hr2 : r2 < 2) (hr3 : r3 < 2) (_hm1 : 1 ≤ m) (hmc : m ≤ c)
    (h1 : c=2*a0+c0) (h2 : a0=2+r2) (h3 : f0=1+r2) (h4 : e0=1+r2+r1)
    (h5 : a0+c0=d0+e0+m) (h6 : 2*d0+e0=a0+c0+r3) (h7 : a0+1 ≤ c0)
    (h8 : 2*m+r3+r1 ≤ 5+r2∧4+r2 ≤ 2*m+r3+r1) :
    (({x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
        (x 4 - x 5) % 2=r1∧(x 5 - 1) % 2=r2∧(2*x 3+x 4 - x 0 - x 2) % 2=r3} : Set (Fin 6→ℕ)).ncard : ℤ) =
      ∑ p ∈ (R4 n).filter
        (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+c=n),
        ((p.2.1 : ℤ)+(p.2.2.1 : ℤ)+(p.2.2.2 : ℤ)+m):=by
  subst h2;subst h3;subst h4;subst h1
  have hd0_eq : d0=m+r3:=by omega
  subst hd0_eq
  have hc0_eq : c0+1=2*m+r3+r1:=by omega
  let S:={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
    (x 4 - x 5) % 2=r1∧(x 5 - 1) % 2=r2∧(2*x 3+x 4 - x 0 - x 2) % 2=r3}
  let F4:=(R4 n).filter
    (fun p => 3*p.1+3*p.2.1+6*p.2.2.1+2*p.2.2.2+(2*(2+r2)+c0)=n)
  let F:=(F4×ˢ(rn n)).filter (fun q => q.2 < q.1.2.1+q.1.2.2.1+q.1.2.2.2+m)
  rw [← card_filter_F4_range n (2*(2+r2)+c0) m hmc]
  apply set_ncard_eq_card_image S F
    (fun q => vec6 (2+r2+2*q.1.2.2.1+q.1.1+q.1.2.1) (2+r2+2*q.1.2.2.1+q.1.1+q.1.2.1)
      (c0+2*q.1.2.2.1+q.1.1+q.1.2.1+2*q.1.2.2.2)
      (m+r3+q.1.2.2.1+q.1.2.1+q.1.2.2.2+q.2)
      (1+r2+r1+2*q.1.2.2.1+2*q.1.1) (1+r2+2*q.1.2.2.1))
  · intro q1 _ q2 _ heq
    rcases q1 with ⟨⟨p1,q1',v1,s1⟩,j1⟩;rcases q2 with ⟨⟨p2,q2',v2,s2⟩,j2⟩
    have hx5:=congrFun heq 5;have hx4:=congrFun heq 4;have hx0:=congrFun heq 0
    have hx2:=congrFun heq 2;have hx3:=congrFun heq 3
    dsimp [vec6] at hx5 hx4 hx0 hx2 hx3
    simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩
  · ext x;simp only [S,S_R6,R6Cond,mo,mi,mc,
      F,F4,mf,mp,mr]
    constructor
    · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx3,hx4,hl1,hl2,hl3,hl4,hc1,hc2,hc3,hc5⟩,hsum⟩,
        hx5,hd33,hd11,hr1x,hr2x,hr3x⟩
      have hx54 : x 5 ≤ x 4:=by omega
      obtain ⟨v0,hv0_eq⟩ : ∃ v0,2*v0+r2=x 5 - 1:=⟨(x 5 - 1) / 2,by omega⟩
      obtain ⟨p,hp_eq⟩ : ∃ p,2*p+r1=x 4 - x 5:=⟨(x 4 - x 5) / 2,by omega⟩
      obtain ⟨q,hq_eq⟩ : ∃ q,2*q+(2 - r1)=x 0+x 1 - x 4 - x 5 :=
        ⟨(x 0+x 1 - x 4 - x 5 - 1) / 2,by omega⟩
      obtain ⟨d1,hd1_eq⟩ : ∃ d1,d1+1+x 3+x 4=x 0+x 2:=⟨x 0+x 2 - x 3 - x 4 - 1,by omega⟩
      obtain ⟨j,hj_eq⟩ : ∃ j,2*j+r3=2*x 3+x 4 - x 0 - x 2 :=
        ⟨(2*x 3+x 4 - x 0 - x 2) / 2,by omega⟩
      obtain ⟨s',hs_eq⟩ : ∃ s',s'+v0+q+m=d1+j+1:=⟨d1+j+1 - v0 - q - m,by omega⟩
      clear hl2 hl3 hl4 hc1 hc2 hc3 hc5
      have hx5_eq : x 5=1+r2+2*v0:=by omega
      have hx4_eq : x 4=1+r2+r1+2*v0+2*p:=by omega
      have hx0_eq : x 0=2+r2+2*v0+p+q:=by omega
      have hx3_eq : x 3=m+r3+v0+q+s'+j:=by omega
      have hx2_eq : x 2=c0+2*v0+p+q+2*s':=by omega
      clear hl1
      refine ⟨((p,q,v0,s'),j),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega,
        by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
      clear hsum hx5 hd33 hd11 hr1x hr2x hr3x hx54 hv0_eq hp_eq hq_eq hd1_eq hj_eq hs_eq hx0 hx12 hd1 hd2 hd3 hx3 hx4
      funext i;fin_cases i <;> dsimp [vec6] <;> omega
    · rintro ⟨⟨⟨p,q,v0,s'⟩,j⟩,⟨⟨⟨⟨_,_,_,_⟩,hsum⟩,_⟩,hj⟩,rfl⟩
      try dsimp only at hsum hj ⊢
      simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
      have hx_sum : (2+r2+2*v0+p+q)+(2+r2+2*v0+p+q)+(c0+2*v0+p+q+2*s')=n:=by omega
      clear hsum
      have hx0pos : 0 < 2+r2+2*v0+p+q:=by omega
      have hx12 : 2+r2+2*v0+p+q < c0+2*v0+p+q+2*s':=by omega
      have hx3pos : 0 < m+r3+v0+q+s'+j:=by omega
      have hx4pos : 0 < 1+r2+r1+2*v0+2*p:=by omega
      have hx5pos : 0 < 1+r2+2*v0:=by omega
      have hd1lt : (m+r3+v0+q+s'+j)+(1+r2+r1+2*v0+2*p) <
          (2+r2+2*v0+p+q)+(c0+2*v0+p+q+2*s'):=by omega
      have hd2lt : (m+r3+v0+q+s'+j)+(1+r2+2*v0) <
          (2+r2+2*v0+p+q)+(c0+2*v0+p+q+2*s'):=by omega
      have hd3lt : (1+r2+r1+2*v0+2*p)+(1+r2+2*v0) <
          (2+r2+2*v0+p+q)+(2+r2+2*v0+p+q):=by omega
      have hl1 : (2+r2+2*v0+p+q)+(c0+2*v0+p+q+2*s') ≤
          2*(m+r3+v0+q+s'+j)+(1+r2+r1+2*v0+2*p):=by omega
      have hx54 : 1+r2+2*v0 ≤ 1+r2+r1+2*v0+2*p:=by omega
      have hlin : 2*(m+r3+v0+q+s'+j)+(1+r2+r1+2*v0+2*p) =
          (2+r2+2*v0+p+q)+(c0+2*v0+p+q+2*s')+(r3+2*j):=by omega
      have hm1 : (1+r2+r1+2*v0+2*p - (1+r2+2*v0)) % 2=r1:=by
        have h : 1+r2+r1+2*v0+2*p=(1+r2+2*v0)+(r1+2*p):=by omega
        rw [h,Nat.add_sub_cancel_left];omega
      have hm2 : (1+r2+2*v0 - 1) % 2=r2:=by
        have h : 1+r2+2*v0=1+(r2+2*v0):=by omega
        rw [h,Nat.add_sub_cancel_left];omega
      have hsub3 : 2*(m+r3+v0+q+s'+j)+(1+r2+r1+2*v0+2*p) -
          (2+r2+2*v0+p+q) - (c0+2*v0+p+q+2*s')=r3+2*j:=by omega
      have hm3 : (2*(m+r3+v0+q+s'+j)+(1+r2+r1+2*v0+2*p) - (2+r2+2*v0+p+q) -
          (c0+2*v0+p+q+2*s')) % 2=r3:=by
        rw [hsub3];omega
      refine ⟨⟨⟨hx0pos,trivial,hx12,le_of_lt hd1lt,le_of_lt hd2lt,le_of_lt hd3lt,hx3pos,hx4pos,hl1,
        fun _ => by omega,by omega,fun h => by omega,
        fun h => absurd h (ne_of_lt hd1lt),
        fun h => absurd h (ne_of_lt hd2lt),
        fun h => absurd h (ne_of_lt hd3lt),
        fun h => absurd h (ne_of_gt hx5pos)⟩,hx_sum⟩,
        hx5pos,hd3lt,hd1lt,hm1,hm2,hm3⟩
private lemma ncard_R6a_pos_d11_pos (n : ℕ) :
    (({x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4 < x 1+x 2} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n ((PX ^ 7+PX ^ 8+PX ^ 10)*M2_R6 +
        PX ^ 11*M3_R6 +
        (PX ^ 8+PX ^ 10+PX ^ 11)*M2_R6 +
        PX ^ 7*M1_R6):=by
  let S0 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4 < x 1+x 2}
  let P (r1 r2 r3 : ℕ) : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4 < x 1+x 2 ∧
    (x 4 - x 5) % 2=r1∧(x 5 - 1) % 2=r2∧(2*x 3+x 4 - x 0 - x 2) % 2=r3}
  have hfin : S0.Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hfp (r1 r2 r3 : ℕ) : (P r1 r2 r3).Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hu : S0=P 0 0 0 ∪ (P 0 0 1 ∪ (P 0 1 0 ∪ (P 0 1 1 ∪ (P 1 0 0 ∪ (P 1 0 1 ∪ (P 1 1 0 ∪ P 1 1 1)))))):=by
    ext x;simp only [S0,P,Set.mem_union,mo]
    constructor
    · rintro ⟨hr6,hx5,hd33,hd11⟩
      have ha : (x 4 - x 5) % 2=0∨(x 4 - x 5) % 2=1:=by omega
      have hb : (x 5 - 1) % 2=0∨(x 5 - 1) % 2=1:=by omega
      have hc : (2*x 3+x 4 - x 0 - x 2) % 2=0∨(2*x 3+x 4 - x 0 - x 2) % 2=1:=by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
      · exact Or.inl ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩
      · exact Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr6,hx5,hd33,hd11,ha,hb,hc⟩))))))
    · rintro (h | h | h | h | h | h | h | h) <;> exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have h1 : Disjoint (P 0 0 0) (P 0 0 1 ∪ (P 0 1 0 ∪ (P 0 1 1 ∪ (P 1 0 0 ∪ (P 1 0 1 ∪ (P 1 1 0 ∪ P 1 1 1)))))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy | hy | hy | hy) <;> simp only [P,mo] at hx hy <;> omega
  have h2 : Disjoint (P 0 0 1) (P 0 1 0 ∪ (P 0 1 1 ∪ (P 1 0 0 ∪ (P 1 0 1 ∪ (P 1 1 0 ∪ P 1 1 1))))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy | hy | hy) <;> simp only [P,mo] at hx hy <;> omega
  have h3 : Disjoint (P 0 1 0) (P 0 1 1 ∪ (P 1 0 0 ∪ (P 1 0 1 ∪ (P 1 1 0 ∪ P 1 1 1)))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy | hy) <;> simp only [P,mo] at hx hy <;> omega
  have h4 : Disjoint (P 0 1 1) (P 1 0 0 ∪ (P 1 0 1 ∪ (P 1 1 0 ∪ P 1 1 1))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy) <;> simp only [P,mo] at hx hy <;> omega
  have h5 : Disjoint (P 1 0 0) (P 1 0 1 ∪ (P 1 1 0 ∪ P 1 1 1)):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy) <;> simp only [P,mo] at hx hy <;> omega
  have h6 : Disjoint (P 1 0 1) (P 1 1 0 ∪ P 1 1 1):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [P,mo] at hx hy <;> omega
  have h7 : Disjoint (P 1 1 0) (P 1 1 1):=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [P,mo] at hx hy;omega
  have hsplit : (S0.ncard : ℤ) =
      ((P 0 0 0).ncard : ℤ)+((P 0 0 1).ncard : ℤ)+((P 0 1 0).ncard : ℤ)+((P 0 1 1).ncard : ℤ) +
      ((P 1 0 0).ncard : ℤ)+((P 1 0 1).ncard : ℤ)+((P 1 1 0).ncard : ℤ)+((P 1 1 1).ncard : ℤ):=by
    rw [hu,
      su h1 (hfp 0 0 0) ((hfp 0 0 1).union ((hfp 0 1 0).union ((hfp 0 1 1).union ((hfp 1 0 0).union ((hfp 1 0 1).union ((hfp 1 1 0).union (hfp 1 1 1))))))),
      su h2 (hfp 0 0 1) ((hfp 0 1 0).union ((hfp 0 1 1).union ((hfp 1 0 0).union ((hfp 1 0 1).union ((hfp 1 1 0).union (hfp 1 1 1)))))),
      su h3 (hfp 0 1 0) ((hfp 0 1 1).union ((hfp 1 0 0).union ((hfp 1 0 1).union ((hfp 1 1 0).union (hfp 1 1 1))))),
      su h4 (hfp 0 1 1) ((hfp 1 0 0).union ((hfp 1 0 1).union ((hfp 1 1 0).union (hfp 1 1 1)))),
      su h5 (hfp 1 0 0) ((hfp 1 0 1).union ((hfp 1 1 0).union (hfp 1 1 1))),
      su h6 (hfp 1 0 1) ((hfp 1 1 0).union (hfp 1 1 1)),
      su h7 (hfp 1 1 0) (hfp 1 1 1)]
    omega
  have hc000 : ((P 0 0 0).ncard : ℤ)=PC n (PX ^ 7*M2_R6):=by
    rw [← sum_M2_R6 7 n]
    exact r6a_pos_d11_pos_card n 7 2 2 3 2 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc001 : ((P 0 0 1).ncard : ℤ)=PC n (PX ^ 8*M2_R6):=by
    rw [← sum_M2_R6 8 n]
    exact r6a_pos_d11_pos_card n 8 2 2 4 3 1 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc010 : ((P 0 1 0).ncard : ℤ)=PC n (PX ^ 11*M3_R6):=by
    rw [← sum_M3_R6 11 n]
    exact r6a_pos_d11_pos_card n 11 3 3 5 3 2 2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc011 : ((P 0 1 1).ncard : ℤ)=PC n (PX ^ 10*M2_R6):=by
    rw [← sum_M2_R6 10 n]
    exact r6a_pos_d11_pos_card n 10 2 3 4 3 2 2 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc100 : ((P 1 0 0).ncard : ℤ)=PC n (PX ^ 8*M2_R6):=by
    rw [← sum_M2_R6 8 n]
    exact r6a_pos_d11_pos_card n 8 2 2 4 2 2 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc101 : ((P 1 0 1).ncard : ℤ)=PC n (PX ^ 7*M1_R6):=by
    rw [← sum_M1_R6 7 n]
    exact r6a_pos_d11_pos_card n 7 1 2 3 2 2 1 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc110 : ((P 1 1 0).ncard : ℤ)=PC n (PX ^ 10*M2_R6):=by
    rw [← sum_M2_R6 10 n]
    exact r6a_pos_d11_pos_card n 10 2 3 4 2 3 2 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hc111 : ((P 1 1 1).ncard : ℤ)=PC n (PX ^ 11*M2_R6):=by
    rw [← sum_M2_R6 11 n]
    exact r6a_pos_d11_pos_card n 11 2 3 5 3 3 2 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hps : (PX ^ 7+PX ^ 8+PX ^ 10)*M2_R6 +
      PX ^ 11*M3_R6 +
      (PX ^ 8+PX ^ 10+PX ^ 11)*M2_R6 +
      PX ^ 7*M1_R6 =
      PX ^ 7*M2_R6+PX ^ 8*M2_R6+PX ^ 11*M3_R6+PX ^ 10*M2_R6 +
      PX ^ 8*M2_R6+PX ^ 7*M1_R6+PX ^ 10*M2_R6+PX ^ 11*M2_R6:=by ring
  rw [hps,map_add,map_add,map_add,map_add,map_add,map_add,map_add]
  rw [hsplit,hc000,hc001,hc010,hc011,hc100,hc101,hc110,hc111]
private lemma ncard_R6 (n : ℕ) : ((S_R6 n).ncard : ℤ)=PC n U_R6:=by
  let S6b : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5=0}
  let S6a0 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5=x 0+x 1}
  let S6a1 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4 < x 1+x 2}
  let S6a2 : Set (Fin 6→ℕ):={x ∈ S_R6 n | x 5 > 0∧x 4+x 5 < x 0+x 1∧x 3+x 4=x 1+x 2}
  have hfin : (S_R6 n).Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf0 : S6b.Finite:=hfin.subset (fun _ h => h.1)
  have hf1 : S6a0.Finite:=hfin.subset (fun _ h => h.1)
  have hf2 : S6a1.Finite:=hfin.subset (fun _ h => h.1)
  have hf3 : S6a2.Finite:=hfin.subset (fun _ h => h.1)
  have hu : S_R6 n=S6b ∪ (S6a0 ∪ (S6a1 ∪ S6a2)):=by
    ext x;simp only [S6b,S6a0,S6a1,S6a2,Set.mem_union,mo]
    constructor
    · intro hx
      have hd1:=hx.1.2.2.2.1;have hd3:=hx.1.2.2.2.2.2.1
      by_cases hx5 : x 5=0
      · exact Or.inl ⟨hx,hx5⟩
      · by_cases hd33 : x 4+x 5=x 0+x 1
        · exact Or.inr (Or.inl ⟨hx,by omega,hd33⟩)
        · by_cases hd11 : x 3+x 4=x 1+x 2
          · exact Or.inr (Or.inr (Or.inr ⟨hx,by omega,by omega,hd11⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hx,by omega,by omega,by omega⟩))
    · rintro (h | h | h | h) <;> exact h.1
  have h1 : Disjoint S6b (S6a0 ∪ (S6a1 ∪ S6a2)):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy) <;> simp only [S6b,S6a0,S6a1,S6a2,mo] at hx hy <;> omega
  have h2 : Disjoint S6a0 (S6a1 ∪ S6a2):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [S6a0,S6a1,S6a2,mo] at hx hy <;> omega
  have h3 : Disjoint S6a1 S6a2:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [S6a1,S6a2,mo] at hx hy;omega
  have hsplit : ((S_R6 n).ncard : ℤ)=(S6b.ncard : ℤ)+(S6a0.ncard : ℤ)+(S6a1.ncard : ℤ)+(S6a2.ncard : ℤ):=by
    rw [hu,su h1 hf0 (hf1.union (hf2.union hf3)),
      su h2 hf1 (hf2.union hf3),
      su h3 hf2 hf3]
    omega
  have hU : U_R6 =
      PX ^ 4*(2*G 3 0*G 1 0+PX ^ 4*G 4 0*G 3 0*G 1 0) +
      (PX ^ 4*G 3 0*G 1 0 +
        (PX ^ 4+PX ^ 5+PX ^ 7)*(G 6 1*G 2 0+G 6 0*G 2 1 - G 6 0*G 2 0) +
        PX ^ 8*(G 6 1*G 2 0+G 6 0*G 2 1)) +
      ((PX ^ 7+PX ^ 8+PX ^ 10)*M2_R6 +
        PX ^ 11*M3_R6 +
        (PX ^ 8+PX ^ 10+PX ^ 11)*M2_R6 +
        PX ^ 7*M1_R6) +
      G 3 0*G 6 0*G 1 0*((PX ^ 7+PX ^ 10)+(PX ^ 10+PX ^ 13)*G 4 0):=by
    rw [U_R6];ring
  rw [hU,map_add,map_add,map_add,← ncard_R6b n,← ncard_R6a_d33_0 n,← ncard_R6a_pos_d11_pos n,← ncard_R6a_pos_d11_0 n]
  exact hsplit
private def S_64_1 : PowerSeries ℤ:=G 6 1*G 4 0+G 6 0*G 4 1 - G 6 0*G 4 0
private def S_64_2 : PowerSeries ℤ:=G 6 1*G 4 0+G 6 0*G 4 1
private def G346_0 : PowerSeries ℤ:=G 3 0*G 4 0*G 6 0
private def G346_1 : PowerSeries ℤ :=
  G 3 1*G 4 0*G 6 0+G 3 0*G 4 1*G 6 0+G 3 0*G 4 0*G 6 1 - 2*G346_0
private def G346_2 : PowerSeries ℤ:=G346_1+G346_0
private def G346_3 : PowerSeries ℤ:=G346_1+2*G346_0
private def U_R7_eq : PowerSeries ℤ :=
  PX ^ 5*(G 3 0*(G 2 1+G 2 0)) +
  (PX ^ 8+PX ^ 11)*(G 6 1*G 2 0) +
  (PX ^ 5+PX ^ 7+PX ^ 8)*(S_64_1*G 2 0) +
  PX ^ 10*(S_64_2*G 2 0) +
  (PX ^ 8+PX ^ 10+PX ^ 11)*G346_2 +
  PX ^ 13*G346_3
private def U_R7_lt : PowerSeries ℤ :=
  PX ^ 5*(
    (G 3 1*G 2 0+G 3 0*G 2 1 - G 3 0*G 2 0) +
    (PX ^ 3*(G 3 1*G 2 0)+PX ^ 2*(G 3 0*G 2 1))*G 2 0 +
    (4*(PX ^ 3*(G 3 3*G 2 0)) +
      PX ^ 2*((G 3 2+PX ^ 3*(2*G 3 2+G 3 1))*G 2 1) +
      PX ^ 4*((2*(PX ^ 3*G 3 1)+2*G 3 0)*G 2 2) +
      PX ^ 6*(G 3 0*G 2 3))) +
  PX ^ 11*(G 3 0*(G 3 1*G 2 1+(2*G 3 2 - G 3 1)*G 2 0))
private def U_R7 : PowerSeries ℤ :=
  PX ^ 5*(G 3 0*G 2 0) +
  PX ^ 5*(G 3 0*G 2 2) +
  U_R7_eq +
  U_R7_lt
private lemma sum_S64_1_G20 (c n : ℕ) :
    ∑ p ∈ (R3 n).filter
      (fun p => 6*p.1+4*p.2.1+2*p.2.2+c=n),
      ((p.1 : ℤ)+(p.2.1 : ℤ)+1) =
      PC n (PX ^ c*(S_64_1*G 2 0)):=by
  have hm : PX ^ c*(S_64_1*G 2 0) =
      PX ^ c*(G 6 1*G 4 0*G 2 0) +
      PX ^ c*(G 6 0*G 4 1*G 2 0) -
      PX ^ c*(G 6 0*G 4 0*G 2 0):=by
    rw [S_64_1];ring
  rw [hm,map_sub,map_add,
    coeff_X_pow_G3 c 6 1 4 0 2 0 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 c 6 0 4 1 2 0 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 c 6 0 4 0 2 0 n (by norm_num) (by norm_num) (by norm_num),
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro ⟨k,j,bp⟩ _
  simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
private lemma sum_S64_2_G20 (c n : ℕ) :
    ∑ p ∈ (R3 n).filter
      (fun p => 6*p.1+4*p.2.1+2*p.2.2+c=n),
      ((p.1 : ℤ)+(p.2.1 : ℤ)+2) =
      PC n (PX ^ c*(S_64_2*G 2 0)):=by
  have hm : PX ^ c*(S_64_2*G 2 0) =
      PX ^ c*(G 6 1*G 4 0*G 2 0) +
      PX ^ c*(G 6 0*G 4 1*G 2 0):=by
    rw [S_64_2];ring
  rw [hm,map_add,
    coeff_X_pow_G3 c 6 1 4 0 2 0 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 c 6 0 4 1 2 0 n (by norm_num) (by norm_num) (by norm_num),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨k,j,bp⟩ _
  simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
private lemma sum_G346_2 (c n : ℕ) :
    ∑ p ∈ (R3 n).filter
      (fun p => 3*p.1+4*p.2.1+6*p.2.2+c=n),
      ((p.1 : ℤ)+(p.2.1 : ℤ)+(p.2.2 : ℤ)+2) =
      PC n (PX ^ c*G346_2):=by
  have hm : PX ^ c*G346_2 =
      PX ^ c*(G 3 1*G 4 0*G 6 0) +
      PX ^ c*(G 3 0*G 4 1*G 6 0) +
      PX ^ c*(G 3 0*G 4 0*G 6 1) -
      PX ^ c*(G 3 0*G 4 0*G 6 0):=by
    rw [G346_2,G346_1,G346_0];ring
  rw [hm,map_sub,map_add,map_add,
    coeff_X_pow_G3 c 3 1 4 0 6 0 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 c 3 0 4 1 6 0 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 c 3 0 4 0 6 1 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 c 3 0 4 0 6 0 n (by norm_num) (by norm_num) (by norm_num),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro ⟨mp,k,j⟩ _
  simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
private lemma sum_G346_3 (c n : ℕ) :
    ∑ p ∈ (R3 n).filter
      (fun p => 3*p.1+4*p.2.1+6*p.2.2+c=n),
      ((p.1 : ℤ)+(p.2.1 : ℤ)+(p.2.2 : ℤ)+3) =
      PC n (PX ^ c*G346_3):=by
  have hm : PX ^ c*G346_3=PX ^ c*G346_2+PX ^ c*(G 3 0*G 4 0*G 6 0):=by
    rw [G346_3,G346_2,G346_0];ring
  rw [hm,map_add,← sum_G346_2 c n,
    coeff_X_pow_G3 c 3 0 4 0 6 0 n (by norm_num) (by norm_num) (by norm_num),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨mp,k,j⟩ _
  simp only [Nat.choose_zero_right];push_cast;ring
private lemma card_filter_F3_B_R7 (n w1 w2 w3 c m : ℕ) (hw1 : 0 < w1) (hw2 : 0 < w2) (_hw3 : 0 < w3) (hmc : m ≤ c) :
    ((((R3 n).filter
        (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n) ×ˢ
        (rn n)).filter (fun q => q.2 < q.1.1+q.1.2.1+m)).card : ℤ) =
      ∑ p ∈ (R3 n).filter
        (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n),
        ((p.1 : ℤ)+(p.2.1 : ℤ)+m):=by
  let F3:=(R3 n).filter
    (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n)
  let F:=(F3×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2.1+m)
  have hsig : F.card=∑ p ∈ F3,(range (p.1+p.2.1+m)).card:=by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
    · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
    · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,d1⟩;rcases q2 with ⟨p2,d2⟩
      have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
      exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
    · intro ⟨p,d⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
      have h1 : p.1 ≤ w1*p.1:=Nat.le_mul_of_pos_left _ hw1
      have h2 : p.2.1 ≤ w2*p.2.1:=Nat.le_mul_of_pos_left _ hw2
      refine ⟨(p,d),?_,rfl⟩;simp only [F,F3,mf,mp,mr]
      exact ⟨⟨hq.1,by omega⟩,hq.2⟩
  have hnat : F.card=∑ p ∈ F3,(p.1+p.2.1+m):=by
    rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
  rw [hnat,Nat.cast_sum];push_cast;rfl
private lemma card_filter_F3_C_R7 (n w1 w2 w3 c m : ℕ) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hmc : m ≤ c) :
    ((((R3 n).filter
        (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n) ×ˢ
        (rn n)).filter (fun q => q.2 < q.1.1+q.1.2.1+q.1.2.2+m)).card : ℤ) =
      ∑ p ∈ (R3 n).filter
        (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n),
        ((p.1 : ℤ)+(p.2.1 : ℤ)+(p.2.2 : ℤ)+m):=by
  let F3:=(R3 n).filter
    (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n)
  let F:=(F3×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2.1+q.1.2.2+m)
  have hsig : F.card=∑ p ∈ F3,(range (p.1+p.2.1+p.2.2+m)).card:=by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
    · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
    · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,d1⟩;rcases q2 with ⟨p2,d2⟩
      have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
      exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
    · intro ⟨p,d⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
      have h1 : p.1 ≤ w1*p.1:=Nat.le_mul_of_pos_left _ hw1
      have h2 : p.2.1 ≤ w2*p.2.1:=Nat.le_mul_of_pos_left _ hw2
      have h3 : p.2.2 ≤ w3*p.2.2:=Nat.le_mul_of_pos_left _ hw3
      refine ⟨(p,d),?_,rfl⟩;simp only [F,F3,mf,mp,mr]
      exact ⟨⟨hq.1,by omega⟩,hq.2⟩
  have hnat : F.card=∑ p ∈ F3,(p.1+p.2.1+p.2.2+m):=by
    rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
  rw [hnat,Nat.cast_sum];push_cast;rfl
private lemma sum_r7_lt_p1_base (a : ℕ) :
    ∑ u ∈ range (a+1),(((a+1 - u : ℕ) : ℤ)*((a+u : ℕ) : ℤ)) =
      4*(Nat.choose (a+2) 3 : ℤ):=by
  induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : ∑ u ∈ range (a+1+1),(((a+1+1 - u : ℕ) : ℤ)*((a+1+u : ℕ) : ℤ)) =
        (((a+2 : ℕ) : ℤ)*((a+1 : ℕ) : ℤ)) +
        ∑ u ∈ range (a+1),(((a+1 - u : ℕ) : ℤ)*((a+u+2 : ℕ) : ℤ)):=by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero,Nat.add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl;intro u hu;rw [mr] at hu
      have h1 : a+1+1 - (u+1)=a+1 - u:=by omega
      have h2 : a+1+(u+1)=a+u+2:=by omega
      rw [h1,h2]
    have hlin : ∑ u ∈ range (a+1),(((a+1 - u : ℕ) : ℤ)*((a+u+2 : ℕ) : ℤ)) =
        ∑ u ∈ range (a+1),(((a+1 - u : ℕ) : ℤ)*((a+u : ℕ) : ℤ)) +
        2*∑ u ∈ range (a+1),((a+1 - u : ℕ) : ℤ):=by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro u _;push_cast;ring
    have hsum1 : ∑ u ∈ range (a+1),((a+1 - u : ℕ) : ℤ)=(Nat.choose (a+2) 2 : ℤ):=by
      have hn : ∑ u ∈ range (a+1),(a+1 - u)=∑ k ∈ range (a+1),(k+1):=by
        rw [← Finset.sum_range_reflect (fun k => k+1) (a+1)]
        apply Finset.sum_congr rfl;intro u hu;rw [mr] at hu;omega
      have hnat : ∑ k ∈ range (a+1),(k+1)=Nat.choose (a+2) 2:=by
        have hch : ∑ k ∈ range (a+1),(k+1)=∑ k ∈ range (a+1),Nat.choose (k+1) 1:=by
          apply Finset.sum_congr rfl;intro k _;simp [Nat.choose_one_right]
        rw [hch,sum_range_choose_add (a+1) 1]
      rw [← Nat.cast_sum,hn,hnat]
    have h2c : (((a+2 : ℕ) : ℤ)*((a+1 : ℕ) : ℤ))=2*(Nat.choose (a+2) 2 : ℤ):=by
      exact_mod_cast (choose_two_mul (a+1)).symm
    have hrec : (Nat.choose (a+1+2) 3 : ℤ)=(Nat.choose (a+2) 3 : ℤ)+(Nat.choose (a+2) 2 : ℤ):=by
      have hidx : a+1+2=a+3:=by omega
      rw [hidx]
      exact_mod_cast (by rw [Nat.choose_succ_succ];ring : Nat.choose (a+3) 3=Nat.choose (a+2) 3+Nat.choose (a+2) 2)
    rw [hsplit,hlin,ih,hsum1,h2c,hrec]
    ring
private lemma sum_r7_lt_p1 (a b : ℕ) :
    ∑ u ∈ range (a+b+1),(((a+b+1 - u : ℕ) : ℤ)*((a+u : ℕ) : ℤ)) =
      4*(Nat.choose (a+2) 3 : ℤ) +
      ((Nat.choose (a+2) 2 : ℤ)+2*(Nat.choose (a+1) 2 : ℤ)+a)*b +
      (2*(a : ℤ)+2)*(Nat.choose b 2 : ℤ)+(Nat.choose b 3 : ℤ):=by
  induction b with
  | zero => simpa using sum_r7_lt_p1_base a
  | succ b ih =>
    have hsplit : ∑ u ∈ range (a+(b+1)+1),(((a+(b+1)+1 - u : ℕ) : ℤ)*((a+u : ℕ) : ℤ)) =
        ∑ u ∈ range (a+b+1),(((a+b+1 - u : ℕ) : ℤ)*((a+u : ℕ) : ℤ)) +
        ∑ u ∈ range (a+b+2),((a+u : ℕ) : ℤ):=by
      have hidx : a+(b+1)+1=a+b+1+1:=by omega
      rw [hidx,Finset.sum_range_succ,Finset.sum_range_succ (fun u => ((a+u : ℕ) : ℤ))]
      have htop : ((a+b+1+1 - (a+b+1) : ℕ) : ℤ)=1:=by omega
      rw [htop,one_mul]
      have hdiff : ∑ x ∈ range (a+b+1),(((a+b+1+1 - x : ℕ) : ℤ)*((a+x : ℕ) : ℤ)) =
          ∑ u ∈ range (a+b+1),(((a+b+1 - u : ℕ) : ℤ)*((a+u : ℕ) : ℤ)) +
          ∑ u ∈ range (a+b+1),((a+u : ℕ) : ℤ):=by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro u hu;rw [mr] at hu
        have hsub : ((a+b+1+1 - u : ℕ) : ℤ)=((a+b+1 - u : ℕ) : ℤ)+1:=by omega
        rw [hsub];ring
      rw [hdiff];ring
    have hsum_lin : ∑ u ∈ range (a+b+2),((a+u : ℕ) : ℤ) =
        (a : ℤ)*(a+b+2)+(Nat.choose (a+b+2) 2 : ℤ):=by
      have h0 : ∑ u ∈ range (a+b+2),(a+u)=a*(a+b+2)+∑ u ∈ range (a+b+2),u:=by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
      have hs : ∑ u ∈ range (a+b+2),u=Nat.choose (a+b+2) 2:=sum_range_self (a+b+1)
      rw [← Nat.cast_sum,h0,hs];push_cast;ring
    have h2a2 : 2*(Nat.choose (a+2) 2 : ℤ)=((a : ℤ)+2)*((a : ℤ)+1):=by
      exact_mod_cast choose_two_mul (a+1)
    have h2a1 : 2*(Nat.choose (a+1) 2 : ℤ)=((a : ℤ)+1)*(a : ℤ):=by
      exact_mod_cast choose_two_mul a
    have h2ab : 2*(Nat.choose (a+b+2) 2 : ℤ)=((a : ℤ)+b+2)*((a : ℤ)+b+1):=by
      exact_mod_cast choose_two_mul (a+b+1)
    have hcb2 : (Nat.choose (b+1) 2 : ℤ)=(Nat.choose b 2 : ℤ)+b:=by
      cases b with
      | zero => simp
      | succ k => exact_mod_cast (by rw [Nat.choose_succ_succ,Nat.choose_one_right];ring : Nat.choose (k+2) 2=Nat.choose (k+1) 2+(k+1))
    have hcb3 : (Nat.choose (b+1) 3 : ℤ)=(Nat.choose b 3 : ℤ)+(Nat.choose b 2 : ℤ):=by
      exact_mod_cast (by rw [Nat.choose_succ_succ];ring : Nat.choose (b+1) 3=Nat.choose b 3+Nat.choose b 2)
    have h2b : 2*(Nat.choose b 2 : ℤ)=(b : ℤ)*((b : ℤ) - 1):=by
      cases b with
      | zero => simp
      | succ k =>
        have h2k : 2*(Nat.choose (k+1) 2 : ℤ)=((k : ℤ)+1)*(k : ℤ):=by exact_mod_cast choose_two_mul k
        push_cast;linarith
    have hdiff_eq : (a : ℤ)*(a+b+2)+(Nat.choose (a+b+2) 2 : ℤ) =
        ((Nat.choose (a+2) 2 : ℤ)+2*(Nat.choose (a+1) 2 : ℤ)+a) +
        (2*(a : ℤ)+2)*b+(Nat.choose b 2 : ℤ):=by
      have h2eq : 2*((a : ℤ)*(a+b+2)+(Nat.choose (a+b+2) 2 : ℤ)) =
          2*(((Nat.choose (a+2) 2 : ℤ)+2*(Nat.choose (a+1) 2 : ℤ)+a) +
          (2*(a : ℤ)+2)*b+(Nat.choose b 2 : ℤ)):=by
        calc 2*((a : ℤ)*(a+b+2)+(Nat.choose (a+b+2) 2 : ℤ))
           =2*(a : ℤ)*(a+b+2)+2*(Nat.choose (a+b+2) 2 : ℤ):=by ring
          _=2*(a : ℤ)*(a+b+2)+((a : ℤ)+b+2)*((a : ℤ)+b+1):=by rw [h2ab]
          _=((a : ℤ)+2)*((a : ℤ)+1)+2*(((a : ℤ)+1)*(a : ℤ))+2*(a : ℤ) +
              2*(2*(a : ℤ)+2)*b+(b : ℤ)*((b : ℤ) - 1):=by ring
          _=2*(Nat.choose (a+2) 2 : ℤ)+2*(2*(Nat.choose (a+1) 2 : ℤ))+2*(a : ℤ) +
              2*(2*(a : ℤ)+2)*b+2*(Nat.choose b 2 : ℤ):=by rw [h2a2,h2a1,h2b]
          _=2*(((Nat.choose (a+2) 2 : ℤ)+2*(Nat.choose (a+1) 2 : ℤ)+a) +
              (2*(a : ℤ)+2)*b+(Nat.choose b 2 : ℤ)):=by ring
      omega
    rw [hsplit,ih,hsum_lin,hcb2,hcb3,hdiff_eq]
    push_cast;ring
private lemma ncard_R7_1 (n : ℕ) :
    (({x ∈ S_R7 n | x 3=0} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 5*(G 3 0*G 2 0)):=by
  let S1 : Set (Fin 6→ℕ):={x ∈ S_R7 n | x 3=0}
  let F:=(R2 n).filter (fun p => 3*p.1+2*p.2+5=n)
  have hcard : (S1.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S1 F
      (fun p => vec6 (1+p.1) (2+p.1+p.2) (2+p.1+p.2) 0 (2+p.1+p.2) (1+p.1))
    · intro p1 _ p2 _ heq;rcases p1 with ⟨a1,b1⟩;rcases p2 with ⟨a2,b2⟩
      have h0:=congrFun heq 0;have h1:=congrFun heq 1;dsimp [vec6] at h0 h1
      exact Prod.ext (by omega) (by omega)
    · ext x;simp only [S1,S_R7,R7Cond,mo,mi,mc,F,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,_,h3z,_⟩,hsum⟩,hx3⟩
        obtain ⟨hx45,hx5lo,hx4lo⟩:=h3z hx3
        have hx4eq : x 4=x 1:=by omega
        have hx5eq : x 5=x 0:=by omega
        obtain ⟨a,ha_eq⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb_eq⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        refine ⟨(a,b),⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨a,b⟩,⟨⟨_,_⟩,hsum⟩,rfl⟩
        try dsimp only at hsum ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inl (by omega),
          fun _ => ⟨by omega,by omega,by omega⟩,fun h => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,trivial⟩
  rw [hcard,coeff_X_pow_G2 5 3 0 2 0 n (by norm_num) (by norm_num),
    Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
private lemma ncard_R7_2 (n : ℕ) :
    (({x ∈ S_R7 n | 0 < x 3∧x 5=0} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 5*(G 3 0*G 2 2)):=by
  let S2 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧x 5=0}
  let F2:=(R2 n).filter (fun p => 3*p.1+2*p.2+5=n)
  let F:=(F2×ˢ(rn n)×ˢ(rn n)).filter (fun q => q.2.1 < q.2.2∧q.2.2 ≤ q.1.2+1)
  have hcard : (S2.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S2 F
      (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2) (2+q.1.1+q.1.2) (1+q.1.1+q.2.1) (1+q.1.1+q.2.2) 0)
    · intro q1 _ q2 _ heq;rcases q1 with ⟨⟨a1,b1⟩,u1,v1⟩;rcases q2 with ⟨⟨a2,b2⟩,u2,v2⟩
      have h0:=congrFun heq 0;have h1:=congrFun heq 1;have h3:=congrFun heq 3;have h4:=congrFun heq 4
      dsimp [vec6] at h0 h1 h3 h4
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
    · ext x;simp only [S2,S_R7,R7Cond,mo,mi,mc,
        F,F2,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_,h5z,_⟩,hsum⟩,hx3,hx5⟩
        obtain ⟨h3lo,h4lo,h3hi,h4hi,_⟩:=h5z hx5
        have hx34 : x 3 < x 4:=by rcases h34 with h | ⟨h1,h2⟩ <;> omega
        obtain ⟨a,ha_eq⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb_eq⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨u,hu_eq⟩ : ∃ u,x 0+u=x 3:=⟨x 3 - x 0,by omega⟩
        obtain ⟨v,hv_eq⟩ : ∃ v,x 0+v=x 4:=⟨x 4 - x 0,by omega⟩
        refine ⟨((a,b),u,v),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
          by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,b⟩,u,v⟩,⟨⟨⟨⟨_,_⟩,hsum⟩,_,_⟩,huv,hvb⟩,rfl⟩
        try dsimp only at hsum huv hvb ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inl (by omega),
          fun _ => by omega,fun _ => ⟨by omega,by omega,by omega,by omega,fun _ _ => by omega⟩,
          fun _ => ⟨by omega,by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,
          by omega⟩,by omega,trivial⟩
  have hfib : (F.card : ℤ)=∑ p ∈ F2,(Nat.choose (p.2+2) 2 : ℤ):=by
    have hsig : F.card=∑ p ∈ F2,((range (p.2+2)).sigma (fun v => range v)).card:=by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun q _ => ⟨q.1,⟨q.2.2,q.2.1⟩⟩)
      · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢
        exact ⟨hq.1.1,by omega,hq.2.1⟩
      · intro q1 _ q2 _ heq;rcases q1 with ⟨ab1,u1,v1⟩;rcases q2 with ⟨ab2,u2,v2⟩
        have hab : ab1=ab2:=congrArg Sigma.fst heq;subst hab
        have hrest:=eq_of_heq (Sigma.mk.inj heq).2
        have hv : v1=v2:=congrArg Sigma.fst hrest;subst hv
        have hu : u1=u2:=eq_of_heq (Sigma.mk.inj hrest).2;rw [hu]
      · intro ⟨⟨a,b⟩,⟨v,u⟩⟩ hq;simp only [F2,mem_sigma,mf,mp,mr] at hq
        refine ⟨((a,b),u,v),?_,rfl⟩
        simp only [F,F2,mf,mp,mr]
        exact ⟨⟨hq.1,by omega,by omega⟩,hq.2.2,by omega⟩
    have hnat : F.card=∑ p ∈ F2,Nat.choose (p.2+2) 2:=by
      rw [hsig];apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
      rw [Finset.card_sigma];simp only [Finset.card_range]
      exact sum_range_self (b+1)
    rw [hnat,Nat.cast_sum]
  rw [hcard,hfib,coeff_X_pow_G2 5 3 0 2 2 n (by norm_num) (by norm_num)]
  apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
private lemma r7_eq_B_card (n c m ra ru : ℕ)
    (hra : ra < 2) (hru : ru < 2) (hc : c=5+3*ra+2*ru)
    (hm : 1 ≤ m∧m ≤ 2) (hpar : 2*m+1 ≤ ra+ru+3∧ra+ru+2 ≤ 2*m+1) :
    (({x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5 < x 0+x 1 ∧
        x 0 ≤ x 3∧x 3 < x 1∧(x 0 - 1) % 2=ra∧(x 1 - x 3 - 1) % 2=ru} : Set (Fin 6→ℕ)).ncard : ℤ) =
      ∑ p ∈ (R3 n).filter
        (fun p => 6*p.1+4*p.2.1+2*p.2.2+c=n),
        ((p.1 : ℤ)+(p.2.1 : ℤ)+m):=by
  let S:={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5 < x 0+x 1 ∧
    x 0 ≤ x 3∧x 3 < x 1∧(x 0 - 1) % 2=ra∧(x 1 - x 3 - 1) % 2=ru}
  let F3:=(R3 n).filter
    (fun p => 6*p.1+4*p.2.1+2*p.2.2+c=n)
  let F:=(F3×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2.1+m)
  rw [← card_filter_F3_B_R7 n 6 4 2 c m (by norm_num) (by norm_num) (by norm_num) (by omega)]
  apply set_ncard_eq_card_image S F
    (fun q => vec6 (1+ra+2*q.1.1) (2+ra+ru+2*q.1.1+2*q.1.2.1+q.1.2.2)
      (2+ra+ru+2*q.1.1+2*q.1.2.1+q.1.2.2) (1+ra+2*q.1.1+q.1.2.2)
      (1+ra+2*q.1.1+q.1.2.2) (1+ra+ru+2*q.1.1+2*q.1.2.1 - q.2))
  · intro q1 h1 q2 h2 heq
    rcases q1 with ⟨⟨k1,j1,b1⟩,d1⟩;rcases q2 with ⟨⟨k2,j2,b2⟩,d2⟩
    simp only [F,F3,mf,mp,mr] at h1 h2;try dsimp only at h1 h2
    have h0:=congrFun heq 0;have h3:=congrFun heq 3;have h1':=congrFun heq 1;have h5:=congrFun heq 5
    dsimp [vec6] at h0 h3 h1' h5
    simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
  · ext x;simp only [S,S_R7,R7Cond,mo,mi,mc,
      F,F3,mf,mp,mr]
    constructor
    · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_,_,_,_,_⟩,hsum⟩,
        hx3,hx5,h34eq,hd33,hx03,hx31,hra_x,hru_x⟩
      have hmin : x 0+x 2 ≤ x 3+2*x 5:=by rcases h34 with h | ⟨_,h⟩ <;> omega
      obtain ⟨k,hk_eq⟩ : ∃ k,2*k+ra=x 0 - 1:=⟨(x 0 - 1) / 2,by omega⟩
      obtain ⟨j,hj_eq⟩ : ∃ j,2*j+ru=x 1 - x 3 - 1:=⟨(x 1 - x 3 - 1) / 2,by omega⟩
      obtain ⟨bp,hbp_eq⟩ : ∃ bp,x 0+bp=x 3:=⟨x 3 - x 0,by omega⟩
      obtain ⟨d,hd_eq⟩ : ∃ d,d+1+x 3+x 5=x 0+x 1:=⟨x 0+x 1 - x 3 - x 5 - 1,by omega⟩
      have hd_lt : d < k+j+m:=by omega
      refine ⟨((k,j,bp),d),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
        by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
      funext i;fin_cases i <;> dsimp [vec6] <;> omega
    · rintro ⟨⟨⟨k,j,bp⟩,d⟩,⟨⟨⟨⟨_,_,_⟩,hsum⟩,_⟩,hd⟩,rfl⟩
      try dsimp only at hsum hd ⊢
      simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
      refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inr ⟨trivial,by omega⟩,
        fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
        fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
        by omega,by omega,trivial,by omega,by omega,by omega,by omega,by omega⟩
private lemma r7_eq_C_card (n c m ra rb : ℕ)
    (hra : ra < 2) (hrb : rb < 2) (hc : c=8+3*ra+2*rb)
    (hm : 2 ≤ m∧m ≤ 3) (hpar : ra+rb+4 ≤ 2*m+1∧2*m ≤ ra+rb+4) :
    (({x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5 < x 0+x 1 ∧
        x 3 < x 0∧(x 3 - 1) % 2=ra∧(x 1 - x 0 - 1) % 2=rb} : Set (Fin 6→ℕ)).ncard : ℤ) =
      ∑ p ∈ (R3 n).filter
        (fun p => 3*p.1+4*p.2.1+6*p.2.2+c=n),
        ((p.1 : ℤ)+(p.2.1 : ℤ)+(p.2.2 : ℤ)+m):=by
  let S:={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5 < x 0+x 1 ∧
    x 3 < x 0∧(x 3 - 1) % 2=ra∧(x 1 - x 0 - 1) % 2=rb}
  let F3:=(R3 n).filter
    (fun p => 3*p.1+4*p.2.1+6*p.2.2+c=n)
  let F:=(F3×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2.1+q.1.2.2+m)
  rw [← card_filter_F3_C_R7 n 3 4 6 c m (by norm_num) (by norm_num) (by norm_num) (by omega)]
  apply set_ncard_eq_card_image S F
    (fun q => vec6 (2+ra+q.1.1+2*q.1.2.2) (3+ra+rb+q.1.1+2*q.1.2.1+2*q.1.2.2)
      (3+ra+rb+q.1.1+2*q.1.2.1+2*q.1.2.2) (1+ra+2*q.1.2.2)
      (1+ra+2*q.1.2.2) (3+ra+rb+2*q.1.1+2*q.1.2.1+2*q.1.2.2 - q.2))
  · intro q1 h1 q2 h2 heq
    rcases q1 with ⟨⟨m1,k1,j1⟩,d1⟩;rcases q2 with ⟨⟨m2,k2,j2⟩,d2⟩
    simp only [F,F3,mf,mp,mr] at h1 h2;try dsimp only at h1 h2
    have h3:=congrFun heq 3;have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h5:=congrFun heq 5
    dsimp [vec6] at h3 h0 h1' h5
    simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
  · ext x;simp only [S,S_R7,R7Cond,mo,mi,mc,
      F,F3,mf,mp,mr]
    constructor
    · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_,_,_,_,_⟩,hsum⟩,
        hx3,hx5,h34eq,hd33,hx30,hra_x,hrb_x⟩
      have hmin : x 0+x 2 ≤ x 3+2*x 5:=by rcases h34 with h | ⟨_,h⟩ <;> omega
      obtain ⟨j,hj_eq⟩ : ∃ j,2*j+ra=x 3 - 1:=⟨(x 3 - 1) / 2,by omega⟩
      obtain ⟨k,hk_eq⟩ : ∃ k,2*k+rb=x 1 - x 0 - 1:=⟨(x 1 - x 0 - 1) / 2,by omega⟩
      obtain ⟨mp,hmp_eq⟩ : ∃ mp,mp+1+x 3=x 0:=⟨x 0 - x 3 - 1,by omega⟩
      obtain ⟨d,hd_eq⟩ : ∃ d,d+1+x 3+x 5=x 0+x 1:=⟨x 0+x 1 - x 3 - x 5 - 1,by omega⟩
      have hd_lt : d < mp+k+j+m:=by omega
      refine ⟨((mp,k,j),d),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
        by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
      funext i;fin_cases i <;> dsimp [vec6] <;> omega
    · rintro ⟨⟨⟨mp,k,j⟩,d⟩,⟨⟨⟨⟨_,_,_⟩,hsum⟩,_⟩,hd⟩,rfl⟩
      try dsimp only at hsum hd ⊢
      simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
      refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inr ⟨trivial,by omega⟩,
        fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
        fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
        by omega,by omega,trivial,by omega,by omega,by omega,by omega⟩
private lemma ncard_R7_3_eq (n : ℕ) :
    (({x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n U_R7_eq:=by
  let Seq : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4}
  let Sd0 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5=x 0+x 1}
  let SA (r : ℕ) : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5 < x 0+x 1 ∧
    x 3=x 1∧(x 0 - 2) % 2=r}
  let SB (ra ru : ℕ) : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5 < x 0+x 1 ∧
    x 0 ≤ x 3∧x 3 < x 1∧(x 0 - 1) % 2=ra∧(x 1 - x 3 - 1) % 2=ru}
  let SC (ra rb : ℕ) : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4∧x 3+x 5 < x 0+x 1 ∧
    x 3 < x 0∧(x 3 - 1) % 2=ra∧(x 1 - x 0 - 1) % 2=rb}
  have hfin : Seq.Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hfd0 : Sd0.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hfA (r : ℕ) : (SA r).Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hfB (ra ru : ℕ) : (SB ra ru).Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hfC (ra rb : ℕ) : (SC ra rb).Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hu : Seq=Sd0 ∪ (SA 0 ∪ (SA 1 ∪ (SB 0 0 ∪ (SB 0 1 ∪ (SB 1 0 ∪ (SB 1 1 ∪
      (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1))))))))):=by
    ext x;simp only [Seq,Sd0,SA,SB,SC,Set.mem_union,mo]
    constructor
    · rintro ⟨hr7,hx3,hx5,h34eq⟩
      have hx0 : 0 < x 0:=hr7.1.1
      have hx01 : x 0 < x 1:=hr7.1.2.1
      have hx12 : x 1=x 2:=hr7.1.2.2.1
      have hd1 : x 3+x 4 ≤ x 1+x 2:=hr7.1.2.2.2.1
      have hd3 : x 4+x 5 ≤ x 0+x 1:=hr7.1.2.2.2.2.2.1
      have hx3le1 : x 3 ≤ x 1:=by omega
      by_cases hd33 : x 3+x 5=x 0+x 1
      · exact Or.inl ⟨hr7,hx3,hx5,h34eq,hd33⟩
      · have hd33lt : x 3+x 5 < x 0+x 1:=by omega
        by_cases h31 : x 3=x 1
        · have hx0gt1 : 2 ≤ x 0:=by
            have h34:=hr7.1.2.2.2.2.2.2.2.1
            have hmin : x 0+x 2 ≤ x 3+2*x 5:=by rcases h34 with h | ⟨_,h⟩ <;> omega
            omega
          have hr : (x 0 - 2) % 2=0∨(x 0 - 2) % 2=1:=by omega
          rcases hr with hr | hr
          · exact Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h31,hr⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h31,hr⟩))
        · have h3lt1 : x 3 < x 1:=by omega
          by_cases h03 : x 0 ≤ x 3
          · have hra : (x 0 - 1) % 2=0∨(x 0 - 1) % 2=1:=by omega
            have hru : (x 1 - x 3 - 1) % 2=0∨(x 1 - x 3 - 1) % 2=1:=by omega
            rcases hra with ha | ha <;> rcases hru with hu | hu
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h03,h3lt1,ha,hu⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h03,h3lt1,ha,hu⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h03,h3lt1,ha,hu⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h03,h3lt1,ha,hu⟩))))))
          · have h3lt0 : x 3 < x 0:=by omega
            have hra : (x 3 - 1) % 2=0∨(x 3 - 1) % 2=1:=by omega
            have hrb : (x 1 - x 0 - 1) % 2=0∨(x 1 - x 0 - 1) % 2=1:=by omega
            rcases hra with ha | ha <;> rcases hrb with hb | hb
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h3lt0,ha,hb⟩)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h3lt0,ha,hb⟩))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,hx3,hx5,h34eq,hd33lt,h3lt0,ha,hb⟩)))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr7,hx3,hx5,h34eq,hd33lt,h3lt0,ha,hb⟩)))))))))
    · rintro (h | h | h | h | h | h | h | h | h | h | h) <;> exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hd0 : Disjoint Sd0 (SA 0 ∪ (SA 1 ∪ (SB 0 0 ∪ (SB 0 1 ∪ (SB 1 0 ∪ (SB 1 1 ∪ (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1))))))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy|hy|hy|hy|hy) <;> simp only [Sd0,SA,SB,SC,mo] at hx hy <;> omega
  have hdA0 : Disjoint (SA 0) (SA 1 ∪ (SB 0 0 ∪ (SB 0 1 ∪ (SB 1 0 ∪ (SB 1 1 ∪ (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1)))))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy|hy|hy|hy) <;> simp only [SA,SB,SC,S_R7,R7Cond,mo] at hx hy <;> omega
  have hdA1 : Disjoint (SA 1) (SB 0 0 ∪ (SB 0 1 ∪ (SB 1 0 ∪ (SB 1 1 ∪ (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1))))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy|hy|hy) <;> simp only [SA,SB,SC,S_R7,R7Cond,mo] at hx hy <;> omega
  have hdB00 : Disjoint (SB 0 0) (SB 0 1 ∪ (SB 1 0 ∪ (SB 1 1 ∪ (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1)))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy|hy) <;> simp only [SB,SC,mo] at hx hy <;> omega
  have hdB01 : Disjoint (SB 0 1) (SB 1 0 ∪ (SB 1 1 ∪ (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy) <;> simp only [SB,SC,mo] at hx hy <;> omega
  have hdB10 : Disjoint (SB 1 0) (SB 1 1 ∪ (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1)))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy) <;> simp only [SB,SC,mo] at hx hy <;> omega
  have hdB11 : Disjoint (SB 1 1) (SC 0 0 ∪ (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy) <;> simp only [SB,SC,mo] at hx hy <;> omega
  have hdC00 : Disjoint (SC 0 0) (SC 0 1 ∪ (SC 1 0 ∪ SC 1 1)):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy) <;> simp only [SC,mo] at hx hy <;> omega
  have hdC01 : Disjoint (SC 0 1) (SC 1 0 ∪ SC 1 1):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy) <;> simp only [SC,mo] at hx hy <;> omega
  have hdC10 : Disjoint (SC 1 0) (SC 1 1):=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [SC,mo] at hx hy;omega
  have hsplit : (Seq.ncard : ℤ) =
      (Sd0.ncard : ℤ)+((SA 0).ncard : ℤ)+((SA 1).ncard : ℤ) +
      ((SB 0 0).ncard : ℤ)+((SB 0 1).ncard : ℤ)+((SB 1 0).ncard : ℤ)+((SB 1 1).ncard : ℤ) +
      ((SC 0 0).ncard : ℤ)+((SC 0 1).ncard : ℤ)+((SC 1 0).ncard : ℤ)+((SC 1 1).ncard : ℤ):=by
    rw [hu,
      su hd0 hfd0 ((hfA 0).union ((hfA 1).union ((hfB 0 0).union ((hfB 0 1).union ((hfB 1 0).union ((hfB 1 1).union ((hfC 0 0).union ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1)))))))))),
      su hdA0 (hfA 0) ((hfA 1).union ((hfB 0 0).union ((hfB 0 1).union ((hfB 1 0).union ((hfB 1 1).union ((hfC 0 0).union ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1))))))))),
      su hdA1 (hfA 1) ((hfB 0 0).union ((hfB 0 1).union ((hfB 1 0).union ((hfB 1 1).union ((hfC 0 0).union ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1)))))))),
      su hdB00 (hfB 0 0) ((hfB 0 1).union ((hfB 1 0).union ((hfB 1 1).union ((hfC 0 0).union ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1))))))),
      su hdB01 (hfB 0 1) ((hfB 1 0).union ((hfB 1 1).union ((hfC 0 0).union ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1)))))),
      su hdB10 (hfB 1 0) ((hfB 1 1).union ((hfC 0 0).union ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1))))),
      su hdB11 (hfB 1 1) ((hfC 0 0).union ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1)))),
      su hdC00 (hfC 0 0) ((hfC 0 1).union ((hfC 1 0).union (hfC 1 1))),
      su hdC01 (hfC 0 1) ((hfC 1 0).union (hfC 1 1)),
      su hdC10 (hfC 1 0) (hfC 1 1)]
    omega
  have hcd0 : (Sd0.ncard : ℤ)=PC n (PX ^ 5*(G 3 0*(G 2 1+G 2 0))):=by
    let F2:=(R2 n).filter (fun p => 3*p.1+2*p.2+5=n)
    let F:=(F2×ˢ(rn n)).filter (fun q => q.2 < q.1.2+2)
    have hcard : (Sd0.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image Sd0 F
        (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2) (2+q.1.1+q.1.2) (2+q.1.1+q.1.2 - q.2)
          (2+q.1.1+q.1.2 - q.2) (1+q.1.1+q.2))
      · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,b1⟩,u1⟩;rcases q2 with ⟨⟨a2,b2⟩,u2⟩
        simp only [F,F2,mf,mp,mr] at h1 h2;try dsimp only at h1 h2
        have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h5:=congrFun heq 5
        dsimp [vec6] at h0 h1' h5
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega⟩
      · ext x;simp only [Sd0,S_R7,R7Cond,mo,mi,mc,
          F,F2,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_,_,h11,h22,h33⟩,hsum⟩,hx3,hx5,h34eq,hd33⟩
          have hx0le3 : x 0 ≤ x 3:=by have:=(h33 (by omega)).1;omega
          have hx3le1 : x 3 ≤ x 1:=by omega
          obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
          obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
          obtain ⟨u,hu⟩ : ∃ u,u+x 3=x 1:=⟨x 1 - x 3,by omega⟩
          refine ⟨((a,b),u),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
            by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨a,b⟩,u⟩,⟨⟨⟨⟨_,_⟩,hsum⟩,_⟩,hu⟩,rfl⟩
          try dsimp only at hsum hu ⊢
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inr ⟨trivial,by omega⟩,
            fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
            fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
            by omega,by omega,trivial,by omega⟩
    have hfib : (F.card : ℤ)=∑ p ∈ F2,((p.2 : ℤ)+2):=by
      have hsig : F.card=∑ p ∈ F2,(range (p.2+2)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,u1⟩;rcases q2 with ⟨p2,u2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
        · intro ⟨⟨a,b⟩,u⟩ hq;simp only [F2,mem_sigma,mf,mp,mr] at hq
          refine ⟨((a,b),u),?_,rfl⟩;simp only [F,F2,mf,mp,mr]
          exact ⟨⟨hq.1,by omega⟩,hq.2⟩
      have hnat : F.card=∑ p ∈ F2,(p.2+2):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
      rw [hnat,Nat.cast_sum];push_cast;rfl
    have hm : PX ^ 5*(G 3 0*(G 2 1+G 2 0)) =
        PX ^ 5*(G 3 0*G 2 1)+PX ^ 5*(G 3 0*G 2 0):=by ring
    rw [hcard,hfib,hm,map_add,coeff_X_pow_G2 5 3 0 2 1 n (by norm_num) (by norm_num),
      coeff_X_pow_G2 5 3 0 2 0 n (by norm_num) (by norm_num),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro ⟨a,b⟩ _;simp [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
  have hcA (r c : ℕ) (hr : r < 2) (hc : c=8+3*r) :
      ((SA r).ncard : ℤ)=PC n (PX ^ c*(G 6 1*G 2 0)):=by
    let F2:=(R2 n).filter (fun p => 6*p.1+2*p.2+c=n)
    let F:=(F2×ˢ(rn n)).filter (fun q => q.2 < q.1.1+1)
    have hcard : ((SA r).ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image (SA r) F
        (fun q => vec6 (2+r+2*q.1.1) (3+r+2*q.1.1+q.1.2) (3+r+2*q.1.1+q.1.2)
          (3+r+2*q.1.1+q.1.2) (3+r+2*q.1.1+q.1.2) (1+r+2*q.1.1 - q.2))
      · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨k1,b1⟩,d1⟩;rcases q2 with ⟨⟨k2,b2⟩,d2⟩
        simp only [F,F2,mf,mp,mr] at h1 h2;try dsimp only at h1 h2
        have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h5:=congrFun heq 5
        dsimp [vec6] at h0 h1' h5
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega⟩
      · ext x;simp only [SA,S_R7,R7Cond,mo,mi,mc,
          F,F2,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_⟩,hsum⟩,hx3,hx5,h34eq,hd33,h31,hrx⟩
          have hmin : x 0+x 2 ≤ x 3+2*x 5:=by rcases h34 with h | ⟨_,h⟩ <;> omega
          obtain ⟨k,hk⟩ : ∃ k,2*k+r=x 0 - 2:=⟨(x 0 - 2) / 2,by omega⟩
          obtain ⟨b,hb⟩ : ∃ b,1+x 0+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
          obtain ⟨d,hd⟩ : ∃ d,d+1+x 5=x 0:=⟨x 0 - x 5 - 1,by omega⟩
          refine ⟨((k,b),d),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
            by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨k,b⟩,d⟩,⟨⟨⟨⟨_,_⟩,hsum⟩,_⟩,hd⟩,rfl⟩
          try dsimp only at hsum hd ⊢
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inr ⟨trivial,by omega⟩,
            fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
            fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
            by omega,by omega,trivial,by omega,trivial,by omega⟩
    have hfib : (F.card : ℤ)=∑ p ∈ F2,((p.1 : ℤ)+1):=by
      have hsig : F.card=∑ p ∈ F2,(range (p.1+1)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,d1⟩;rcases q2 with ⟨p2,d2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
        · intro ⟨⟨k,b⟩,d⟩ hq;simp only [F2,mem_sigma,mf,mp,mr] at hq
          refine ⟨((k,b),d),?_,rfl⟩;simp only [F,F2,mf,mp,mr]
          exact ⟨⟨hq.1,by omega⟩,hq.2⟩
      have hnat : F.card=∑ p ∈ F2,(p.1+1):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
      rw [hnat,Nat.cast_sum];push_cast;rfl
    rw [hcard,hfib,coeff_X_pow_G2 c 6 1 2 0 n (by norm_num) (by norm_num)]
    apply Finset.sum_congr rfl;intro ⟨k,b⟩ _;simp [Nat.choose_one_right,Nat.choose_zero_right]
  have hcA0:=hcA 0 8 (by norm_num) (by norm_num)
  have hcA1:=hcA 1 11 (by norm_num) (by norm_num)
  have hcB00 : ((SB 0 0).ncard : ℤ)=PC n (PX ^ 5*(S_64_1*G 2 0)):=by
    rw [← sum_S64_1_G20 5 n];exact r7_eq_B_card n 5 1 0 0 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hcB01 : ((SB 0 1).ncard : ℤ)=PC n (PX ^ 7*(S_64_1*G 2 0)):=by
    rw [← sum_S64_1_G20 7 n];exact r7_eq_B_card n 7 1 0 1 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hcB10 : ((SB 1 0).ncard : ℤ)=PC n (PX ^ 8*(S_64_1*G 2 0)):=by
    rw [← sum_S64_1_G20 8 n];exact r7_eq_B_card n 8 1 1 0 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hcB11 : ((SB 1 1).ncard : ℤ)=PC n (PX ^ 10*(S_64_2*G 2 0)):=by
    rw [← sum_S64_2_G20 10 n];exact r7_eq_B_card n 10 2 1 1 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hcC00 : ((SC 0 0).ncard : ℤ)=PC n (PX ^ 8*G346_2):=by
    rw [← sum_G346_2 8 n];exact r7_eq_C_card n 8 2 0 0 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hcC01 : ((SC 0 1).ncard : ℤ)=PC n (PX ^ 10*G346_2):=by
    rw [← sum_G346_2 10 n];exact r7_eq_C_card n 10 2 0 1 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hcC10 : ((SC 1 0).ncard : ℤ)=PC n (PX ^ 11*G346_2):=by
    rw [← sum_G346_2 11 n];exact r7_eq_C_card n 11 2 1 0 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hcC11 : ((SC 1 1).ncard : ℤ)=PC n (PX ^ 13*G346_3):=by
    rw [← sum_G346_3 13 n];exact r7_eq_C_card n 13 3 1 1 (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have hps : U_R7_eq =
      PX ^ 5*(G 3 0*(G 2 1+G 2 0)) +
      PX ^ 8*(G 6 1*G 2 0)+PX ^ 11*(G 6 1*G 2 0) +
      PX ^ 5*(S_64_1*G 2 0)+PX ^ 7*(S_64_1*G 2 0) +
      PX ^ 8*(S_64_1*G 2 0)+PX ^ 10*(S_64_2*G 2 0) +
      PX ^ 8*G346_2+PX ^ 10*G346_2 +
      PX ^ 11*G346_2+PX ^ 13*G346_3:=by
    rw [U_R7_eq];ring
  rw [hps,map_add,map_add,map_add,map_add,map_add,map_add,map_add,map_add,map_add,map_add]
  rw [hsplit,hcd0,hcA0,hcA1,hcB00,hcB01,hcB10,hcB11,hcC00,hcC01,hcC10,hcC11]
private lemma sum_F2_shift (n c sa sb : ℕ) (f : ℕ→ℕ→ℤ)
    (hf0 : ∀ a b,(a < sa∨b < sb)→f a b=0) :
    ∑ p ∈ (R2 n).filter (fun p => 3*p.1+2*p.2+c=n),f p.1 p.2 =
    ∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+(c+3*sa+2*sb)=n),
      f (q.1+sa) (q.2+sb):=by
  let F:=(R2 n).filter (fun p => 3*p.1+2*p.2+c=n)
  let Fs:=F.filter (fun p => sa ≤ p.1∧sb ≤ p.2)
  have hsub : ∑ p ∈ F,f p.1 p.2=∑ p ∈ Fs,f p.1 p.2:=by
    symm;apply Finset.sum_subset (Finset.filter_subset _ F)
    intro p hp hnot
    have hnot' : ¬(sa ≤ p.1∧sb ≤ p.2):=fun h => hnot (mf.mpr ⟨hp,h⟩)
    exact hf0 p.1 p.2 (by omega)
  rw [hsub]
  apply Finset.sum_bij (fun p _ => (p.1 - sa,p.2 - sb))
  · intro p hp;simp only [Fs,F,mf,mp,mr] at hp ⊢
    have h1 : 3*(p.1 - sa)+3*sa=3*p.1:=by omega
    have h2 : 2*(p.2 - sb)+2*sb=2*p.2:=by omega
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  · intro p1 hp1 p2 hp2 heq
    rcases p1 with ⟨a1,b1⟩;rcases p2 with ⟨a2,b2⟩
    simp only [Fs,mf] at hp1 hp2
    simp only [Prod.mk.injEq] at heq;exact Prod.ext (by omega) (by omega)
  · intro q hq;simp only [mf,mp,mr] at hq
    refine ⟨(q.1+sa,q.2+sb),?_,?_⟩
    · simp only [Fs,F,mf,mp,mr]
      exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega,by omega⟩
    · exact Prod.ext (by omega) (by omega)
  · intro p hp;simp only [Fs,mf] at hp
    have h1 : p.1 - sa+sa=p.1:=by omega
    have h2 : p.2 - sb+sb=p.2:=by omega
    rw [h1,h2]
private lemma sum_F3_shift (n w1 w2 w3 c s1 s2 s3 : ℕ) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (f : ℕ→ℕ→ℕ→ℤ) (hf0 : ∀ a b d,(a < s1∨b < s2∨d < s3)→f a b d=0) :
    ∑ p ∈ (R3 n).filter
      (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n),f p.1 p.2.1 p.2.2 =
    ∑ q ∈ (R3 n).filter
      (fun q => w1*q.1+w2*q.2.1+w3*q.2.2+(c+w1*s1+w2*s2+w3*s3)=n),
      f (q.1+s1) (q.2.1+s2) (q.2.2+s3):=by
  let F:=(R3 n).filter
    (fun p => w1*p.1+w2*p.2.1+w3*p.2.2+c=n)
  let Fs:=F.filter (fun p => s1 ≤ p.1∧s2 ≤ p.2.1∧s3 ≤ p.2.2)
  have hsub : ∑ p ∈ F,f p.1 p.2.1 p.2.2=∑ p ∈ Fs,f p.1 p.2.1 p.2.2:=by
    symm;apply Finset.sum_subset (Finset.filter_subset _ F)
    intro p hp hnot
    have hnot' : ¬(s1 ≤ p.1∧s2 ≤ p.2.1∧s3 ≤ p.2.2):=fun h => hnot (mf.mpr ⟨hp,h⟩)
    exact hf0 p.1 p.2.1 p.2.2 (by omega)
  rw [hsub]
  apply Finset.sum_bij (fun p _ => (p.1 - s1,p.2.1 - s2,p.2.2 - s3))
  · intro ⟨a,b,d⟩ hp;simp only [Fs,F,mf,mp,mr] at hp ⊢
    have h1 : a - s1 ≤ w1*(a - s1):=Nat.le_mul_of_pos_left _ hw1
    have h2 : b - s2 ≤ w2*(b - s2):=Nat.le_mul_of_pos_left _ hw2
    have h3 : d - s3 ≤ w3*(d - s3):=Nat.le_mul_of_pos_left _ hw3
    have hm1 : w1*a=w1*(a - s1)+w1*s1:=by rw [← Nat.mul_add,Nat.sub_add_cancel hp.2.1]
    have hm2 : w2*b=w2*(b - s2)+w2*s2:=by rw [← Nat.mul_add,Nat.sub_add_cancel hp.2.2.1]
    have hm3 : w3*d=w3*(d - s3)+w3*s3:=by rw [← Nat.mul_add,Nat.sub_add_cancel hp.2.2.2]
    exact ⟨⟨by omega,by omega,by omega⟩,by linarith [hp.1.2,hm1,hm2,hm3]⟩
  · intro ⟨a1,b1,d1⟩ hp1 ⟨a2,b2,d2⟩ hp2 heq
    simp only [Fs,mf] at hp1 hp2
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨by omega,by omega,by omega⟩
  · intro ⟨a,b,d⟩ hq;simp only [mf,mp,mr] at hq
    have h1 : a+s1 ≤ w1*(a+s1):=Nat.le_mul_of_pos_left _ hw1
    have h2 : b+s2 ≤ w2*(b+s2):=Nat.le_mul_of_pos_left _ hw2
    have h3 : d+s3 ≤ w3*(d+s3):=Nat.le_mul_of_pos_left _ hw3
    have hm1 : w1*(a+s1)=w1*a+w1*s1:=Nat.mul_add _ _ _
    have hm2 : w2*(b+s2)=w2*b+w2*s2:=Nat.mul_add _ _ _
    have hm3 : w3*(d+s3)=w3*d+w3*s3:=Nat.mul_add _ _ _
    refine ⟨(a+s1,b+s2,d+s3),?_,?_⟩
    · simp only [Fs,F,mf,mp,mr]
      exact ⟨⟨⟨by omega,by omega,by omega⟩,by linarith [hq.2,hm1,hm2,hm3]⟩,by omega,by omega,by omega⟩
    · simp only [Prod.mk.injEq]
      exact ⟨by omega,by omega,by omega⟩
  · intro p hp;simp only [Fs,mf] at hp
    have h1 : p.1 - s1+s1=p.1:=by omega
    have h2 : p.2.1 - s2+s2=p.2.1:=by omega
    have h3 : p.2.2 - s3+s3=p.2.2:=by omega
    rw [h1,h2,h3]
private lemma ncard_R7_lt_0 (n : ℕ) :
    (({x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5=x 0+x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 5*(
        (G 3 1*G 2 0+G 3 0*G 2 1 - G 3 0*G 2 0) +
        (PX ^ 3*(G 3 1*G 2 0)+PX ^ 2*(G 3 0*G 2 1))*G 2 0)):=by
  let S0 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5=x 0+x 1}
  let S0a : Set (Fin 6→ℕ):={x ∈ S0 | x 4=x 1}
  let S0b : Set (Fin 6→ℕ):={x ∈ S0 | x 4 < x 1}
  have hfin : S0.Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hfa : S0a.Finite:=hfin.subset (fun _ h => h.1)
  have hfb : S0b.Finite:=hfin.subset (fun _ h => h.1)
  have hu : S0=S0a ∪ S0b:=by
    ext x;simp only [S0,S0a,S0b,Set.mem_union,mo]
    constructor
    · rintro ⟨hr7,hx3,hx5,hx34,hd33⟩
      rcases hr7.1 with ⟨_,_,_,_,_,_,_,_,_,_,_,_,h33⟩
      have hx4le1 : x 4 ≤ x 1:=by have:=(h33 hd33).2;omega
      by_cases h41 : x 4=x 1
      · exact Or.inl ⟨⟨hr7,hx3,hx5,hx34,hd33⟩,h41⟩
      · exact Or.inr ⟨⟨hr7,hx3,hx5,hx34,hd33⟩,by omega⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint S0a S0b:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [S0a,S0b,mo] at hx hy;omega
  have hsplit : (S0.ncard : ℤ)=(S0a.ncard : ℤ)+(S0b.ncard : ℤ):=by
    rw [hu,su hdisj hfa hfb];omega
  have hca : (S0a.ncard : ℤ)=PC n (PX ^ 5*(G 3 1*G 2 0+G 3 0*G 2 1 - G 3 0*G 2 0)):=by
    let F2:=(R2 n).filter (fun p => 3*p.1+2*p.2+5=n)
    let F:=(F2×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2+1)
    have hcard : (S0a.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S0a F
        (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2) (2+q.1.1+q.1.2) (1+q.2) (2+q.1.1+q.1.2) (1+q.1.1))
      · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,b1⟩,k1⟩;rcases q2 with ⟨⟨a2,b2⟩,k2⟩
        simp only [F,F2,mf,mp,mr] at h1 h2
        have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h3:=congrFun heq 3
        dsimp [vec6] at h0 h1' h3
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega⟩
      · ext x;simp only [S0a,S0,S_R7,R7Cond,mo,mi,mc,
          F,F2,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_⟩,hsum⟩,hx3,hx5,hx34,hd33⟩,hx41⟩
          obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
          obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
          obtain ⟨k,hk⟩ : ∃ k,1+k=x 3:=⟨x 3 - 1,by omega⟩
          refine ⟨((a,b),k),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
            by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨a,b⟩,k⟩,⟨⟨⟨⟨_,_⟩,hsum⟩,_⟩,hk⟩,rfl⟩
          try dsimp only at hsum hk ⊢
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inl (by omega),
            fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
            fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
            by omega,by omega,by omega,by omega⟩,trivial⟩
    have hfib : (F.card : ℤ)=∑ p ∈ F2,((p.1 : ℤ)+(p.2 : ℤ)+1):=by
      have hsig : F.card=∑ p ∈ F2,(range (p.1+p.2+1)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,k1⟩;rcases q2 with ⟨p2,k2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
        · intro ⟨⟨a,b⟩,k⟩ hq;simp only [F2,mem_sigma,mf,mp,mr] at hq
          refine ⟨((a,b),k),?_,rfl⟩;simp only [F,F2,mf,mp,mr]
          exact ⟨⟨hq.1,by omega⟩,hq.2⟩
      have hnat : F.card=∑ p ∈ F2,(p.1+p.2+1):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
      rw [hnat,Nat.cast_sum];push_cast;rfl
    have hm : PX ^ 5*(G 3 1*G 2 0+G 3 0*G 2 1 - G 3 0*G 2 0) =
        PX ^ 5*(G 3 1*G 2 0)+PX ^ 5*(G 3 0*G 2 1) - PX ^ 5*(G 3 0*G 2 0):=by ring
    rw [hcard,hfib,hm,map_sub,map_add,
      coeff_X_pow_G2 5 3 1 2 0 n (by norm_num) (by norm_num),
      coeff_X_pow_G2 5 3 0 2 1 n (by norm_num) (by norm_num),
      coeff_X_pow_G2 5 3 0 2 0 n (by norm_num) (by norm_num),
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro ⟨a,b⟩ _;simp [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
  have hcb : (S0b.ncard : ℤ)=PC n (PX ^ 5*((PX ^ 3*(G 3 1*G 2 0)+PX ^ 2*(G 3 0*G 2 1))*G 2 0)):=by
    let F3:=(R3 n).filter (fun p => 3*p.1+2*p.2.1+2*p.2.2+5=n)
    let F:=(F3×ˢ(rn n)).filter (fun q => q.2 < q.1.1+q.1.2.2)
    have hcard : (S0b.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image S0b F
        (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2.1+q.1.2.2) (2+q.1.1+q.1.2.1+q.1.2.2)
          (1+q.2) (1+q.1.1+q.1.2.2) (2+q.1.1+q.1.2.1))
      · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,u1,w1⟩,k1⟩;rcases q2 with ⟨⟨a2,u2,w2⟩,k2⟩
        simp only [F,F3,mf,mp,mr] at h1 h2
        have h0:=congrFun heq 0;have h4:=congrFun heq 4;have h5:=congrFun heq 5;have h3:=congrFun heq 3
        dsimp [vec6] at h0 h4 h5 h3
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
      · ext x;simp only [S0b,S0,S_R7,R7Cond,mo,mi,mc,
          F,F3,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_,_,_,_,h33⟩,hsum⟩,hx3,hx5,hx34,hd33⟩,hx41⟩
          have hx04 : x 0 ≤ x 4:=(h33 hd33).1
          obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
          obtain ⟨w,hw⟩ : ∃ w,1+a+w=x 4:=⟨x 4 - x 0,by omega⟩
          obtain ⟨up,hup⟩ : ∃ up,2+a+up=x 5:=⟨x 1 - x 4 - 1,by omega⟩
          obtain ⟨k,hk⟩ : ∃ k,1+k=x 3:=⟨x 3 - 1,by omega⟩
          refine ⟨((a,up,w),k),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
            by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨a,up,w⟩,k⟩,⟨⟨⟨⟨_,_,_⟩,hsum⟩,_⟩,hk⟩,rfl⟩
          try dsimp only at hsum hk ⊢
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inl (by omega),
            fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
            fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
            by omega,by omega,by omega,by omega⟩,by omega⟩
    have hfib : (F.card : ℤ)=∑ p ∈ F3,((p.1 : ℤ)+(p.2.2 : ℤ)):=by
      have hsig : F.card=∑ p ∈ F3,(range (p.1+p.2.2)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,k1⟩;rcases q2 with ⟨p2,k2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
        · intro ⟨⟨a,up,w⟩,k⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
          refine ⟨((a,up,w),k),?_,rfl⟩;simp only [F,F3,mf,mp,mr]
          exact ⟨⟨hq.1,by omega⟩,hq.2⟩
      have hnat : F.card=∑ p ∈ F3,(p.1+p.2.2):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
      rw [hnat,Nat.cast_sum];push_cast;rfl
    have ht1 : ∑ p ∈ F3,(p.1 : ℤ)=PC n (PX ^ 8*(G 3 1*G 2 0*G 2 0)):=by
      rw [sum_F3_shift n 3 2 2 5 1 0 0 (by norm_num) (by norm_num) (by norm_num) (fun a _ _ => (a : ℤ))
        (fun a _ _ h => by rcases h with h | h | h <;> omega)]
      rw [coeff_X_pow_G3 8 3 1 2 0 2 0 n (by norm_num) (by norm_num) (by norm_num)]
      apply Finset.sum_congr rfl;intro ⟨a',_,_⟩ _;simp [Nat.choose_one_right,Nat.choose_zero_right]
    have ht2 : ∑ p ∈ F3,(p.2.2 : ℤ)=PC n (PX ^ 7*(G 3 0*G 2 1*G 2 0)):=by
      rw [sum_F3_shift n 3 2 2 5 0 0 1 (by norm_num) (by norm_num) (by norm_num) (fun _ _ w => (w : ℤ))
        (fun _ _ w h => by rcases h with h | h | h <;> omega)]
      have hm : PX ^ 7*(G 3 0*G 2 1*G 2 0)=PX ^ 7*(G 3 0*G 2 0*G 2 1):=by ring
      rw [hm,coeff_X_pow_G3 7 3 0 2 0 2 1 n (by norm_num) (by norm_num) (by norm_num)]
      apply Finset.sum_congr rfl;intro ⟨_,_,w'⟩ _;simp [Nat.choose_one_right,Nat.choose_zero_right]
    have hps : PX ^ 5*((PX ^ 3*(G 3 1*G 2 0)+PX ^ 2*(G 3 0*G 2 1))*G 2 0) =
        PX ^ 8*(G 3 1*G 2 0*G 2 0)+PX ^ 7*(G 3 0*G 2 1*G 2 0):=by ring
    rw [hcard,hfib,Finset.sum_add_distrib,ht1,ht2,hps,map_add]
  have hps : PX ^ 5*(
      (G 3 1*G 2 0+G 3 0*G 2 1 - G 3 0*G 2 0) +
      (PX ^ 3*(G 3 1*G 2 0)+PX ^ 2*(G 3 0*G 2 1))*G 2 0) =
      PX ^ 5*(G 3 1*G 2 0+G 3 0*G 2 1 - G 3 0*G 2 0) +
      PX ^ 5*((PX ^ 3*(G 3 1*G 2 0)+PX ^ 2*(G 3 0*G 2 1))*G 2 0):=by ring
  rw [hps,map_add,hsplit,hca,hcb]
private lemma ncard_R7_lt_p1 (n : ℕ) :
    (({x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5 < x 0+x 1∧x 4 ≤ x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 5*(
        4*(PX ^ 3*(G 3 3*G 2 0)) +
        PX ^ 2*((G 3 2+PX ^ 3*(2*G 3 2+G 3 1))*G 2 1) +
        PX ^ 4*((2*(PX ^ 3*G 3 1)+2*G 3 0)*G 2 2) +
        PX ^ 6*(G 3 0*G 2 3))):=by
  let S1 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5 < x 0+x 1∧x 4 ≤ x 1}
  let F2:=(R2 n).filter (fun p => 3*p.1+2*p.2+5=n)
  let F:=(F2×ˢ(rn n)×ˢ(rn n)×ˢ(rn n)).filter
    (fun q => q.2.1 ≤ q.1.1+q.1.2∧q.2.2.1 < q.1.1+q.1.2+1 - q.2.1∧q.2.2.2 < q.1.1+q.2.1)
  have hcard : (S1.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S1 F
      (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2) (2+q.1.1+q.1.2) (1+q.2.2.1)
        (2+q.1.1+q.1.2 - q.2.1) (1+q.2.2.2))
    · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,b1⟩,u1,j1,k1⟩;rcases q2 with ⟨⟨a2,b2⟩,u2,j2,k2⟩
      simp only [F,F2,mf,mp,mr] at h1 h2;try dsimp only at h1 h2
      have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h3:=congrFun heq 3
      have h4:=congrFun heq 4;have h5:=congrFun heq 5
      dsimp [vec6] at h0 h1' h3 h4 h5
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
    · ext x;simp only [S1,S_R7,R7Cond,mo,mi,mc,
        F,F2,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_⟩,hsum⟩,hx3,hx5,hx34,hd33,hx41⟩
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨u,hu⟩ : ∃ u,u+x 4=x 1:=⟨x 1 - x 4,by omega⟩
        obtain ⟨j,hj⟩ : ∃ j,1+j=x 3:=⟨x 3 - 1,by omega⟩
        obtain ⟨k,hk⟩ : ∃ k,1+k=x 5:=⟨x 5 - 1,by omega⟩
        refine ⟨((a,b),u,j,k),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,
          by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,b⟩,u,j,k⟩,⟨⟨⟨⟨_,_⟩,hsum⟩,_,_,_⟩,hu,hj,hk⟩,rfl⟩
        try dsimp only at hsum hu hj hk ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inl (by omega),
          fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
          by omega,by omega,by omega,by omega,by omega⟩
  have hfib : (F.card : ℤ)=∑ p ∈ F2,
      (4*(Nat.choose (p.1+2) 3 : ℤ) +
      ((Nat.choose (p.1+2) 2 : ℤ)+2*(Nat.choose (p.1+1) 2 : ℤ)+p.1)*p.2 +
      (2*(p.1 : ℤ)+2)*(Nat.choose p.2 2 : ℤ)+(Nat.choose p.2 3 : ℤ)):=by
    have hsig : F.card=∑ p ∈ F2,
        ∑ u ∈ range (p.1+p.2+1),(p.1+p.2+1 - u)*(p.1+u):=by
      have hcard_u : ∀ p ∈ F2,
          ((range (p.1+p.2+1)).sigma (fun u => range (p.1+p.2+1 - u)×ˢrange (p.1+u))).card =
          ∑ u ∈ range (p.1+p.2+1),(p.1+p.2+1 - u)*(p.1+u):=by
        intro p _;rw [Finset.card_sigma]
        apply Finset.sum_congr rfl;intro u _;rw [Finset.card_product,Finset.card_range,Finset.card_range]
      have hbij : F.card=∑ p ∈ F2,
          ((range (p.1+p.2+1)).sigma (fun u => range (p.1+p.2+1 - u)×ˢrange (p.1+u))).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,⟨q.2.1,(q.2.2.1,q.2.2.2)⟩⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢
          exact ⟨hq.1.1,by omega,hq.2.2.1,hq.2.2.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨ab1,u1,j1,k1⟩;rcases q2 with ⟨ab2,u2,j2,k2⟩
          have hab : ab1=ab2:=congrArg Sigma.fst heq;subst hab
          have hr:=eq_of_heq (Sigma.mk.inj heq).2
          have hu : u1=u2:=congrArg Sigma.fst hr;subst hu
          have hjk:=eq_of_heq (Sigma.mk.inj hr).2
          simp only [Prod.mk.injEq] at hjk;obtain ⟨rfl,rfl⟩:=hjk;rfl
        · intro ⟨⟨a,b⟩,⟨u,⟨j,k⟩⟩⟩ hq;simp only [F2,mem_sigma,mf,mp,mr] at hq
          refine ⟨((a,b),u,j,k),?_,rfl⟩
          simp only [F,F2,mf,mp,mr]
          exact ⟨⟨hq.1,by omega,by omega,by omega⟩,by omega,hq.2.2.1,hq.2.2.2⟩
      rw [hbij];apply Finset.sum_congr rfl;exact hcard_u
    rw [hsig,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
    dsimp only;rw [Nat.cast_sum]
    have hmul : ∑ u ∈ range (a+b+1),(((a+b+1 - u)*(a+u) : ℕ) : ℤ) =
        ∑ u ∈ range (a+b+1),(((a+b+1 - u : ℕ) : ℤ)*((a+u : ℕ) : ℤ)):=by
      apply Finset.sum_congr rfl;intro u _;push_cast;rfl
    rw [hmul,sum_r7_lt_p1]
  have ht1 : ∑ p ∈ F2,(4*(Nat.choose (p.1+2) 3 : ℤ)) =
      PC n (PX ^ 5*(4*(PX ^ 3*(G 3 3*G 2 0)))):=by
    rw [sum_F2_shift n 5 1 0 (fun a _ => 4*(Nat.choose (a+2) 3 : ℤ))
      (fun a b h => by
        rcases h with h | h
        · interval_cases a;simp
        · omega)]
    have hm : PX ^ 5*(4*(PX ^ 3*(G 3 3*G 2 0))) =
        (4 : ℤ) • (PX ^ 8*(G 3 3*G 2 0)):=by rw [zsmul_eq_mul];push_cast;ring
    rw [hm,map_zsmul,zsmul_eq_mul,coeff_X_pow_G2 8 3 3 2 0 n (by norm_num) (by norm_num),Finset.mul_sum]
    apply Finset.sum_congr rfl;intro ⟨a',b⟩ _
    simp only [Nat.choose_zero_right,add_zero]
    have hidx : a'+1+2=a'+3:=by omega
    rw [hidx];push_cast;ring
  have ht2 : ∑ p ∈ F2,(((Nat.choose (p.1+2) 2 : ℤ)+2*(Nat.choose (p.1+1) 2 : ℤ)+p.1)*p.2) =
      PC n (PX ^ 5*(PX ^ 2*((G 3 2+PX ^ 3*(2*G 3 2+G 3 1))*G 2 1))):=by
    rw [sum_F2_shift n 5 0 1
      (fun a b => ((Nat.choose (a+2) 2 : ℤ)+2*(Nat.choose (a+1) 2 : ℤ)+a)*b)
      (fun a b h => by
        rcases h with h | h
        · omega
        · interval_cases b;simp)]
    simp only [add_zero,mul_zero,mul_one]
    have hsplit_a : ∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+7=n),
        ((Nat.choose (q.1+2) 2 : ℤ)+2*(Nat.choose (q.1+1) 2 : ℤ)+q.1)*((q.2+1 : ℕ) : ℤ) =
        (∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+7=n),
          (Nat.choose (q.1+2) 2 : ℤ)*((q.2+1 : ℕ) : ℤ)) +
        (∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+7=n),
          (2*(Nat.choose (q.1+1) 2 : ℤ)+q.1)*((q.2+1 : ℕ) : ℤ)):=by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro ⟨a,b⟩ _;ring
    have ha1 : ∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+7=n),
        (Nat.choose (q.1+2) 2 : ℤ)*((q.2+1 : ℕ) : ℤ) =
        PC n (PX ^ 7*(G 3 2*G 2 1)):=by
      rw [coeff_X_pow_G2 7 3 2 2 1 n (by norm_num) (by norm_num)]
      apply Finset.sum_congr rfl;intro ⟨a,b⟩ _;simp [Nat.choose_one_right]
    have ha2 : ∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+7=n),
        (2*(Nat.choose (q.1+1) 2 : ℤ)+q.1)*((q.2+1 : ℕ) : ℤ) =
        PC n (PX ^ 10*(2*G 3 2*G 2 1+G 3 1*G 2 1)):=by
      rw [sum_F2_shift n 7 1 0 (fun a b => (2*(Nat.choose (a+1) 2 : ℤ)+a)*((b+1 : ℕ) : ℤ))
        (fun a b h => by
          rcases h with h | h
          · interval_cases a;simp
          · omega)]
      simp only [add_zero,mul_zero,mul_one]
      have hm : PX ^ 10*(2*G 3 2*G 2 1+G 3 1*G 2 1) =
          (2 : ℤ) • (PX ^ 10*(G 3 2*G 2 1))+PX ^ 10*(G 3 1*G 2 1):=by
        rw [zsmul_eq_mul];push_cast;ring
      rw [hm,map_add,map_zsmul,zsmul_eq_mul,
        coeff_X_pow_G2 10 3 2 2 1 n (by norm_num) (by norm_num),
        coeff_X_pow_G2 10 3 1 2 1 n (by norm_num) (by norm_num),
        Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro ⟨a',b⟩ _
      simp only [Nat.choose_one_right,add_zero]
      have hidx : a'+1+1=a'+2:=by omega
      rw [hidx];push_cast;ring
    have hps : PX ^ 5*(PX ^ 2*((G 3 2+PX ^ 3*(2*G 3 2+G 3 1))*G 2 1)) =
        PX ^ 7*(G 3 2*G 2 1)+PX ^ 10*(2*G 3 2*G 2 1+G 3 1*G 2 1):=by ring
    rw [hsplit_a,ha1,ha2,hps,map_add]
  have ht3 : ∑ p ∈ F2,((2*(p.1 : ℤ)+2)*(Nat.choose p.2 2 : ℤ)) =
      PC n (PX ^ 5*(PX ^ 4*((2*(PX ^ 3*G 3 1)+2*G 3 0)*G 2 2))):=by
    rw [sum_F2_shift n 5 0 2 (fun a b => (2*(a : ℤ)+2)*(Nat.choose b 2 : ℤ))
      (fun a b h => by
        rcases h with h | h
        · omega
        · rw [Nat.choose_eq_zero_of_lt h];simp)]
    simp only [add_zero,mul_zero,mul_one]
    have hsplit_a : ∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+9=n),
        (2*(q.1 : ℤ)+2)*(Nat.choose (q.2+2) 2 : ℤ) =
        (∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+9=n),
          2*(q.1 : ℤ)*(Nat.choose (q.2+2) 2 : ℤ)) +
        (∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+9=n),
          2*(Nat.choose (q.2+2) 2 : ℤ)):=by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro ⟨a,b⟩ _;ring
    have ha1 : ∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+9=n),
        2*(q.1 : ℤ)*(Nat.choose (q.2+2) 2 : ℤ) =
        PC n (2*(PX ^ 12*(G 3 1*G 2 2))):=by
      rw [sum_F2_shift n 9 1 0 (fun a b => 2*(a : ℤ)*(Nat.choose (b+2) 2 : ℤ))
        (fun a b h => by
          rcases h with h | h
          · interval_cases a;simp
          · omega)]
      simp only [add_zero,mul_zero,mul_one]
      have hm : 2*(PX ^ 12*(G 3 1*G 2 2))=(2 : ℤ) • (PX ^ 12*(G 3 1*G 2 2)):=by
        rw [zsmul_eq_mul];push_cast;ring
      rw [hm,map_zsmul,zsmul_eq_mul,coeff_X_pow_G2 12 3 1 2 2 n (by norm_num) (by norm_num),Finset.mul_sum]
      apply Finset.sum_congr rfl;intro ⟨a',b⟩ _;simp [Nat.choose_one_right];push_cast;ring
    have ha2 : ∑ q ∈ (R2 n).filter (fun q => 3*q.1+2*q.2+9=n),
        2*(Nat.choose (q.2+2) 2 : ℤ) =
        PC n (2*(PX ^ 9*(G 3 0*G 2 2))):=by
      have hm : 2*(PX ^ 9*(G 3 0*G 2 2))=(2 : ℤ) • (PX ^ 9*(G 3 0*G 2 2)):=by
        rw [zsmul_eq_mul];push_cast;ring
      rw [hm,map_zsmul,zsmul_eq_mul,coeff_X_pow_G2 9 3 0 2 2 n (by norm_num) (by norm_num),Finset.mul_sum]
      apply Finset.sum_congr rfl;intro ⟨a,b⟩ _;simp [Nat.choose_zero_right]
    have hps : PX ^ 5*(PX ^ 4*((2*(PX ^ 3*G 3 1)+2*G 3 0)*G 2 2)) =
        2*(PX ^ 12*(G 3 1*G 2 2))+2*(PX ^ 9*(G 3 0*G 2 2)):=by ring
    rw [hsplit_a,ha1,ha2,hps,map_add]
  have ht4 : ∑ p ∈ F2,(Nat.choose p.2 3 : ℤ) =
      PC n (PX ^ 5*(PX ^ 6*(G 3 0*G 2 3))):=by
    rw [sum_F2_shift n 5 0 3 (fun _ b => (Nat.choose b 3 : ℤ))
      (fun a b h => by
        rcases h with h | h
        · omega
        · rw [Nat.choose_eq_zero_of_lt h];simp)]
    simp only [add_zero,mul_zero,mul_one]
    have hm : PX ^ 5*(PX ^ 6*(G 3 0*G 2 3))=PX ^ 11*(G 3 0*G 2 3):=by ring
    rw [hm,coeff_X_pow_G2 11 3 0 2 3 n (by norm_num) (by norm_num)]
    apply Finset.sum_congr rfl;intro ⟨a,b'⟩ _;simp [Nat.choose_zero_right]
  have hsplit_sum : ∑ p ∈ F2,
      (4*(Nat.choose (p.1+2) 3 : ℤ) +
      ((Nat.choose (p.1+2) 2 : ℤ)+2*(Nat.choose (p.1+1) 2 : ℤ)+p.1)*p.2 +
      (2*(p.1 : ℤ)+2)*(Nat.choose p.2 2 : ℤ)+(Nat.choose p.2 3 : ℤ)) =
      (∑ p ∈ F2,(4*(Nat.choose (p.1+2) 3 : ℤ))) +
      (∑ p ∈ F2,(((Nat.choose (p.1+2) 2 : ℤ)+2*(Nat.choose (p.1+1) 2 : ℤ)+p.1)*p.2)) +
      (∑ p ∈ F2,((2*(p.1 : ℤ)+2)*(Nat.choose p.2 2 : ℤ))) +
      (∑ p ∈ F2,(Nat.choose p.2 3 : ℤ)):=by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have hps : PX ^ 5*(
      4*(PX ^ 3*(G 3 3*G 2 0)) +
      PX ^ 2*((G 3 2+PX ^ 3*(2*G 3 2+G 3 1))*G 2 1) +
      PX ^ 4*((2*(PX ^ 3*G 3 1)+2*G 3 0)*G 2 2) +
      PX ^ 6*(G 3 0*G 2 3)) =
      PX ^ 5*(4*(PX ^ 3*(G 3 3*G 2 0))) +
      PX ^ 5*(PX ^ 2*((G 3 2+PX ^ 3*(2*G 3 2+G 3 1))*G 2 1)) +
      PX ^ 5*(PX ^ 4*((2*(PX ^ 3*G 3 1)+2*G 3 0)*G 2 2)) +
      PX ^ 5*(PX ^ 6*(G 3 0*G 2 3)):=by ring
  rw [hps,map_add,map_add,map_add,hcard,hfib,hsplit_sum,ht1,ht2,ht3,ht4]
private lemma ncard_R7_lt_p2 (n : ℕ) :
    (({x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5 < x 0+x 1∧x 1 < x 4} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 11*(G 3 0*(G 3 1*G 2 1+(2*G 3 2 - G 3 1)*G 2 0))):=by
  let S2 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5 < x 0+x 1∧x 1 < x 4}
  let F3:=(R3 n).filter
    (fun p => 3*p.1+3*p.2.1+2*p.2.2+11=n)
  let F:=(F3×ˢ(rn n)×ˢ(rn n)).filter
    (fun q => q.2.1 < q.1.2.2+q.1.2.1+2∧q.2.2 < q.1.2.1+1)
  have hcard : (S2.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S2 F
      (fun q => vec6 (3+q.1.1+q.1.2.1) (4+q.1.1+q.1.2.1+q.1.2.2) (4+q.1.1+q.1.2.1+q.1.2.2)
        (1+q.2.1) (5+2*q.1.1+q.1.2.1+q.1.2.2) (1+q.2.2))
    · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨u1,w1,b1⟩,j31,j51⟩;rcases q2 with ⟨⟨u2,w2,b2⟩,j32,j52⟩
      have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h4:=congrFun heq 4
      have h3:=congrFun heq 3;have h5:=congrFun heq 5
      dsimp [vec6] at h0 h1' h4 h3 h5
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩
    · ext x;simp only [S2,S_R7,R7Cond,mo,mi,mc,
        F,F3,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,hx4,h34,_⟩,hsum⟩,hx3,hx5,hx34,hd33,hx14⟩
        obtain ⟨u,hu⟩ : ∃ u,x 1+1+u=x 4:=⟨x 4 - x 1 - 1,by omega⟩
        obtain ⟨w,hw⟩ : ∃ w,3+u+w=x 0:=⟨x 0 - u - 3,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,1+x 0+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨j3,hj3⟩ : ∃ j3,1+j3=x 3:=⟨x 3 - 1,by omega⟩
        obtain ⟨j5,hj5⟩ : ∃ j5,1+j5=x 5:=⟨x 5 - 1,by omega⟩
        refine ⟨((u,w,b),j3,j5),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨u,w,b⟩,j3,j5⟩,⟨⟨⟨⟨_,_,_⟩,hsum⟩,_,_⟩,hj3,hj5⟩,rfl⟩
        try dsimp only at hsum hj3 hj5 ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,Or.inl (by omega),
          fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
          by omega,by omega,by omega,by omega,by omega⟩
  have hfib : (F.card : ℤ)=∑ p ∈ F3,
      (((p.2.1 : ℤ)+1)*((p.2.2 : ℤ)+1)+2*(Nat.choose (p.2.1+2) 2 : ℤ) - ((p.2.1 : ℤ)+1)):=by
    have hsig : F.card=∑ p ∈ F3,(p.2.2+p.2.1+2)*(p.2.1+1):=by
      have hb : F.card=∑ p ∈ F3,(range (p.2.2+p.2.1+2)×ˢrange (p.2.1+1)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,(q.2.1,q.2.2)⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,j31,j51⟩;rcases q2 with ⟨p2,j32,j52⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          have hr:=eq_of_heq (Sigma.mk.inj heq).2
          simp only [Prod.mk.injEq] at hr;obtain ⟨rfl,rfl⟩:=hr;rfl
        · intro ⟨⟨u,w,b⟩,⟨j3,j5⟩⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
          refine ⟨((u,w,b),j3,j5),?_,rfl⟩
          simp only [F,F3,mf,mp,mr]
          exact ⟨⟨hq.1,by omega,by omega⟩,hq.2⟩
      rw [hb];apply Finset.sum_congr rfl;intro p _;rw [Finset.card_product,Finset.card_range,Finset.card_range]
    rw [hsig,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro ⟨u,w,b⟩ _
    have h2w : 2*(Nat.choose (w+2) 2 : ℤ)=((w : ℤ)+2)*((w : ℤ)+1):=by
      exact_mod_cast choose_two_mul (w+1)
    push_cast;linarith
  have hm : PX ^ 11*(G 3 0*(G 3 1*G 2 1+(2*G 3 2 - G 3 1)*G 2 0)) =
      PX ^ 11*(G 3 0*G 3 1*G 2 1) +
      (2 : ℤ) • (PX ^ 11*(G 3 0*G 3 2*G 2 0)) -
      PX ^ 11*(G 3 0*G 3 1*G 2 0):=by
    rw [zsmul_eq_mul];ring
  rw [hcard,hfib,hm,map_sub,map_add,map_zsmul,zsmul_eq_mul,
    coeff_X_pow_G3 11 3 0 3 1 2 1 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 11 3 0 3 2 2 0 n (by norm_num) (by norm_num) (by norm_num),
    coeff_X_pow_G3 11 3 0 3 1 2 0 n (by norm_num) (by norm_num) (by norm_num),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro ⟨u,w,b⟩ _
  simp only [Nat.choose_zero_right,Nat.choose_one_right];push_cast;ring
private lemma ncard_R7_3_lt (n : ℕ) :
    (({x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n U_R7_lt:=by
  let Slt : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4}
  let S0 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5=x 0+x 1}
  let S1 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5 < x 0+x 1∧x 4 ≤ x 1}
  let S2 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4∧x 4+x 5 < x 0+x 1∧x 1 < x 4}
  have hfin : Slt.Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf0 : S0.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hf1 : S1.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hf2 : S2.Finite:=hfin.subset (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hu : Slt=S0 ∪ (S1 ∪ S2):=by
    ext x;simp only [Slt,S0,S1,S2,Set.mem_union,mo]
    constructor
    · rintro ⟨hr7,hx3,hx5,hx34⟩
      have hd3:=hr7.1.2.2.2.2.2.1
      by_cases hd33 : x 4+x 5=x 0+x 1
      · exact Or.inl ⟨hr7,hx3,hx5,hx34,hd33⟩
      · have hd33lt : x 4+x 5 < x 0+x 1:=by omega
        by_cases hx41 : x 4 ≤ x 1
        · exact Or.inr (Or.inl ⟨hr7,hx3,hx5,hx34,hd33lt,hx41⟩)
        · exact Or.inr (Or.inr ⟨hr7,hx3,hx5,hx34,hd33lt,by omega⟩)
    · rintro (h | h | h) <;> exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hd0 : Disjoint S0 (S1 ∪ S2):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [S0,S1,S2,mo] at hx hy <;> omega
  have hd1 : Disjoint S1 S2:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [S1,S2,mo] at hx hy;omega
  have hsplit : (Slt.ncard : ℤ)=(S0.ncard : ℤ)+(S1.ncard : ℤ)+(S2.ncard : ℤ):=by
    rw [hu,su hd0 hf0 (hf1.union hf2),su hd1 hf1 hf2];omega
  have hps : U_R7_lt =
      PX ^ 5*((G 3 1*G 2 0+G 3 0*G 2 1 - G 3 0*G 2 0) +
        (PX ^ 3*(G 3 1*G 2 0)+PX ^ 2*(G 3 0*G 2 1))*G 2 0) +
      PX ^ 5*(
        4*(PX ^ 3*(G 3 3*G 2 0)) +
        PX ^ 2*((G 3 2+PX ^ 3*(2*G 3 2+G 3 1))*G 2 1) +
        PX ^ 4*((2*(PX ^ 3*G 3 1)+2*G 3 0)*G 2 2) +
        PX ^ 6*(G 3 0*G 2 3)) +
      PX ^ 11*(G 3 0*(G 3 1*G 2 1+(2*G 3 2 - G 3 1)*G 2 0)):=by
    rw [U_R7_lt];ring
  rw [hps,map_add,map_add,hsplit,ncard_R7_lt_0 n,ncard_R7_lt_p1 n,ncard_R7_lt_p2 n]
private lemma ncard_R7 (n : ℕ) : ((S_R7 n).ncard : ℤ)=PC n U_R7:=by
  let S1 : Set (Fin 6→ℕ):={x ∈ S_R7 n | x 3=0}
  let S2 : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧x 5=0}
  let Seq : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3=x 4}
  let Slt : Set (Fin 6→ℕ):={x ∈ S_R7 n | 0 < x 3∧0 < x 5∧x 3 < x 4}
  have hfin : (S_R7 n).Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_⟩,hs⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf1 : S1.Finite:=hfin.subset (fun _ h => h.1)
  have hf2 : S2.Finite:=hfin.subset (fun _ h => h.1)
  have hfeq : Seq.Finite:=hfin.subset (fun _ h => h.1)
  have hflt : Slt.Finite:=hfin.subset (fun _ h => h.1)
  have hu : S_R7 n=S1 ∪ (S2 ∪ (Seq ∪ Slt)):=by
    ext x;simp only [S1,S2,Seq,Slt,Set.mem_union,mo]
    constructor
    · intro hx
      have h34:=hx.1.2.2.2.2.2.2.2.1
      by_cases h3z : x 3=0
      · exact Or.inl ⟨hx,h3z⟩
      · have hx3 : 0 < x 3:=by omega
        by_cases h5z : x 5=0
        · exact Or.inr (Or.inl ⟨hx,hx3,h5z⟩)
        · have hx5 : 0 < x 5:=by omega
          rcases h34 with h3lt4 | ⟨h3eq4,_⟩
          · exact Or.inr (Or.inr (Or.inr ⟨hx,hx3,hx5,h3lt4⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hx,hx3,hx5,h3eq4⟩))
    · rintro (h | h | h | h) <;> exact h.1
  have hd1 : Disjoint S1 (S2 ∪ (Seq ∪ Slt)):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy) <;> simp only [S1,S2,Seq,Slt,mo] at hx hy <;> omega
  have hd2 : Disjoint S2 (Seq ∪ Slt):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> simp only [S2,Seq,Slt,mo] at hx hy <;> omega
  have hd3 : Disjoint Seq Slt:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [Seq,Slt,mo] at hx hy;omega
  have hsplit : ((S_R7 n).ncard : ℤ)=(S1.ncard : ℤ)+(S2.ncard : ℤ)+(Seq.ncard : ℤ)+(Slt.ncard : ℤ):=by
    rw [hu,su hd1 hf1 (hf2.union (hfeq.union hflt)),
      su hd2 hf2 (hfeq.union hflt),
      su hd3 hfeq hflt];omega
  rw [U_R7,map_add,map_add,map_add,hsplit,ncard_R7_1 n,ncard_R7_2 n,ncard_R7_3_eq n,ncard_R7_3_lt n]
private def U_R8 : PowerSeries ℤ :=
  3*(PX ^ 6*(G 3 0*G 2 0*G 1 0)) +
  PX ^ 6*(G 3 0*G 2 1*G 1 0) +
  PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+(2*G 2 2+G 2 1+G 2 0)*G 1 0)) -
  PX ^ 7*(G 4 0*G 2 0*G 1 0) +
  PX ^ 6*(G 3 0*G 3 0*G 2 0*G 1 1) +
  (PX ^ 9+PX ^ 12*G 4 0)*(G 3 1*G 2 0*G 1 0) +
  PX ^ 6*((PX ^ 3*(G 3 2*G 2 0)+G 3 1*G 2 1+PX ^ 2*(G 3 0*G 2 2))*G 1 0) -
  PX ^ 15*(G 4 0*G 3 2*G 2 0) +
  PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+G 2 2*G 1 0)+PX ^ 3*(G 3 1*(G 2 1+G 2 0)*G 1 0))
private lemma ncard_R8_C1 (n : ℕ) :
    (({x ∈ S_R8 n | x 3=0} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*(G 3 0*G 2 0*G 1 0)):=by
  let S:={x ∈ S_R8 n | x 3=0}
  let F:=(R3 n).filter
    (fun p => 3*p.1+2*p.2.1+1*p.2.2+6=n)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun p => vec6 (1+p.1) (2+p.1+p.2.1) (3+p.1+p.2.1+p.2.2) 0 (2+p.1+p.2.1) (1+p.1))
    · intro p1 _ p2 _ heq;rcases p1 with ⟨a1,b1,c1⟩;rcases p2 with ⟨a2,b2,c2⟩
      have h0:=congrFun heq 0;have h1:=congrFun heq 1;have h2:=congrFun heq 2
      dsimp [vec6] at h0 h1 h2
      simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,F,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,h3z,_⟩,hsum⟩,hx3⟩
        obtain ⟨hx41,hx50⟩:=h3z hx3
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨c,hc⟩ : ∃ c,3+a+b+c=x 2:=⟨x 2 - x 1 - 1,by omega⟩
        refine ⟨(a,b,c),⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨a,b,c⟩,⟨⟨_,_,_⟩,hsum⟩,rfl⟩
        try dsimp only at hsum ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => ⟨trivial,trivial⟩,fun _ => by omega,fun _ => by omega,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          Or.inl trivial⟩,by omega⟩,trivial⟩
  rw [hcard,coeff_X_pow_G3 6 3 0 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num),
    Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
private lemma ncard_R8_C2b (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧x 4=0∧x 5=x 0} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*(G 3 0*G 2 0*G 1 0)):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧x 4=0∧x 5=x 0}
  let F:=(R3 n).filter
    (fun p => 3*p.1+2*p.2.1+1*p.2.2+6=n)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun p => vec6 (1+p.1) (2+p.1+p.2.1) (3+p.1+p.2.1+p.2.2) (3+p.1+p.2.1+p.2.2) 0 (1+p.1))
    · intro p1 _ p2 _ heq;rcases p1 with ⟨a1,b1,c1⟩;rcases p2 with ⟨a2,b2,c2⟩
      have h0:=congrFun heq 0;have h1:=congrFun heq 1;have h2:=congrFun heq 2
      dsimp [vec6] at h0 h1 h2
      simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,F,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_,h4z,_⟩,hsum⟩,hx3,hx4,hx50⟩
        obtain ⟨_,_,_,_,h32⟩:=h4z hx4
        have hx3eq : x 3=x 2:=h32 hx50
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨c,hc⟩ : ∃ c,3+a+b+c=x 2:=⟨x 2 - x 1 - 1,by omega⟩
        refine ⟨(a,b,c),⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨a,b,c⟩,⟨⟨_,_,_⟩,hsum⟩,rfl⟩
        try dsimp only at hsum ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,fun _ => ⟨by omega,by omega,by omega,by omega,fun _ => trivial⟩,
          fun _ => by omega,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,Or.inr (Or.inl trivial)⟩,by omega⟩,by omega,trivial,trivial⟩
  rw [hcard,coeff_X_pow_G3 6 3 0 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num),
    Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
private lemma ncard_R8_C4_123 (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
        x 3+x 4=x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5=x 0+x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*(G 3 0*G 2 0*G 1 0)):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4=x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5=x 0+x 1}
  let F:=(R3 n).filter
    (fun p => 3*p.1+2*p.2.1+1*p.2.2+6=n)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun p => vec6 (1+p.1) (2+p.1+p.2.1) (3+p.1+p.2.1+p.2.2)
        (3+p.1+p.2.1+p.2.2) (2+p.1+p.2.1) (1+p.1))
    · intro p1 _ p2 _ heq;rcases p1 with ⟨a1,b1,c1⟩;rcases p2 with ⟨a2,b2,c2⟩
      have h0:=congrFun heq 0;have h1:=congrFun heq 1;have h2:=congrFun heq 2
      dsimp [vec6] at h0 h1 h2
      simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,F,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,_⟩,hsum⟩,hx3,hx4,hx5,hd1,hd2,hd3⟩
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨c,hc⟩ : ∃ c,3+a+b+c=x 2:=⟨x 2 - x 1 - 1,by omega⟩
        refine ⟨(a,b,c),⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨a,b,c⟩,⟨⟨_,_,_⟩,hsum⟩,rfl⟩
        try dsimp only at hsum ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,fun _ => by omega,fun _ => by omega,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩,by omega⟩,
          by omega,by omega,by omega,by omega,by omega,by omega⟩
  rw [hcard,coeff_X_pow_G3 6 3 0 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num),
    Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
private lemma ncard_R8_C4_23 (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
        x 3+x 4 < x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5=x 0+x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*(G 3 0*G 2 1*G 1 0)):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4 < x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5=x 0+x 1}
  let F3:=(R3 n).filter
    (fun p => 3*p.1+2*p.2.1+1*p.2.2+6=n)
  let F:=(F3×ˢ(rn n)).filter (fun q => q.2 < q.1.2.1+1)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2.1) (3+q.1.1+q.1.2.1+q.1.2.2)
        (2+q.1.1+q.1.2.1+q.1.2.2 - q.2) (2+q.1.1+q.1.2.1 - 1 - q.2) (1+q.1.1+1+q.2))
    · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,b1,c1⟩,u1⟩;rcases q2 with ⟨⟨a2,b2,c2⟩,u2⟩
      have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h2:=congrFun heq 2;have h5:=congrFun heq 5
      dsimp [vec6] at h0 h1' h2 h5
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,
        F,F3,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,_,_,_,_,_,_,_,h22,h33,_⟩,hsum⟩,hx3,hx4,hx5,hd1,hd2,hd3⟩
        have hx05 : x 0 ≤ x 5:=(h22 hd2).2
        have hx04 : x 0 ≤ x 4:=(h33 hd3).1
        have hx5gt : x 0 < x 5:=by omega
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨c,hc⟩ : ∃ c,3+a+b+c=x 2:=⟨x 2 - x 1 - 1,by omega⟩
        obtain ⟨u,hu⟩ : ∃ u,x 0+1+u=x 5:=⟨x 5 - x 0 - 1,by omega⟩
        refine ⟨((a,b,c),u),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,b,c⟩,u⟩,⟨⟨⟨⟨_,_,_⟩,hsum⟩,_⟩,hu⟩,rfl⟩
        try dsimp only at hsum hu ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,fun _ => by omega,fun _ => by omega,
          fun _ => by omega,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩,by omega⟩,
          by omega,by omega,by omega,by omega,by omega,by omega⟩
  have hfib : (F.card : ℤ)=∑ p ∈ F3,((p.2.1 : ℤ)+1):=by
    have hsig : F.card=∑ p ∈ F3,(range (p.2.1+1)).card:=by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
      · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
      · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,u1⟩;rcases q2 with ⟨p2,u2⟩
        have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
        exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
      · intro ⟨⟨a,b,c⟩,u⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
        refine ⟨((a,b,c),u),?_,rfl⟩;simp only [F,F3,mf,mp,mr]
        exact ⟨⟨hq.1,by omega⟩,hq.2⟩
    have hnat : F.card=∑ p ∈ F3,(p.2.1+1):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
    rw [hnat,Nat.cast_sum];push_cast;rfl
  rw [hcard,hfib,coeff_X_pow_G3 6 3 0 2 1 1 0 n (by norm_num) (by norm_num) (by norm_num)]
  apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _;simp [Nat.choose_zero_right,Nat.choose_one_right]
private lemma ncard_R8_C2a (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧x 4=0∧x 0 < x 5} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*(G 3 0*G 3 0*G 2 0*G 1 1)):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧x 4=0∧x 0 < x 5}
  let F4:=(R4 n).filter
    (fun p => 3*p.1+3*p.2.1+2*p.2.2.1+1*p.2.2.2+6=n)
  let F:=(F4×ˢ(rn n)).filter (fun q => q.2 < q.1.2.2.2+1)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2.1+q.1.2.2.1)
        (3+q.1.1+2*q.1.2.1+q.1.2.2.1+q.1.2.2.2)
        (2+q.1.1+q.1.2.1+q.1.2.2.1+q.2) 0 (2+q.1.1+q.1.2.1))
    · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,u1,v1,c1⟩,w1⟩;rcases q2 with ⟨⟨a2,u2,v2,c2⟩,w2⟩
      have h0:=congrFun heq 0;have h5:=congrFun heq 5;have h1':=congrFun heq 1
      have h2:=congrFun heq 2;have h3:=congrFun heq 3
      dsimp [vec6] at h0 h5 h1' h2 h3
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,
        F,F4,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_,h4z,_⟩,hsum⟩,hx3,hx4,hx05⟩
        obtain ⟨hx13,hx32,_,hx51,_⟩:=h4z hx4
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨u,hu⟩ : ∃ u,2+a+u=x 5:=⟨x 5 - x 0 - 1,by omega⟩
        obtain ⟨v,hv⟩ : ∃ v,x 5+v=x 1:=⟨x 1 - x 5,by omega⟩
        obtain ⟨w,hw⟩ : ∃ w,x 1+w=x 3:=⟨x 3 - x 1,by omega⟩
        obtain ⟨s,hs⟩ : ∃ s,x 3+x 5+s=x 0+x 2:=⟨x 0+x 2 - x 3 - x 5,by omega⟩
        refine ⟨((a,u,v,w+s),w),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega,
          by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,u,v,c'⟩,w⟩,⟨⟨⟨⟨_,_,_,_⟩,hsum⟩,_⟩,hw⟩,rfl⟩
        try dsimp only at hsum hw ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,fun _ => ⟨by omega,by omega,by omega,by omega,fun _ => by omega⟩,
          fun _ => by omega,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          fun _ => ⟨by omega,by omega⟩,Or.inr (Or.inl trivial)⟩,by omega⟩,by omega,trivial,by omega⟩
  have hfib : (F.card : ℤ)=∑ p ∈ F4,((p.2.2.2 : ℤ)+1):=by
    have hsig : F.card=∑ p ∈ F4,(range (p.2.2.2+1)).card:=by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
      · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
      · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,w1⟩;rcases q2 with ⟨p2,w2⟩
        have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
        exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
      · intro ⟨⟨a,u,v,c'⟩,w⟩ hq;simp only [F4,mem_sigma,mf,mp,mr] at hq
        refine ⟨((a,u,v,c'),w),?_,rfl⟩;simp only [F,F4,mf,mp,mr]
        exact ⟨⟨hq.1,by omega⟩,hq.2⟩
    have hnat : F.card=∑ p ∈ F4,(p.2.2.2+1):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
    rw [hnat,Nat.cast_sum];push_cast;rfl
  rw [hcard,hfib,coeff_X_pow_G4 6 3 0 3 0 2 0 1 1 n (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  apply Finset.sum_congr rfl;intro ⟨a,u,v,c'⟩ _;simp [Nat.choose_zero_right,Nat.choose_one_right]
private lemma ncard_R8_C3 (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧0 < x 4∧x 5=0} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+(2*G 2 2+G 2 1+G 2 0)*G 1 0)) -
        PX ^ 7*(G 4 0*G 2 0*G 1 0)):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧x 5=0}
  let F3:=(R3 n).filter
    (fun p => 3*p.1+2*p.2.1+1*p.2.2+6=n)
  let Fpos:=(F3×ˢ(rn n)×ˢ(rn n)).filter
    (fun q => q.2.1 < q.1.2.1+q.1.2.2+3∧q.2.2 < q.1.2.1+2)
  let Fgood:=Fpos.filter (fun q => ¬(q.2.1=0∧q.2.2=q.1.2.1+1∧q.1.1 < q.1.2.2))
  let Fbad:=Fpos.filter (fun q => q.2.1=0∧q.2.2=q.1.2.1+1∧q.1.1 < q.1.2.2)
  have hcard : (S.ncard : ℤ)=(Fgood.card : ℤ):=by
    apply set_ncard_eq_card_image S Fgood
      (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2.1) (3+q.1.1+q.1.2.1+q.1.2.2)
        (1+q.1.1+q.2.1) (1+q.1.1+q.2.2) 0)
    · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,b1,c1⟩,j31,j41⟩;rcases q2 with ⟨⟨a2,b2,c2⟩,j32,j42⟩
      have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h2:=congrFun heq 2
      have h3:=congrFun heq 3;have h4:=congrFun heq 4
      dsimp [vec6] at h0 h1' h2 h3 h4
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,
        Fgood,Fpos,F3,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,hd1,hd2,hd3,_,_,h5z,_⟩,hsum⟩,hx3,hx4,hx5⟩
        obtain ⟨hx03,hx32,hx04,hx41,hnot⟩:=h5z hx5
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨c,hc⟩ : ∃ c,3+a+b+c=x 2:=⟨x 2 - x 1 - 1,by omega⟩
        obtain ⟨j3,hj3⟩ : ∃ j3,x 0+j3=x 3:=⟨x 3 - x 0,by omega⟩
        obtain ⟨j4,hj4⟩ : ∃ j4,x 0+j4=x 4:=⟨x 4 - x 0,by omega⟩
        have hbad : ¬(j3=0∧j4=b+1∧a < c):=by
          rintro ⟨rfl,rfl,hac⟩
          have h2le : x 2 ≤ x 0+x 1:=hnot (by omega) (by omega)
          omega
        refine ⟨((a,b,c),j3,j4),⟨⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;exact hbad⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,b,c⟩,j3,j4⟩,⟨⟨⟨⟨⟨_,_,_⟩,hsum⟩,_,_⟩,hj3,hj4⟩,hgood⟩,rfl⟩
        try dsimp only at hsum hj3 hj4 hgood ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,fun _ => by omega,
          fun _ => ⟨by omega,by omega,by omega,by omega,fun h1 h2 => by omega⟩,
          fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,
          Or.inr (Or.inr (Or.inl trivial))⟩,by omega⟩,by omega,by omega,trivial⟩
  have hpart : (Fgood.card : ℤ)+(Fbad.card : ℤ)=(Fpos.card : ℤ):=by
    have hnat : Fgood.card+Fbad.card=Fpos.card:=by
      have hbad_eq : Fbad=Fpos.filter (fun q => ¬(¬(q.2.1=0∧q.2.2=q.1.2.1+1∧q.1.1 < q.1.2.2))):=by
        ext q;simp [Fbad]
      rw [hbad_eq];exact Finset.card_filter_add_card_filter_not _
    exact_mod_cast hnat
  have hpos : (Fpos.card : ℤ) =
      PC n (PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+(2*G 2 2+G 2 1+G 2 0)*G 1 0))):=by
    have hsig : Fpos.card=∑ p ∈ F3,(p.2.1+p.2.2+3)*(p.2.1+2):=by
      have hb : Fpos.card=∑ p ∈ F3,(range (p.2.1+p.2.2+3)×ˢrange (p.2.1+2)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,(q.2.1,q.2.2)⟩)
        · intro q hq;simp only [Fpos,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,j31,j41⟩;rcases q2 with ⟨p2,j32,j42⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          have hr:=eq_of_heq (Sigma.mk.inj heq).2
          simp only [Prod.mk.injEq] at hr;obtain ⟨rfl,rfl⟩:=hr;rfl
        · intro ⟨⟨a,b,c⟩,⟨j3,j4⟩⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
          refine ⟨((a,b,c),j3,j4),?_,rfl⟩;simp only [Fpos,F3,mf,mp,mr]
          exact ⟨⟨hq.1,by omega,by omega⟩,hq.2⟩
      rw [hb];apply Finset.sum_congr rfl;intro p _;rw [Finset.card_product,Finset.card_range,Finset.card_range]
    have hsum_eq : (Fpos.card : ℤ)=∑ p ∈ F3,
        (((p.2.1 : ℤ)+1)*((p.2.2 : ℤ)+1)+((p.2.2 : ℤ)+1) +
        2*(Nat.choose (p.2.1+2) 2 : ℤ)+((p.2.1 : ℤ)+1)+1):=by
      rw [hsig,Nat.cast_sum]
      apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _
      have h2b : 2*(Nat.choose (b+2) 2 : ℤ)=((b : ℤ)+2)*((b : ℤ)+1):=by
        exact_mod_cast choose_two_mul (b+1)
      push_cast;linarith
    have hm : PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+(2*G 2 2+G 2 1+G 2 0)*G 1 0)) =
        PX ^ 6*(G 3 0*G 2 1*G 1 1) +
        PX ^ 6*(G 3 0*G 2 0*G 1 1) +
        (2 : ℤ) • (PX ^ 6*(G 3 0*G 2 2*G 1 0)) +
        PX ^ 6*(G 3 0*G 2 1*G 1 0) +
        PX ^ 6*(G 3 0*G 2 0*G 1 0):=by
      rw [zsmul_eq_mul];ring
    rw [hsum_eq,hm,map_add,map_add,map_add,map_add,map_zsmul,zsmul_eq_mul,
      coeff_X_pow_G3 6 3 0 2 1 1 1 n (by norm_num) (by norm_num) (by norm_num),
      coeff_X_pow_G3 6 3 0 2 0 1 1 n (by norm_num) (by norm_num) (by norm_num),
      coeff_X_pow_G3 6 3 0 2 2 1 0 n (by norm_num) (by norm_num) (by norm_num),
      coeff_X_pow_G3 6 3 0 2 1 1 0 n (by norm_num) (by norm_num) (by norm_num),
      coeff_X_pow_G3 6 3 0 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num),
      Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _
    simp only [Nat.choose_zero_right,Nat.choose_one_right];push_cast;ring
  have hbad : (Fbad.card : ℤ)=PC n (PX ^ 7*(G 4 0*G 2 0*G 1 0)):=by
    let F3b:=(R3 n).filter
      (fun p => 4*p.1+2*p.2.1+1*p.2.2+7=n)
    have hbij : Fbad.card=F3b.card:=by
      apply Finset.card_bij (fun q _ => (q.1.1,q.1.2.1,q.1.2.2 - q.1.1 - 1))
      · intro q hq;simp only [Fbad,Fpos,F3,mf,mp,mr] at hq
        simp only [F3b,mf,mp,mr]
        exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
      · intro q1 h1 q2 h2 heq;simp only [Fbad,Fpos,F3,mf,mp,mr] at h1 h2
        rcases q1 with ⟨⟨a1,b1,c1⟩,j31,j41⟩;rcases q2 with ⟨⟨a2,b2,c2⟩,j32,j42⟩
        simp only [Prod.mk.injEq] at h1 h2 heq ⊢
        exact ⟨⟨heq.1,heq.2.1,by omega⟩,by omega,by omega⟩
      · intro ⟨a,b,c'⟩ hq;simp only [F3b,mf,mp,mr] at hq
        refine ⟨((a,b,a+1+c'),0,b+1),?_,?_⟩
        · simp only [Fbad,Fpos,F3,mf,mp,mr]
          refine ⟨⟨⟨⟨⟨by omega,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,by omega,by omega⟩,?_,?_,by omega⟩ <;> simp
        · simp only [Prod.mk.injEq];refine ⟨?_,?_,?_⟩ <;> first | exact rfl | exact trivial | omega
    rw [hbij,coeff_X_pow_G3 7 4 0 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num),
      Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro p _;simp [Nat.choose_zero_right]
  rw [map_sub,← hpos,← hbad,hcard];linarith
private lemma ncard_R8_C4_1 (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
        x 3+x 4=x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5 < x 0+x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n ((PX ^ 9+PX ^ 12*G 4 0)*(G 3 1*G 2 0*G 1 0)):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4=x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5 < x 0+x 1}
  let Sa : Set (Fin 6→ℕ):={x ∈ S | x 4=x 1}
  let Sb : Set (Fin 6→ℕ):={x ∈ S | x 1 < x 4}
  have hfin : S.Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨⟨hx0,hx01,hx12,_⟩,hs⟩,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hfa : Sa.Finite:=hfin.subset (fun _ h => h.1)
  have hfb : Sb.Finite:=hfin.subset (fun _ h => h.1)
  have hu : S=Sa ∪ Sb:=by
    ext x;simp only [S,Sa,Sb,Set.mem_union,mo]
    constructor
    · rintro ⟨hr8,hx3,hx4,hx5,hd1,hd2,hd3⟩
      have hx14 : x 1 ≤ x 4:=(hr8.1.2.2.2.2.2.2.2.2.2.1 hd1).2
      by_cases h41 : x 4=x 1
      · exact Or.inl ⟨⟨hr8,hx3,hx4,hx5,hd1,hd2,hd3⟩,h41⟩
      · exact Or.inr ⟨⟨hr8,hx3,hx4,hx5,hd1,hd2,hd3⟩,by omega⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint Sa Sb:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [Sa,Sb,mo] at hx hy;omega
  have hsplit : (S.ncard : ℤ)=(Sa.ncard : ℤ)+(Sb.ncard : ℤ):=by
    rw [hu,su hdisj hfa hfb];omega
  have hca : (Sa.ncard : ℤ)=PC n (PX ^ 9*(G 3 1*G 2 0*G 1 0)):=by
    let F3:=(R3 n).filter
      (fun p => 3*p.1+2*p.2.1+1*p.2.2+9=n)
    let F:=(F3×ˢ(rn n)).filter (fun q => q.2 < q.1.1+1)
    have hcard : (Sa.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image Sa F
        (fun q => vec6 (2+q.1.1) (3+q.1.1+q.1.2.1) (4+q.1.1+q.1.2.1+q.1.2.2)
          (4+q.1.1+q.1.2.1+q.1.2.2) (3+q.1.1+q.1.2.1) (1+q.2))
      · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨s1,b1,k1⟩,p1⟩;rcases q2 with ⟨⟨s2,b2,k2⟩,p2⟩
        have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h2:=congrFun heq 2;have h5:=congrFun heq 5
        dsimp [vec6] at h0 h1' h2 h5
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
      · ext x;simp only [Sa,S,S_R8,R8Cond,mo,mi,mc,
          F,F3,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨⟨hx0,hx01,hx12,_⟩,hsum⟩,hx3,hx4,hx5,hd1,hd2,hd3⟩,hx41⟩
          obtain ⟨p,hp⟩ : ∃ p,1+p=x 5:=⟨x 5 - 1,by omega⟩
          obtain ⟨m,hm⟩ : ∃ m,x 5+1+m=x 0:=⟨x 0 - x 5 - 1,by omega⟩
          obtain ⟨b,hb⟩ : ∃ b,1+x 0+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
          obtain ⟨k,hk⟩ : ∃ k,1+x 1+k=x 2:=⟨x 2 - x 1 - 1,by omega⟩
          refine ⟨((p+m,b,k),p),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
            by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨s,b,k⟩,p⟩,⟨⟨⟨⟨_,_,_⟩,hsum⟩,_⟩,hp⟩,rfl⟩
          try dsimp only at hsum hp ⊢
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
            fun _ => by omega,fun _ => by omega,fun _ => by omega,
            fun _ => ⟨by omega,by omega⟩,fun _ => by omega,fun _ => by omega,
            Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩,by omega⟩,
            by omega,by omega,by omega,by omega,by omega,by omega⟩,trivial⟩
    have hfib : (F.card : ℤ)=∑ q ∈ F3,((q.1 : ℤ)+1):=by
      have hsig : F.card=∑ q ∈ F3,(range (q.1+1)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,j1⟩;rcases q2 with ⟨p2,j2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
        · intro ⟨⟨s,b,k⟩,p⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
          refine ⟨((s,b,k),p),?_,rfl⟩;simp only [F,F3,mf,mp,mr]
          exact ⟨⟨hq.1,by omega⟩,hq.2⟩
      have hnat : F.card=∑ q ∈ F3,(q.1+1):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
      rw [hnat,Nat.cast_sum];push_cast;rfl
    rw [hcard,hfib,coeff_X_pow_G3 9 3 1 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num)]
    apply Finset.sum_congr rfl;intro ⟨s,b,k⟩ _;simp [Nat.choose_zero_right,Nat.choose_one_right]
  have hcb : (Sb.ncard : ℤ)=PC n (PX ^ 12*(G 4 0*G 3 1*G 2 0*G 1 0)):=by
    let F4:=(R4 n).filter
      (fun p => 4*p.1+3*p.2.1+2*p.2.2.1+1*p.2.2.2+12=n)
    let F:=(F4×ˢ(rn n)).filter (fun q => q.2 < q.1.2.1+1)
    have hcard : (Sb.ncard : ℤ)=(F.card : ℤ):=by
      apply set_ncard_eq_card_image Sb F
        (fun q => vec6 (3+q.1.1+q.1.2.1) (4+q.1.1+q.1.2.1+q.1.2.2.1)
          (5+2*q.1.1+q.1.2.1+q.1.2.2.1+q.1.2.2.2)
          (4+q.1.1+q.1.2.1+q.1.2.2.1+q.1.2.2.2)
          (5+2*q.1.1+q.1.2.1+q.1.2.2.1) (1+q.2))
      · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨u1,s1,b1,k1⟩,p1⟩;rcases q2 with ⟨⟨u2,s2,b2,k2⟩,p2⟩
        have h4:=congrFun heq 4;have h1':=congrFun heq 1;have h0:=congrFun heq 0
        have h2:=congrFun heq 2;have h5:=congrFun heq 5
        dsimp [vec6] at h4 h1' h0 h2 h5
        simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩
      · ext x;simp only [Sb,S,S_R8,R8Cond,mo,mi,mc,
          F,F4,mf,mp,mr]
        constructor
        · rintro ⟨⟨⟨⟨hx0,hx01,hx12,_,_,_,_,_,_,h11,_⟩,hsum⟩,hx3,hx4,hx5,hd1,hd2,hd3⟩,hx14⟩
          have hx13 : x 1 ≤ x 3:=(h11 hd1).1
          obtain ⟨up,hup⟩ : ∃ up,x 1+1+up=x 4:=⟨x 4 - x 1 - 1,by omega⟩
          obtain ⟨p,hp⟩ : ∃ p,1+p=x 5:=⟨x 5 - 1,by omega⟩
          obtain ⟨m,hm⟩ : ∃ m,x 5+1+m=x 0 - 1 - up:=⟨x 0+x 1 - x 4 - x 5 - 1,by omega⟩
          obtain ⟨b,hb⟩ : ∃ b,1+x 0+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
          obtain ⟨k,hk⟩ : ∃ k,x 4+k=x 2:=⟨x 2 - x 4,by omega⟩
          refine ⟨((up,p+m,b,k),p),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega,
            by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
          funext i;fin_cases i <;> dsimp [vec6] <;> omega
        · rintro ⟨⟨⟨up,s,b,k⟩,p⟩,⟨⟨⟨⟨_,_,_,_⟩,hsum⟩,_⟩,hp⟩,rfl⟩
          try dsimp only at hsum hp ⊢
          simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
          refine ⟨⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
            fun _ => by omega,fun _ => by omega,fun _ => by omega,
            fun _ => ⟨by omega,by omega⟩,fun _ => by omega,fun _ => by omega,
            Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩,by omega⟩,
            by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩
    have hfib : (F.card : ℤ)=∑ q ∈ F4,((q.2.1 : ℤ)+1):=by
      have hsig : F.card=∑ q ∈ F4,(range (q.2.1+1)).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,q.2⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,j1⟩;rcases q2 with ⟨p2,j2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj heq).2)
        · intro ⟨⟨up,s,b,k⟩,p⟩ hq;simp only [F4,mem_sigma,mf,mp,mr] at hq
          refine ⟨((up,s,b,k),p),?_,rfl⟩;simp only [F,F4,mf,mp,mr]
          exact ⟨⟨hq.1,by omega⟩,hq.2⟩
      have hnat : F.card=∑ q ∈ F4,(q.2.1+1):=by rw [hsig];apply Finset.sum_congr rfl;intro p _;simp
      rw [hnat,Nat.cast_sum];push_cast;rfl
    rw [hcard,hfib,coeff_X_pow_G4 12 4 0 3 1 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    apply Finset.sum_congr rfl;intro ⟨up,s,b,k⟩ _;simp [Nat.choose_zero_right,Nat.choose_one_right]
  have hps : (PX ^ 9+PX ^ 12*G 4 0)*(G 3 1*G 2 0*G 1 0) =
      PX ^ 9*(G 3 1*G 2 0*G 1 0)+PX ^ 12*(G 4 0*G 3 1*G 2 0*G 1 0):=by ring
  rw [hps,map_add,hsplit,hca,hcb]
private lemma sum_tri_range_R8 (m : ℕ) :
    ∑ w ∈ range (m+1),(m+1 - w)=Nat.choose (m+2) 2:=by
  have hn : ∑ w ∈ range (m+1),(m+1 - w)=∑ k ∈ range (m+1),(k+1):=by
    rw [← Finset.sum_range_reflect (fun k => k+1) (m+1)]
    apply Finset.sum_congr rfl;intro w hw;rw [mr] at hw;omega
  rw [hn]
  have hch : ∑ k ∈ range (m+1),(k+1)=∑ k ∈ range (m+1),Nat.choose (k+1) 1:=by
    apply Finset.sum_congr rfl;intro k _;simp [Nat.choose_one_right]
  rw [hch,sum_range_choose_add (m+1) 1]
private lemma ncard_R8_C4_2 (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
        x 3+x 4 < x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5 < x 0+x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*((PX ^ 3*(G 3 2*G 2 0)+G 3 1*G 2 1 +
        PX ^ 2*(G 3 0*G 2 2))*G 1 0) - PX ^ 15*(G 4 0*G 3 2*G 2 0)):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4 < x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5 < x 0+x 1}
  let F3:=(R3 n).filter
    (fun p => 3*p.1+2*p.2.1+1*p.2.2+6=n)
  let Fpos:=(F3×ˢ(rn n)×ˢ(rn n)).filter
    (fun q => q.2.1 ≤ q.1.1+q.1.2.1∧q.2.2 < q.1.1+q.1.2.1+1 - q.2.1)
  let Fgood:=Fpos.filter (fun q => q.2.1 ≤ q.1.2.1+q.1.2.2+2)
  let Fbad:=Fpos.filter (fun q => ¬(q.2.1 ≤ q.1.2.1+q.1.2.2+2))
  have hcard : (S.ncard : ℤ)=(Fgood.card : ℤ):=by
    apply set_ncard_eq_card_image S Fgood
      (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2.1) (3+q.1.1+q.1.2.1+q.1.2.2)
        (3+q.1.1+q.1.2.1+q.1.2.2 - q.2.1) (1+q.2.2) (1+q.1.1+q.2.1))
    · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,b1,c1⟩,w1,j41⟩;rcases q2 with ⟨⟨a2,b2,c2⟩,w2,j42⟩
      have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h2:=congrFun heq 2
      have h5:=congrFun heq 5;have h4:=congrFun heq 4
      dsimp [vec6] at h0 h1' h2 h5 h4
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,
        Fgood,Fpos,F3,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,_,_,_,_,_,_,_,h22,_⟩,hsum⟩,hx3,hx4,hx5,hd1,hd2,hd3⟩
        obtain ⟨hx03,hx05⟩:=h22 hd2
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨c,hc⟩ : ∃ c,3+a+b+c=x 2:=⟨x 2 - x 1 - 1,by omega⟩
        obtain ⟨w,hw⟩ : ∃ w,x 0+w=x 5:=⟨x 5 - x 0,by omega⟩
        obtain ⟨j4,hj4⟩ : ∃ j4,1+j4=x 4:=⟨x 4 - 1,by omega⟩
        refine ⟨((a,b,c),w,j4),⟨⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,b,c⟩,w,j4⟩,⟨⟨⟨⟨⟨_,_,_⟩,hsum⟩,_,_⟩,hw,hj4⟩,hgood⟩,rfl⟩
        try dsimp only at hsum hw hj4 hgood ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,fun _ => by omega,fun _ => by omega,
          fun _ => by omega,fun _ => ⟨by omega,by omega⟩,fun _ => by omega,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩,by omega⟩,
          by omega,by omega,by omega,by omega,by omega,by omega⟩
  have hpart : (Fgood.card : ℤ)+(Fbad.card : ℤ)=(Fpos.card : ℤ):=by
    have hnat : Fgood.card+Fbad.card=Fpos.card:=Finset.card_filter_add_card_filter_not _
    exact_mod_cast hnat
  have hpos : (Fpos.card : ℤ)=PC n (PX ^ 6*((PX ^ 3*(G 3 2*G 2 0) +
      G 3 1*G 2 1+PX ^ 2*(G 3 0*G 2 2))*G 1 0)):=by
    have hsig : Fpos.card=∑ p ∈ F3,Nat.choose (p.1+p.2.1+2) 2:=by
      have hb : Fpos.card=∑ p ∈ F3,((range (p.1+p.2.1+1)).sigma (fun w => range (p.1+p.2.1+1 - w))).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,⟨q.2.1,q.2.2⟩⟩)
        · intro q hq;simp only [Fpos,mf,mp,mr,mem_sigma] at hq ⊢
          exact ⟨hq.1.1,by omega,hq.2.2⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,w1,j1⟩;rcases q2 with ⟨p2,w2,j2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          have hr:=eq_of_heq (Sigma.mk.inj heq).2
          have hw : w1=w2:=congrArg Sigma.fst hr;subst hw
          have hj : j1=j2:=eq_of_heq (Sigma.mk.inj hr).2;rw [hj]
        · intro ⟨⟨a,b,c⟩,⟨w,j4⟩⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
          refine ⟨((a,b,c),w,j4),?_,rfl⟩;simp only [Fpos,F3,mf,mp,mr]
          exact ⟨⟨hq.1,by omega,by omega⟩,by omega,hq.2.2⟩
      rw [hb];apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _
      rw [Finset.card_sigma];simp only [Finset.card_range]
      exact sum_tri_range_R8 (a+b)
    have hsplit_ch : (Fpos.card : ℤ)=∑ p ∈ F3,
        ((Nat.choose (p.1+1) 2 : ℤ)+((p.1 : ℤ)+1)*((p.2.1 : ℤ)+1)+(Nat.choose (p.2.1+1) 2 : ℤ)):=by
      rw [hsig,Nat.cast_sum]
      apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _
      have h2ab : 2*(Nat.choose (a+b+2) 2 : ℤ)=((a : ℤ)+b+2)*((a : ℤ)+b+1):=by
        exact_mod_cast choose_two_mul (a+b+1)
      have h2a : 2*(Nat.choose (a+1) 2 : ℤ)=((a : ℤ)+1)*(a : ℤ):=by
        exact_mod_cast choose_two_mul a
      have h2b : 2*(Nat.choose (b+1) 2 : ℤ)=((b : ℤ)+1)*(b : ℤ):=by
        exact_mod_cast choose_two_mul b
      linarith
    have ht1 : ∑ p ∈ F3,(Nat.choose (p.1+1) 2 : ℤ) =
        PC n (PX ^ 9*(G 3 2*G 2 0*G 1 0)):=by
      rw [sum_F3_shift n 3 2 1 6 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (fun a _ _ => (Nat.choose (a+1) 2 : ℤ))
        (fun a b c h => by
          rcases h with h | h | h
          · interval_cases a;simp
          · omega
          · omega)]
      simp only [add_zero,mul_zero,mul_one]
      have hnorm9 : 6+3=9:=rfl
      simp only [hnorm9]
      rw [coeff_X_pow_G3 9 3 2 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num)]
      apply Finset.sum_congr rfl;intro ⟨a',b,c⟩ _
      simp only [Nat.choose_zero_right]
      have hidx : a'+1+1=a'+2:=by omega
      rw [hidx];push_cast;ring
    have ht2 : ∑ p ∈ F3,((p.1 : ℤ)+1)*((p.2.1 : ℤ)+1) =
        PC n (PX ^ 6*(G 3 1*G 2 1*G 1 0)):=by
      rw [coeff_X_pow_G3 6 3 1 2 1 1 0 n (by norm_num) (by norm_num) (by norm_num)]
      apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _;simp [Nat.choose_one_right,Nat.choose_zero_right]
    have ht3 : ∑ p ∈ F3,(Nat.choose (p.2.1+1) 2 : ℤ) =
        PC n (PX ^ 8*(G 3 0*G 2 2*G 1 0)):=by
      rw [sum_F3_shift n 3 2 1 6 0 1 0 (by norm_num) (by norm_num) (by norm_num)
        (fun _ b _ => (Nat.choose (b+1) 2 : ℤ))
        (fun a b c h => by
          rcases h with h | h | h
          · omega
          · interval_cases b;simp
          · omega)]
      simp only [add_zero,mul_zero,mul_one]
      have hnorm8 : 6+2=8:=rfl
      simp only [hnorm8]
      rw [coeff_X_pow_G3 8 3 0 2 2 1 0 n (by norm_num) (by norm_num) (by norm_num)]
      apply Finset.sum_congr rfl;intro ⟨a,b',c⟩ _
      simp only [Nat.choose_zero_right]
      have hidx : b'+1+1=b'+2:=by omega
      rw [hidx];push_cast;ring
    have hps : PX ^ 6*((PX ^ 3*(G 3 2*G 2 0)+G 3 1*G 2 1 +
        PX ^ 2*(G 3 0*G 2 2))*G 1 0) =
        PX ^ 9*(G 3 2*G 2 0*G 1 0)+PX ^ 6*(G 3 1*G 2 1*G 1 0) +
        PX ^ 8*(G 3 0*G 2 2*G 1 0):=by ring
    rw [hsplit_ch,Finset.sum_add_distrib,Finset.sum_add_distrib,ht1,ht2,ht3,hps,map_add,map_add]
  have hbad : (Fbad.card : ℤ)=PC n (PX ^ 15*(G 4 0*G 3 2*G 2 0)):=by
    let F3b:=(R3 n).filter
      (fun p => 4*p.1+3*p.2.1+2*p.2.2+15=n)
    have hbij : Fbad.card=∑ p ∈ F3b,Nat.choose (p.2.1+2) 2:=by
      have hsig : Fbad.card=∑ p ∈ F3b,((range (p.2.1+1)).sigma (fun w' => range (p.2.1 - w'+1))).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ =>
          ⟨(q.1.2.2,(q.2.1 - (q.1.2.1+q.1.2.2+3))+(q.1.1 - q.1.2.2 - 3 - (q.2.1 - (q.1.2.1+q.1.2.2+3))),q.1.2.1),
           ⟨q.2.1 - (q.1.2.1+q.1.2.2+3),q.2.2⟩⟩)
        · intro q hq;simp only [Fbad,Fpos,F3,mf,mp,mr] at hq
          simp only [F3b,mem_sigma,mf,mp,mr]
          exact ⟨⟨⟨by omega,by omega,by omega⟩,by omega⟩,by omega,by omega⟩
        · intro ⟨⟨a1,b1,c1⟩,w1,j1⟩ h1 ⟨⟨a2,b2,c2⟩,w2,j2⟩ h2 heq
          simp only [Fbad,Fpos,F3,mf,mp,mr] at h1 h2
          simp only [Sigma.mk.inj_iff] at heq
          have hfst : (c1,w1 - (b1+c1+3)+(a1 - c1 - 3 - (w1 - (b1+c1+3))),b1) =
              (c2,w2 - (b2+c2+3)+(a2 - c2 - 3 - (w2 - (b2+c2+3))),b2):=heq.1
          simp only [Prod.mk.injEq] at hfst
          have hrest:=eq_of_heq heq.2
          have hw : w1 - (b1+c1+3)=w2 - (b2+c2+3):=congrArg Sigma.fst hrest
          have hj : j1=j2:=eq_of_heq (Sigma.mk.inj hrest).2
          have hc : c1=c2:=hfst.1
          have hb : b1=b2:=hfst.2.2
          have ha : a1=a2:=by omega
          have hw' : w1=w2:=by omega
          subst hc hb ha hw' hj;rfl
        · intro ⟨⟨c,s,b⟩,⟨w',j4⟩⟩ hq;simp only [F3b,mem_sigma,mf,mp,mr] at hq
          refine ⟨((c+3+s,b,c),b+c+3+w',j4),?_,?_⟩
          · simp only [Fbad,Fpos,F3,mf,mp,mr]
            exact ⟨⟨⟨⟨⟨by omega,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,by omega,by omega⟩,by omega⟩
          · simp only [Sigma.mk.inj_iff]
            refine ⟨?_,?_⟩
            · simp only [Prod.mk.injEq];refine ⟨?_,?_,?_⟩ <;> first | exact rfl | exact trivial | omega
            · have hw1 : b+c+3+w' - (b+c+3)=w':=by omega
              rw [hw1]
      rw [hsig];apply Finset.sum_congr rfl;intro ⟨c,s,b⟩ _
      rw [Finset.card_sigma];simp only [Finset.card_range]
      have htr : ∑ w' ∈ range (s+1),(s - w'+1)=∑ w' ∈ range (s+1),(s+1 - w'):=by
        apply Finset.sum_congr rfl;intro w' hw';rw [mr] at hw';omega
      rw [htr,sum_tri_range_R8 s]
    have hbad_ps : (∑ p ∈ F3b,(Nat.choose (p.2.1+2) 2 : ℤ)) =
        PC n (PX ^ 15*(G 4 0*G 3 2*G 2 0)):=by
      rw [coeff_X_pow_G3 15 4 0 3 2 2 0 n (by norm_num) (by norm_num) (by norm_num)]
      apply Finset.sum_congr rfl;intro ⟨c,s,b⟩ _;simp [Nat.choose_zero_right]
    rw [hbij,Nat.cast_sum,hbad_ps]
  rw [map_sub,← hpos,← hbad,hcard];linarith
private lemma ncard_R8_C4_3 (n : ℕ) :
    (({x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
        x 3+x 4 < x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5=x 0+x 1} : Set (Fin 6→ℕ)).ncard : ℤ) =
      PC n (PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+G 2 2*G 1 0) +
        PX ^ 3*(G 3 1*(G 2 1+G 2 0)*G 1 0))):=by
  let S:={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4 < x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5=x 0+x 1}
  let F3:=(R3 n).filter
    (fun p => 3*p.1+2*p.2.1+1*p.2.2+6=n)
  let F:=(F3×ˢ(rn n)×ˢ(rn n)).filter
    (fun q => q.2.1 < q.1.2.1+2∧q.2.2 < q.1.1+q.1.2.2+q.2.1+1)
  have hcard : (S.ncard : ℤ)=(F.card : ℤ):=by
    apply set_ncard_eq_card_image S F
      (fun q => vec6 (1+q.1.1) (2+q.1.1+q.1.2.1) (3+q.1.1+q.1.2.1+q.1.2.2)
        (1+q.2.2) (1+q.1.1+q.2.1) (2+q.1.1+q.1.2.1 - q.2.1))
    · intro q1 h1 q2 h2 heq;rcases q1 with ⟨⟨a1,b1,c1⟩,u1,j31⟩;rcases q2 with ⟨⟨a2,b2,c2⟩,u2,j32⟩
      have h0:=congrFun heq 0;have h1':=congrFun heq 1;have h2:=congrFun heq 2
      have h3:=congrFun heq 3;have h4:=congrFun heq 4
      dsimp [vec6] at h0 h1' h2 h3 h4
      simp only [Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩
    · ext x;simp only [S,S_R8,R8Cond,mo,mi,mc,
        F,F3,mf,mp,mr]
      constructor
      · rintro ⟨⟨⟨hx0,hx01,hx12,_,_,_,_,_,_,_,_,h33,_⟩,hsum⟩,hx3,hx4,hx5,hd1,hd2,hd3⟩
        obtain ⟨hx04,hx05⟩:=h33 hd3
        obtain ⟨a,ha⟩ : ∃ a,1+a=x 0:=⟨x 0 - 1,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,2+a+b=x 1:=⟨x 1 - x 0 - 1,by omega⟩
        obtain ⟨c,hc⟩ : ∃ c,3+a+b+c=x 2:=⟨x 2 - x 1 - 1,by omega⟩
        obtain ⟨u,hu⟩ : ∃ u,x 0+u=x 4:=⟨x 4 - x 0,by omega⟩
        obtain ⟨j3,hj3⟩ : ∃ j3,1+j3=x 3:=⟨x 3 - 1,by omega⟩
        refine ⟨((a,b,c),u,j3),⟨⟨⟨⟨by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega⟩,by dsimp only;omega,by dsimp only;omega⟩,
          by dsimp only;omega,by dsimp only;omega⟩,?_⟩
        funext i;fin_cases i <;> dsimp [vec6] <;> omega
      · rintro ⟨⟨⟨a,b,c⟩,u,j3⟩,⟨⟨⟨⟨_,_,_⟩,hsum⟩,_,_⟩,hu,hj3⟩,rfl⟩
        try dsimp only at hsum hu hj3 ⊢
        simp only [vec6_0,vec6_1,vec6_2,vec6_3,vec6_4,vec6_5]
        refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,
          fun _ => by omega,fun _ => by omega,fun _ => by omega,
          fun _ => by omega,fun _ => by omega,fun _ => ⟨by omega,by omega⟩,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩,by omega⟩,
          by omega,by omega,by omega,by omega,by omega,by omega⟩
  have hfib : (F.card : ℤ)=∑ p ∈ F3,
      (((p.2.1 : ℤ)+1)*((p.2.2 : ℤ)+1)+((p.2.2 : ℤ)+1)+(Nat.choose (p.2.1+2) 2 : ℤ) +
      (p.1 : ℤ)*((p.2.1 : ℤ)+1)+(p.1 : ℤ)):=by
    have hsig : F.card=∑ p ∈ F3,∑ u ∈ range (p.2.1+2),(p.1+p.2.2+1+u):=by
      have hb : F.card=∑ p ∈ F3,((range (p.2.1+2)).sigma (fun u => range (p.1+p.2.2+1+u))).card:=by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun q _ => ⟨q.1,⟨q.2.1,q.2.2⟩⟩)
        · intro q hq;simp only [F,mf,mp,mr,mem_sigma] at hq ⊢;exact ⟨hq.1.1,hq.2.1,by omega⟩
        · intro q1 _ q2 _ heq;rcases q1 with ⟨p1,u1,j1⟩;rcases q2 with ⟨p2,u2,j2⟩
          have hp : p1=p2:=congrArg Sigma.fst heq;subst hp
          have hr:=eq_of_heq (Sigma.mk.inj heq).2
          have hu : u1=u2:=congrArg Sigma.fst hr;subst hu
          have hj : j1=j2:=eq_of_heq (Sigma.mk.inj hr).2;rw [hj]
        · intro ⟨⟨a,b,c⟩,⟨u,j3⟩⟩ hq;simp only [F3,mem_sigma,mf,mp,mr] at hq
          refine ⟨((a,b,c),u,j3),?_,rfl⟩;simp only [F,F3,mf,mp,mr]
          exact ⟨⟨hq.1,by omega,by omega⟩,hq.2.1,by omega⟩
      rw [hb];apply Finset.sum_congr rfl;intro p _
      rw [Finset.card_sigma];simp only [Finset.card_range]
    have hsum_u : ∀ a b c : ℕ,∑ u ∈ range (b+2),(a+c+1+u)=(b+2)*(a+c+1)+Nat.choose (b+2) 2:=by
      intro a b c
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,sum_range_self (b+1)]
    rw [hsig,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _
    rw [hsum_u];push_cast;ring
  have ht_shift : ∑ p ∈ F3,((p.1 : ℤ)*((p.2.1 : ℤ)+1)+(p.1 : ℤ)) =
      PC n (PX ^ 9*(G 3 1*(G 2 1+G 2 0)*G 1 0)):=by
    rw [sum_F3_shift n 3 2 1 6 1 0 0 (by norm_num) (by norm_num) (by norm_num)
      (fun a b _ => (a : ℤ)*((b : ℤ)+1)+a)
      (fun a _ _ h => by
        rcases h with h | h | h
        · interval_cases a;simp
        · omega
        · omega)]
    simp only [add_zero,mul_zero,mul_one]
    have hnorm9 : 6+3=9:=rfl
    simp only [hnorm9]
    have hm : PX ^ 9*(G 3 1*(G 2 1+G 2 0)*G 1 0) =
        PX ^ 9*(G 3 1*G 2 1*G 1 0)+PX ^ 9*(G 3 1*G 2 0*G 1 0):=by ring
    rw [hm,map_add,coeff_X_pow_G3 9 3 1 2 1 1 0 n (by norm_num) (by norm_num) (by norm_num),
      coeff_X_pow_G3 9 3 1 2 0 1 0 n (by norm_num) (by norm_num) (by norm_num),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro ⟨a',b,c⟩ _
    simp only [Nat.choose_one_right,Nat.choose_zero_right];push_cast;ring
  have ht_main : ∑ p ∈ F3,
      (((p.2.1 : ℤ)+1)*((p.2.2 : ℤ)+1)+((p.2.2 : ℤ)+1)+(Nat.choose (p.2.1+2) 2 : ℤ)) =
      PC n (PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+G 2 2*G 1 0))):=by
    have hm : PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+G 2 2*G 1 0)) =
        PX ^ 6*(G 3 0*G 2 1*G 1 1)+PX ^ 6*(G 3 0*G 2 0*G 1 1) +
        PX ^ 6*(G 3 0*G 2 2*G 1 0):=by ring
    rw [hm,map_add,map_add,
      coeff_X_pow_G3 6 3 0 2 1 1 1 n (by norm_num) (by norm_num) (by norm_num),
      coeff_X_pow_G3 6 3 0 2 0 1 1 n (by norm_num) (by norm_num) (by norm_num),
      coeff_X_pow_G3 6 3 0 2 2 1 0 n (by norm_num) (by norm_num) (by norm_num),
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _
    simp only [Nat.choose_zero_right,Nat.choose_one_right];push_cast;ring
  have hsum_split : ∑ p ∈ F3,
      (((p.2.1 : ℤ)+1)*((p.2.2 : ℤ)+1)+((p.2.2 : ℤ)+1)+(Nat.choose (p.2.1+2) 2 : ℤ) +
      (p.1 : ℤ)*((p.2.1 : ℤ)+1)+(p.1 : ℤ)) =
      (∑ p ∈ F3,(((p.2.1 : ℤ)+1)*((p.2.2 : ℤ)+1)+((p.2.2 : ℤ)+1)+(Nat.choose (p.2.1+2) 2 : ℤ))) +
      (∑ p ∈ F3,((p.1 : ℤ)*((p.2.1 : ℤ)+1)+(p.1 : ℤ))):=by
    rw [← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro ⟨a,b,c⟩ _;ring
  have hps : PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+G 2 2*G 1 0) +
      PX ^ 3*(G 3 1*(G 2 1+G 2 0)*G 1 0)) =
      PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+G 2 2*G 1 0)) +
      PX ^ 9*(G 3 1*(G 2 1+G 2 0)*G 1 0):=by ring
  rw [hcard,hfib,hsum_split,ht_main,ht_shift,hps,map_add]
private lemma ncard_R8 (n : ℕ) : ((S_R8 n).ncard : ℤ)=PC n U_R8:=by
  let S1 : Set (Fin 6→ℕ):={x ∈ S_R8 n | x 3=0}
  let S2a : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧x 4=0∧x 0 < x 5}
  let S2b : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧x 4=0∧x 5=x 0}
  let S3 : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧x 5=0}
  let S4_123 : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4=x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5=x 0+x 1}
  let S4_23 : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4 < x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5=x 0+x 1}
  let S4_1 : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4=x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5 < x 0+x 1}
  let S4_2 : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4 < x 1+x 2∧x 3+x 5=x 0+x 2∧x 4+x 5 < x 0+x 1}
  let S4_3 : Set (Fin 6→ℕ):={x ∈ S_R8 n | 0 < x 3∧0 < x 4∧0 < x 5 ∧
    x 3+x 4 < x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5=x 0+x 1}
  have hfin : (S_R8 n).Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨hx0,hx01,hx12,_⟩,hs⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf1 : S1.Finite:=hfin.subset (fun _ h => h.1)
  have hf2a : S2a.Finite:=hfin.subset (fun _ h => h.1)
  have hf2b : S2b.Finite:=hfin.subset (fun _ h => h.1)
  have hf3 : S3.Finite:=hfin.subset (fun _ h => h.1)
  have hf123 : S4_123.Finite:=hfin.subset (fun _ h => h.1)
  have hf23 : S4_23.Finite:=hfin.subset (fun _ h => h.1)
  have hf41 : S4_1.Finite:=hfin.subset (fun _ h => h.1)
  have hf42 : S4_2.Finite:=hfin.subset (fun _ h => h.1)
  have hf43 : S4_3.Finite:=hfin.subset (fun _ h => h.1)
  have hu : S_R8 n=S1 ∪ (S2b ∪ (S4_123 ∪ (S4_23 ∪ (S2a ∪ (S3 ∪ (S4_1 ∪ (S4_2 ∪ S4_3))))))):=by
    ext x;simp only [S1,S2a,S2b,S3,S4_123,S4_23,S4_1,S4_2,S4_3,Set.mem_union,mo]
    constructor
    · intro hx
      rcases hx.1 with ⟨hx0,hx01,hx12,hd1,hd2,hd3,h3z,h4z,h5z,h11,h22,h33,hor⟩
      by_cases hx3 : x 3=0
      · exact Or.inl ⟨hx,hx3⟩
      · have hx3pos : 0 < x 3:=by omega
        by_cases hx4 : x 4=0
        · obtain ⟨_,_,hx05,_⟩:=h4z hx4
          by_cases hx50 : x 5=x 0
          · exact Or.inr (Or.inl ⟨hx,hx3pos,hx4,hx50⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4,by omega⟩))))
        · have hx4pos : 0 < x 4:=by omega
          by_cases hx5 : x 5=0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5⟩)))))
          · have hx5pos : 0 < x 5:=by omega
            rcases hor with h | h | h | hd1e | hd2e | hd3e
            · omega
            · omega
            · omega
            · by_cases hd2e : x 3+x 5=x 0+x 2
              · have hd3e : x 4+x 5=x 0+x 1:=by
                  have h1 : x 1 ≤ x 3∧x 1 ≤ x 4:=h11 hd1e
                  have h2 : x 0 ≤ x 3∧x 0 ≤ x 5:=h22 hd2e
                  omega
                exact Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5pos,hd1e,hd2e,hd3e⟩))
              · have hd3lt' : x 4+x 5 < x 0+x 1:=by
                  by_contra hge
                  have h3e : x 4+x 5=x 0+x 1:=by omega
                  have h1 : x 1 ≤ x 3∧x 1 ≤ x 4:=h11 hd1e
                  have h3 : x 0 ≤ x 4∧x 0 ≤ x 5:=h33 h3e
                  omega
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5pos,hd1e,by omega,hd3lt'⟩))))))
            · by_cases hd1e : x 3+x 4=x 1+x 2
              · have hd3e : x 4+x 5=x 0+x 1:=by
                  have h1 : x 1 ≤ x 3∧x 1 ≤ x 4:=h11 hd1e
                  have h2 : x 0 ≤ x 3∧x 0 ≤ x 5:=h22 hd2e
                  omega
                exact Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5pos,hd1e,hd2e,hd3e⟩))
              · by_cases hd3e : x 4+x 5=x 0+x 1
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5pos,by omega,hd2e,hd3e⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5pos,by omega,hd2e,by omega⟩)))))))
            · by_cases hd1e : x 3+x 4=x 1+x 2
              · have hd2e : x 3+x 5=x 0+x 2:=by
                  have h1 : x 1 ≤ x 3∧x 1 ≤ x 4:=h11 hd1e
                  have h3 : x 0 ≤ x 4∧x 0 ≤ x 5:=h33 hd3e
                  omega
                exact Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5pos,hd1e,hd2e,hd3e⟩))
              · by_cases hd2e : x 3+x 5=x 0+x 2
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hx3pos,hx4pos,hx5pos,by omega,hd2e,hd3e⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hx3pos,hx4pos,hx5pos,by omega,by omega,hd3e⟩)))))))
    · rintro (h|h|h|h|h|h|h|h|h) <;> exact h.1
  have d1 : Disjoint S1 (S2b ∪ (S4_123 ∪ (S4_23 ∪ (S2a ∪ (S3 ∪ (S4_1 ∪ (S4_2 ∪ S4_3))))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy|hy|hy) <;> simp only [S1,S2b,S4_123,S4_23,S2a,S3,S4_1,S4_2,S4_3,mo] at hx hy <;> omega
  have d2 : Disjoint S2b (S4_123 ∪ (S4_23 ∪ (S2a ∪ (S3 ∪ (S4_1 ∪ (S4_2 ∪ S4_3)))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy|hy) <;> simp only [S2b,S4_123,S4_23,S2a,S3,S4_1,S4_2,S4_3,mo] at hx hy <;> omega
  have d3 : Disjoint S4_123 (S4_23 ∪ (S2a ∪ (S3 ∪ (S4_1 ∪ (S4_2 ∪ S4_3))))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy|hy) <;> simp only [S4_123,S4_23,S2a,S3,S4_1,S4_2,S4_3,mo] at hx hy <;> omega
  have d4 : Disjoint S4_23 (S2a ∪ (S3 ∪ (S4_1 ∪ (S4_2 ∪ S4_3)))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy|hy) <;> simp only [S4_23,S2a,S3,S4_1,S4_2,S4_3,mo] at hx hy <;> omega
  have d5 : Disjoint S2a (S3 ∪ (S4_1 ∪ (S4_2 ∪ S4_3))):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy|hy) <;> simp only [S2a,S3,S4_1,S4_2,S4_3,mo] at hx hy <;> omega
  have d6 : Disjoint S3 (S4_1 ∪ (S4_2 ∪ S4_3)):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy|hy) <;> simp only [S3,S4_1,S4_2,S4_3,mo] at hx hy <;> omega
  have d7 : Disjoint S4_1 (S4_2 ∪ S4_3):=by
    rw [Set.disjoint_left];rintro x hx (hy|hy) <;> simp only [S4_1,S4_2,S4_3,mo] at hx hy <;> omega
  have d8 : Disjoint S4_2 S4_3:=by
    rw [Set.disjoint_left];rintro x hx hy;simp only [S4_2,S4_3,mo] at hx hy;omega
  have hsplit : ((S_R8 n).ncard : ℤ)=(S1.ncard : ℤ)+(S2b.ncard : ℤ)+(S4_123.ncard : ℤ) +
      (S4_23.ncard : ℤ)+(S2a.ncard : ℤ)+(S3.ncard : ℤ)+(S4_1.ncard : ℤ)+(S4_2.ncard : ℤ)+(S4_3.ncard : ℤ):=by
    rw [hu,
      su d1 hf1 (hf2b.union (hf123.union (hf23.union (hf2a.union (hf3.union (hf41.union (hf42.union hf43))))))),
      su d2 hf2b (hf123.union (hf23.union (hf2a.union (hf3.union (hf41.union (hf42.union hf43)))))),
      su d3 hf123 (hf23.union (hf2a.union (hf3.union (hf41.union (hf42.union hf43))))),
      su d4 hf23 (hf2a.union (hf3.union (hf41.union (hf42.union hf43)))),
      su d5 hf2a (hf3.union (hf41.union (hf42.union hf43))),
      su d6 hf3 (hf41.union (hf42.union hf43)),
      su d7 hf41 (hf42.union hf43),
      su d8 hf42 hf43]
    omega
  have hps : U_R8 =
      PX ^ 6*(G 3 0*G 2 0*G 1 0) +
      PX ^ 6*(G 3 0*G 2 0*G 1 0) +
      PX ^ 6*(G 3 0*G 2 0*G 1 0) +
      PX ^ 6*(G 3 0*G 2 1*G 1 0) +
      PX ^ 6*(G 3 0*G 3 0*G 2 0*G 1 1) +
      (PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+(2*G 2 2+G 2 1+G 2 0)*G 1 0)) -
        PX ^ 7*(G 4 0*G 2 0*G 1 0)) +
      (PX ^ 9+PX ^ 12*G 4 0)*(G 3 1*G 2 0*G 1 0) +
      (PX ^ 6*((PX ^ 3*(G 3 2*G 2 0)+G 3 1*G 2 1 +
        PX ^ 2*(G 3 0*G 2 2))*G 1 0) - PX ^ 15*(G 4 0*G 3 2*G 2 0)) +
      PX ^ 6*(G 3 0*((G 2 1+G 2 0)*G 1 1+G 2 2*G 1 0) +
        PX ^ 3*(G 3 1*(G 2 1+G 2 0)*G 1 0)):=by
    rw [U_R8];ring
  rw [hps,map_add,map_add,map_add,map_add,map_add,map_add,map_add,map_add,
    hsplit,ncard_R8_C1 n,ncard_R8_C2b n,ncard_R8_C4_123 n,ncard_R8_C4_23 n,
    ncard_R8_C2a n,ncard_R8_C3 n,ncard_R8_C4_1 n,ncard_R8_C4_2 n,ncard_R8_C4_3 n]
private def B_set (n : ℕ) : Set (Fin 6→ℕ) :=
  {x : Fin 6→ℕ | Admissible x∧x 0+x 1+x 2=n∧¬ Regular x}
private def U_tot : PowerSeries ℤ :=
  U_R1+U_R2+U_R3+U_R4+U_R5+U_R6+U_R7+U_R8
private lemma B_ncard_eq (n : ℕ) : ((B_set n).ncard : ℤ)=PC n U_tot:=by
  have hu : B_set n=S_R1 n ∪ (S_R2 n ∪ (S_R3 n ∪ (S_R4 n ∪ (S_R5 n ∪ (S_R6 n ∪ (S_R7 n ∪ S_R8 n)))))):=by
    ext x;simp only [B_set,S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,Set.mem_union,mo]
    constructor
    · rintro ⟨hadm,hsum,hnr⟩
      rcases adm_to_valid hadm hnr with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · exact Or.inl ⟨h1,hsum⟩
      · exact Or.inr (Or.inl ⟨h2,hsum⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3,hsum⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4,hsum⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5,hsum⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6,hsum⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7,hsum⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h8,hsum⟩))))))
    · rintro (⟨h1,hsum⟩ | ⟨h2,hsum⟩ | ⟨h3,hsum⟩ | ⟨h4,hsum⟩ | ⟨h5,hsum⟩ | ⟨h6,hsum⟩ | ⟨h7,hsum⟩ | ⟨h8,hsum⟩)
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inl h1);exact ⟨hadm,hsum,hnr⟩
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inr (Or.inl h2));exact ⟨hadm,hsum,hnr⟩
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inr (Or.inr (Or.inl h3)));exact ⟨hadm,hsum,hnr⟩
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inr (Or.inr (Or.inr (Or.inl h4))));exact ⟨hadm,hsum,hnr⟩
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))));exact ⟨hadm,hsum,hnr⟩
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))));exact ⟨hadm,hsum,hnr⟩
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))));exact ⟨hadm,hsum,hnr⟩
      · obtain ⟨hadm,hnr⟩:=valid_to_adm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8)))))));exact ⟨hadm,hsum,hnr⟩
  have hfin_B : (B_set n).Finite:=by
    refine (Set.finite_range (fun f : Fin 6→Fin (n+1) => fun i => (f i).val)).subset ?_
    rintro x ⟨⟨hd1,hd2,hd3,_⟩,hsum,_⟩
    have hb (i : Fin 6) : x i < n+1:=by fin_cases i <;> dsimp <;> omega
    exact ⟨fun i => ⟨x i,hb i⟩,rfl⟩
  have hf1 : (S_R1 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inl hx)
  have hf2 : (S_R2 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inr (Or.inl hx))
  have hf3 : (S_R3 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inr (Or.inr (Or.inl hx)))
  have hf4 : (S_R4 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have hf5 : (S_R5 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
  have hf6 : (S_R6 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
  have hf7 : (S_R7 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))
  have hf8 : (S_R8 n).Finite:=hfin_B.subset (fun x hx => by
    rw [hu];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hx))))))))
  have hd1 : Disjoint (S_R1 n) (S_R2 n ∪ (S_R3 n ∪ (S_R4 n ∪ (S_R5 n ∪ (S_R6 n ∪ (S_R7 n ∪ (S_R8 n))))))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy | hy | hy | hy) <;> (
      simp only [S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,
        R1Cond,R2Cond,R3Cond,R4Cond,R5Cond,R6Cond,R7Cond,R8Cond,mo] at hx hy
      rcases hx.1 with ⟨_,_,_,_⟩;rcases hy.1 with ⟨_,_,_,_⟩;omega)
  have hd2 : Disjoint (S_R2 n) (S_R3 n ∪ (S_R4 n ∪ (S_R5 n ∪ (S_R6 n ∪ (S_R7 n ∪ (S_R8 n)))))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy | hy | hy) <;> (
      simp only [S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,
        R1Cond,R2Cond,R3Cond,R4Cond,R5Cond,R6Cond,R7Cond,R8Cond,mo] at hx hy
      rcases hx.1 with ⟨_,_,_,_⟩;rcases hy.1 with ⟨_,_,_,_⟩;omega)
  have hd3 : Disjoint (S_R3 n) (S_R4 n ∪ (S_R5 n ∪ (S_R6 n ∪ (S_R7 n ∪ (S_R8 n))))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy | hy) <;> (
      simp only [S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,
        R1Cond,R2Cond,R3Cond,R4Cond,R5Cond,R6Cond,R7Cond,R8Cond,mo] at hx hy
      rcases hx.1 with ⟨_,_,_,_⟩;rcases hy.1 with ⟨_,_,_,_⟩;omega)
  have hd4 : Disjoint (S_R4 n) (S_R5 n ∪ (S_R6 n ∪ (S_R7 n ∪ (S_R8 n)))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy | hy) <;> (
      simp only [S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,
        R1Cond,R2Cond,R3Cond,R4Cond,R5Cond,R6Cond,R7Cond,R8Cond,mo] at hx hy
      rcases hx.1 with ⟨_,_,_,_⟩;rcases hy.1 with ⟨_,_,_,_⟩;omega)
  have hd5 : Disjoint (S_R5 n) (S_R6 n ∪ (S_R7 n ∪ (S_R8 n))):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy | hy) <;> (
      simp only [S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,
        R1Cond,R2Cond,R3Cond,R4Cond,R5Cond,R6Cond,R7Cond,R8Cond,mo] at hx hy
      rcases hx.1 with ⟨_,_,_,_⟩;rcases hy.1 with ⟨_,_,_,_⟩;omega)
  have hd6 : Disjoint (S_R6 n) (S_R7 n ∪ (S_R8 n)):=by
    rw [Set.disjoint_left];rintro x hx (hy | hy) <;> (
      simp only [S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,
        R1Cond,R2Cond,R3Cond,R4Cond,R5Cond,R6Cond,R7Cond,R8Cond,mo] at hx hy
      rcases hx.1 with ⟨_,_,_,_⟩;rcases hy.1 with ⟨_,_,_,_⟩;omega)
  have hd7 : Disjoint (S_R7 n) (S_R8 n):=by
    rw [Set.disjoint_left];rintro x hx hy <;> (
      simp only [S_R1,S_R2,S_R3,S_R4,S_R5,S_R6,S_R7,S_R8,
        R1Cond,R2Cond,R3Cond,R4Cond,R5Cond,R6Cond,R7Cond,R8Cond,mo] at hx hy
      rcases hx.1 with ⟨_,_,_,_⟩;rcases hy.1 with ⟨_,_,_,_⟩;omega)
  have hsplit : ((B_set n).ncard : ℤ)=(S_R1 n).ncard+(S_R2 n).ncard+(S_R3 n).ncard +
      (S_R4 n).ncard+(S_R5 n).ncard+(S_R6 n).ncard+(S_R7 n).ncard+(S_R8 n).ncard:=by
    rw [hu,
      su hd1 hf1 (hf2.union (hf3.union (hf4.union (hf5.union (hf6.union (hf7.union hf8)))))),
      su hd2 hf2 (hf3.union (hf4.union (hf5.union (hf6.union (hf7.union hf8))))),
      su hd3 hf3 (hf4.union (hf5.union (hf6.union (hf7.union hf8)))),
      su hd4 hf4 (hf5.union (hf6.union (hf7.union hf8))),
      su hd5 hf5 (hf6.union (hf7.union hf8)),
      su hd6 hf6 (hf7.union hf8),
      su hd7 hf7 hf8]
    omega
  rw [U_tot,map_add,map_add,map_add,map_add,map_add,map_add,map_add,
    hsplit,ncard_R1 n,ncard_R2 n,ncard_R3 n,ncard_R4 n,ncard_R5 n,ncard_R6 n,ncard_R7 n,ncard_R8 n]
private def D_ps : PowerSeries ℤ :=
  (1 - PX) ^ 5*(1+PX) ^ 4*(1+PX ^ 2) *
  (1 - PX+PX ^ 2)*(1+PX+PX ^ 2) ^ 4 *
  (1+PX ^ 3+PX ^ 6)
private def K_ps : PowerSeries ℤ :=
  (1 - PX+PX ^ 2)*(1+PX ^ 2)
private lemma DK_expanded : D_ps*K_ps =
    1+PX+PX ^ 2 - 2*PX ^ 4 - 2*PX ^ 5 - 4*PX ^ 6 - 2*PX ^ 7 - PX ^ 8+4*PX ^ 10+3*PX ^ 11+5*PX ^ 12+3*PX ^ 13+PX ^ 14+2*PX ^ 15 - 2*PX ^ 16 - PX ^ 17 - 3*PX ^ 18 - 5*PX ^ 19 - 3*PX ^ 20 - 4*PX ^ 21+PX ^ 23+2*PX ^ 24+4*PX ^ 25+2*PX ^ 26+2*PX ^ 27 - PX ^ 29 - PX ^ 30 - PX ^ 31:=by
  rw [D_ps,K_ps];ring
private noncomputable def DK:PowerSeries ℤ:=D_ps*K_ps
private def N_exp_ps : PowerSeries ℤ :=
  1+3*PX+6*PX ^ 2+11*PX ^ 3+23*PX ^ 4+49*PX ^ 5+96*PX ^ 6+169*PX ^ 7+268*PX ^ 8+381*PX ^ 9+495*PX ^ 10+609*PX ^ 11+685*PX ^ 12+724*PX ^ 13+741*PX ^ 14+704*PX ^ 15+625*PX ^ 16+538*PX ^ 17+416*PX ^ 18+288*PX ^ 19+185*PX ^ 20+98*PX ^ 21+35*PX ^ 22+8*PX ^ 23 - 4*PX ^ 24 - 6*PX ^ 25 - 2*PX ^ 26
private lemma clear1 (w k : ℕ) (hw : 0 < w) (A Q : PowerSeries ℤ)
    (h : A=(1 - PX ^ w) ^ (k+1)*Q) : G w k*A=Q:=by
  rw [h,← mul_assoc,G_mul_pow w k hw,one_mul]
private lemma clear2 (w1 k1 w2 k2 : ℕ) (hw1 : 0 < w1) (hw2 : 0 < w2) (A Q : PowerSeries ℤ)
    (h : A=((1 - PX ^ w1) ^ (k1+1)*(1 - PX ^ w2) ^ (k2+1))*Q) :
    (G w1 k1*G w2 k2)*A=Q:=by
  rw [h,show (G w1 k1*G w2 k2)*(((1 - PX ^ w1) ^ (k1+1) *
    (1 - PX ^ w2) ^ (k2+1))*Q) =
    (G w1 k1*(1 - PX ^ w1) ^ (k1+1)) *
    (G w2 k2*(1 - PX ^ w2) ^ (k2+1))*Q by ring,
    G_mul_pow w1 k1 hw1,G_mul_pow w2 k2 hw2,one_mul,one_mul]
private lemma clear3 (w1 k1 w2 k2 w3 k3 : ℕ) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (A Q : PowerSeries ℤ)
    (h : A=((1 - PX ^ w1) ^ (k1+1)*(1 - PX ^ w2) ^ (k2+1) *
      (1 - PX ^ w3) ^ (k3+1))*Q) :
    (G w1 k1*G w2 k2*G w3 k3)*A=Q:=by
  rw [h,show (G w1 k1*G w2 k2*G w3 k3)*(((1 - PX ^ w1) ^ (k1+1) *
    (1 - PX ^ w2) ^ (k2+1)*(1 - PX ^ w3) ^ (k3+1))*Q) =
    (G w1 k1*(1 - PX ^ w1) ^ (k1+1)) *
    (G w2 k2*(1 - PX ^ w2) ^ (k2+1)) *
    (G w3 k3*(1 - PX ^ w3) ^ (k3+1))*Q by ring,
    G_mul_pow w1 k1 hw1,G_mul_pow w2 k2 hw2,G_mul_pow w3 k3 hw3,one_mul,one_mul,one_mul]
private lemma clear4 (w1 k1 w2 k2 w3 k3 w4 k4 : ℕ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) (A Q : PowerSeries ℤ)
    (h : A=((1 - PX ^ w1) ^ (k1+1)*(1 - PX ^ w2) ^ (k2+1) *
      (1 - PX ^ w3) ^ (k3+1)*(1 - PX ^ w4) ^ (k4+1))*Q) :
    (G w1 k1*G w2 k2*G w3 k3*G w4 k4)*A=Q:=by
  rw [h,show (G w1 k1*G w2 k2*G w3 k3*G w4 k4)*(((1 - PX ^ w1) ^ (k1+1) *
    (1 - PX ^ w2) ^ (k2+1)*(1 - PX ^ w3) ^ (k3+1) *
    (1 - PX ^ w4) ^ (k4+1))*Q) =
    (G w1 k1*(1 - PX ^ w1) ^ (k1+1)) *
    (G w2 k2*(1 - PX ^ w2) ^ (k2+1)) *
    (G w3 k3*(1 - PX ^ w3) ^ (k3+1)) *
    (G w4 k4*(1 - PX ^ w4) ^ (k4+1))*Q by ring,
    G_mul_pow w1 k1 hw1,G_mul_pow w2 k2 hw2,G_mul_pow w3 k3 hw3,G_mul_pow w4 k4 hw4,
    one_mul,one_mul,one_mul,one_mul]
private lemma g_clear_1_0 : (G 1 0)*DK =
    1+2*PX+3*PX ^ 2+3*PX ^ 3+PX ^ 4 - PX ^ 5 - 5*PX ^ 6 - 7*PX ^ 7 - 8*PX ^ 8 - 8*PX ^ 9 - 4*PX ^ 10 - PX ^ 11+4*PX ^ 12+7*PX ^ 13+8*PX ^ 14+10*PX ^ 15+8*PX ^ 16+7*PX ^ 17+4*PX ^ 18 - PX ^ 19 - 4*PX ^ 20 - 8*PX ^ 21 - 8*PX ^ 22 - 7*PX ^ 23 - 5*PX ^ 24 - PX ^ 25+PX ^ 26+3*PX ^ 27+3*PX ^ 28+2*PX ^ 29+PX ^ 30:=by
  refine clear1 1 0 (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_3 : (G 1 0*G 2 3)*DK =
    1+2*PX+7*PX ^ 2+11*PX ^ 3+23*PX ^ 4+31*PX ^ 5+49*PX ^ 6+59*PX ^ 7+77*PX ^ 8+84*PX ^ 9+95*PX ^ 10+94*PX ^ 11+95*PX ^ 12+84*PX ^ 13+77*PX ^ 14+59*PX ^ 15+49*PX ^ 16+31*PX ^ 17+23*PX ^ 18+11*PX ^ 19+7*PX ^ 20+2*PX ^ 21+PX ^ 22:=by
  refine clear2 1 0 2 3 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_1_2_2 : (G 1 1*G 2 2)*DK =
    1+3*PX+9*PX ^ 2+18*PX ^ 3+34*PX ^ 4+54*PX ^ 5+80*PX ^ 6+108*PX ^ 7+136*PX ^ 8+161*PX ^ 9+179*PX ^ 10+189*PX ^ 11+189*PX ^ 12+179*PX ^ 13+161*PX ^ 14+136*PX ^ 15+108*PX ^ 16+80*PX ^ 17+54*PX ^ 18+34*PX ^ 19+18*PX ^ 20+9*PX ^ 21+3*PX ^ 22+PX ^ 23:=by
  refine clear2 1 1 2 2 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_2 : (G 1 0*G 2 2)*DK =
    1+2*PX+6*PX ^ 2+9*PX ^ 3+16*PX ^ 4+20*PX ^ 5+26*PX ^ 6+28*PX ^ 7+28*PX ^ 8+25*PX ^ 9+18*PX ^ 10+10*PX ^ 11 - 10*PX ^ 13 - 18*PX ^ 14 - 25*PX ^ 15 - 28*PX ^ 16 - 28*PX ^ 17 - 26*PX ^ 18 - 20*PX ^ 19 - 16*PX ^ 20 - 9*PX ^ 21 - 6*PX ^ 22 - 2*PX ^ 23 - PX ^ 24:=by
  refine clear2 1 0 2 2 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_2 : (G 2 0*G 3 2)*DK =
    1+PX+2*PX ^ 2+4*PX ^ 3+3*PX ^ 4+5*PX ^ 5+5*PX ^ 6+3*PX ^ 7+4*PX ^ 8+PX ^ 9 - PX ^ 11 - 4*PX ^ 12 - 3*PX ^ 13 - 5*PX ^ 14 - 5*PX ^ 15 - 3*PX ^ 16 - 4*PX ^ 17 - 2*PX ^ 18 - PX ^ 19 - PX ^ 20:=by
  refine clear2 2 0 3 2 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_3_2 : (G 1 0*G 3 2)*DK =
    1+2*PX+3*PX ^ 2+6*PX ^ 3+7*PX ^ 4+8*PX ^ 5+10*PX ^ 6+8*PX ^ 7+7*PX ^ 8+5*PX ^ 9+PX ^ 10 - PX ^ 11 - 5*PX ^ 12 - 7*PX ^ 13 - 8*PX ^ 14 - 10*PX ^ 15 - 8*PX ^ 16 - 7*PX ^ 17 - 6*PX ^ 18 - 3*PX ^ 19 - 2*PX ^ 20 - PX ^ 21:=by
  refine clear2 1 0 3 2 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_1_3_1 : (G 1 1*G 3 1)*DK =
    1+3*PX+6*PX ^ 2+11*PX ^ 3+16*PX ^ 4+21*PX ^ 5+25*PX ^ 6+26*PX ^ 7+25*PX ^ 8+20*PX ^ 9+13*PX ^ 10+5*PX ^ 11 - 5*PX ^ 12 - 13*PX ^ 13 - 20*PX ^ 14 - 25*PX ^ 15 - 26*PX ^ 16 - 25*PX ^ 17 - 21*PX ^ 18 - 16*PX ^ 19 - 11*PX ^ 20 - 6*PX ^ 21 - 3*PX ^ 22 - PX ^ 23:=by
  refine clear2 1 1 3 1 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_3_0 : (G 1 0*G 3 0)*DK =
    1+2*PX+3*PX ^ 2+4*PX ^ 3+3*PX ^ 4+2*PX ^ 5 - PX ^ 6 - 4*PX ^ 7 - 6*PX ^ 8 - 9*PX ^ 9 - 8*PX ^ 10 - 7*PX ^ 11 - 5*PX ^ 12 - PX ^ 13+PX ^ 14+5*PX ^ 15+7*PX ^ 16+8*PX ^ 17+9*PX ^ 18+6*PX ^ 19+4*PX ^ 20+PX ^ 21 - 2*PX ^ 22 - 3*PX ^ 23 - 4*PX ^ 24 - 3*PX ^ 25 - 2*PX ^ 26 - PX ^ 27:=by
  refine clear2 1 0 3 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_0 : (G 1 0*G 2 0)*DK =
    1+2*PX+4*PX ^ 2+5*PX ^ 3+5*PX ^ 4+4*PX ^ 5 - 3*PX ^ 7 - 8*PX ^ 8 - 11*PX ^ 9 - 12*PX ^ 10 - 12*PX ^ 11 - 8*PX ^ 12 - 5*PX ^ 13+5*PX ^ 15+8*PX ^ 16+12*PX ^ 17+12*PX ^ 18+11*PX ^ 19+8*PX ^ 20+3*PX ^ 21 - 4*PX ^ 23 - 5*PX ^ 24 - 5*PX ^ 25 - 4*PX ^ 26 - 2*PX ^ 27 - PX ^ 28:=by
  refine clear2 1 0 2 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0 : (G 2 0)*DK =
    1+PX+2*PX ^ 2+PX ^ 3 - PX ^ 5 - 4*PX ^ 6 - 3*PX ^ 7 - 5*PX ^ 8 - 3*PX ^ 9 - PX ^ 10+4*PX ^ 12+3*PX ^ 13+5*PX ^ 14+5*PX ^ 15+3*PX ^ 16+4*PX ^ 17 - PX ^ 19 - 3*PX ^ 20 - 5*PX ^ 21 - 3*PX ^ 22 - 4*PX ^ 23 - PX ^ 24+PX ^ 26+2*PX ^ 27+PX ^ 28+PX ^ 29:=by
  refine clear1 2 0 (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_3 : (G 2 3)*DK =
    1+PX+5*PX ^ 2+4*PX ^ 3+12*PX ^ 4+8*PX ^ 5+18*PX ^ 6+10*PX ^ 7+18*PX ^ 8+7*PX ^ 9+11*PX ^ 10 - PX ^ 11+PX ^ 12 - 11*PX ^ 13 - 7*PX ^ 14 - 18*PX ^ 15 - 10*PX ^ 16 - 18*PX ^ 17 - 8*PX ^ 18 - 12*PX ^ 19 - 4*PX ^ 20 - 5*PX ^ 21 - PX ^ 22 - PX ^ 23:=by
  refine clear1 2 3 (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_1_4_0 : (G 2 1*G 4 0)*DK =
    1+PX+3*PX ^ 2+2*PX ^ 3+4*PX ^ 4+2*PX ^ 5+2*PX ^ 6 - 2*PX ^ 8 - 3*PX ^ 9 - 5*PX ^ 10 - 5*PX ^ 11 - 5*PX ^ 12 - 5*PX ^ 13 - 3*PX ^ 14 - 2*PX ^ 15+2*PX ^ 17+2*PX ^ 18+4*PX ^ 19+2*PX ^ 20+3*PX ^ 21+PX ^ 22+PX ^ 23:=by
  refine clear2 2 1 4 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_3_0_6_0 : (G 3 0*G 6 0)*DK =
    1+PX+PX ^ 2+PX ^ 3 - PX ^ 4 - PX ^ 5 - 2*PX ^ 6 - 2*PX ^ 7 - PX ^ 8 - 2*PX ^ 9+2*PX ^ 13+PX ^ 14+2*PX ^ 15+2*PX ^ 16+PX ^ 17+PX ^ 18 - PX ^ 19 - PX ^ 20 - PX ^ 21 - PX ^ 22:=by
  refine clear2 3 0 6 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_6_0 : (G 6 0)*DK =
    1+PX+PX ^ 2 - 2*PX ^ 4 - 2*PX ^ 5 - 3*PX ^ 6 - PX ^ 7+2*PX ^ 10+PX ^ 11+2*PX ^ 12+2*PX ^ 13+PX ^ 14+2*PX ^ 15 - PX ^ 18 - 3*PX ^ 19 - 2*PX ^ 20 - 2*PX ^ 21+PX ^ 23+PX ^ 24+PX ^ 25:=by
  refine clear1 6 0 (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_3_0_6_0_9_0 : (G 3 0*G 6 0*G 9 0)*DK =
    1+PX+PX ^ 2+PX ^ 3 - PX ^ 4 - PX ^ 5 - 2*PX ^ 6 - 2*PX ^ 7 - PX ^ 8 - PX ^ 9+PX ^ 10+PX ^ 11+PX ^ 12+PX ^ 13:=by
  refine clear3 3 0 6 0 9 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_3_2_9_0 : (G 3 2*G 9 0)*DK =
    1+PX+PX ^ 2+3*PX ^ 3+PX ^ 4+PX ^ 5+2*PX ^ 6 - 2*PX ^ 7 - PX ^ 8 - PX ^ 9 - 3*PX ^ 10 - PX ^ 11 - PX ^ 12 - PX ^ 13:=by
  refine clear2 3 2 9 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_3_0_4_0 : (G 1 0*G 3 0*G 4 0)*DK =
    1+2*PX+3*PX ^ 2+4*PX ^ 3+4*PX ^ 4+4*PX ^ 5+2*PX ^ 6 - 2*PX ^ 8 - 5*PX ^ 9 - 6*PX ^ 10 - 7*PX ^ 11 - 7*PX ^ 12 - 6*PX ^ 13 - 5*PX ^ 14 - 2*PX ^ 15+2*PX ^ 17+4*PX ^ 18+4*PX ^ 19+4*PX ^ 20+3*PX ^ 21+2*PX ^ 22+PX ^ 23:=by
  refine clear3 1 0 3 0 4 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_6_1 : (G 2 0*G 6 1)*DK =
    1+PX+2*PX ^ 2+PX ^ 3 - PX ^ 5 - 2*PX ^ 6 - PX ^ 7 - PX ^ 8 - PX ^ 9 - PX ^ 10 - 2*PX ^ 11 - PX ^ 12+PX ^ 14+2*PX ^ 15+PX ^ 16+PX ^ 17:=by
  refine clear2 2 0 6 1 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_1_6_0 : (G 2 1*G 6 0)*DK =
    1+PX+3*PX ^ 2+2*PX ^ 3+3*PX ^ 4+PX ^ 5 - PX ^ 7 - 3*PX ^ 8 - 3*PX ^ 9 - 4*PX ^ 10 - 4*PX ^ 11 - 3*PX ^ 12 - 3*PX ^ 13 - PX ^ 14+PX ^ 16+3*PX ^ 17+2*PX ^ 18+3*PX ^ 19+PX ^ 20+PX ^ 21:=by
  refine clear2 2 1 6 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_6_0 : (G 2 0*G 6 0)*DK =
    1+PX+2*PX ^ 2+PX ^ 3 - PX ^ 5 - 3*PX ^ 6 - 2*PX ^ 7 - 3*PX ^ 8 - 2*PX ^ 9 - PX ^ 10 - PX ^ 11+PX ^ 12+PX ^ 13+2*PX ^ 14+3*PX ^ 15+2*PX ^ 16+3*PX ^ 17+PX ^ 18 - PX ^ 20 - 2*PX ^ 21 - PX ^ 22 - PX ^ 23:=by
  refine clear2 2 0 6 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_0_3_1_6_0 : (G 2 0*G 3 0*G 3 1*G 6 0)*DK =
    1+PX+2*PX ^ 2+4*PX ^ 3+3*PX ^ 4+5*PX ^ 5+6*PX ^ 6+4*PX ^ 7+6*PX ^ 8+5*PX ^ 9+3*PX ^ 10+4*PX ^ 11+2*PX ^ 12+PX ^ 13+PX ^ 14:=by
  refine clear4 2 0 3 0 3 1 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_0_3_0_6_1 : (G 2 0*G 3 0*G 3 0*G 6 1)*DK =
    1+PX+2*PX ^ 2+3*PX ^ 3+2*PX ^ 4+3*PX ^ 5+3*PX ^ 6+2*PX ^ 7+3*PX ^ 8+2*PX ^ 9+PX ^ 10+PX ^ 11:=by
  refine clear4 2 0 3 0 3 0 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_1_3_0_3_0_6_0 : (G 2 1*G 3 0*G 3 0*G 6 0)*DK =
    1+PX+3*PX ^ 2+4*PX ^ 3+5*PX ^ 4+7*PX ^ 5+7*PX ^ 6+8*PX ^ 7+8*PX ^ 8+7*PX ^ 9+7*PX ^ 10+5*PX ^ 11+4*PX ^ 12+3*PX ^ 13+PX ^ 14+PX ^ 15:=by
  refine clear4 2 1 3 0 3 0 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_0_3_0_6_0 : (G 2 0*G 3 0*G 3 0*G 6 0)*DK =
    1+PX+2*PX ^ 2+3*PX ^ 3+2*PX ^ 4+3*PX ^ 5+2*PX ^ 6+PX ^ 7+PX ^ 8 - PX ^ 9 - PX ^ 10 - 2*PX ^ 11 - 3*PX ^ 12 - 2*PX ^ 13 - 3*PX ^ 14 - 2*PX ^ 15 - PX ^ 16 - PX ^ 17:=by
  refine clear4 2 0 3 0 3 0 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_3_0_6_0 : (G 1 0*G 3 0*G 6 0)*DK =
    1+2*PX+3*PX ^ 2+4*PX ^ 3+3*PX ^ 4+2*PX ^ 5 - 2*PX ^ 7 - 3*PX ^ 8 - 5*PX ^ 9 - 5*PX ^ 10 - 5*PX ^ 11 - 5*PX ^ 12 - 3*PX ^ 13 - 2*PX ^ 14+2*PX ^ 16+3*PX ^ 17+4*PX ^ 18+3*PX ^ 19+2*PX ^ 20+PX ^ 21:=by
  refine clear3 1 0 3 0 6 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_3_0_4_0_6_0 : (G 1 0*G 3 0*G 4 0*G 6 0)*DK =
    1+2*PX+3*PX ^ 2+4*PX ^ 3+4*PX ^ 4+4*PX ^ 5+3*PX ^ 6+2*PX ^ 7+PX ^ 8 - PX ^ 9 - 2*PX ^ 10 - 3*PX ^ 11 - 4*PX ^ 12 - 4*PX ^ 13 - 4*PX ^ 14 - 3*PX ^ 15 - 2*PX ^ 16 - PX ^ 17:=by
  refine clear4 1 0 3 0 4 0 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_0 : (G 2 0*G 3 0)*DK =
    1+PX+2*PX ^ 2+2*PX ^ 3+PX ^ 4+PX ^ 5 - 2*PX ^ 6 - 2*PX ^ 7 - 4*PX ^ 8 - 5*PX ^ 9 - 3*PX ^ 10 - 4*PX ^ 11 - PX ^ 12+PX ^ 14+4*PX ^ 15+3*PX ^ 16+5*PX ^ 17+4*PX ^ 18+2*PX ^ 19+2*PX ^ 20 - PX ^ 21 - PX ^ 22 - 2*PX ^ 23 - 2*PX ^ 24 - PX ^ 25 - PX ^ 26:=by
  refine clear2 2 0 3 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_2_3_0 : (G 2 2*G 3 0)*DK =
    1+PX+4*PX ^ 2+4*PX ^ 3+8*PX ^ 4+8*PX ^ 5+10*PX ^ 6+10*PX ^ 7+8*PX ^ 8+7*PX ^ 9+3*PX ^ 10 - 3*PX ^ 12 - 7*PX ^ 13 - 8*PX ^ 14 - 10*PX ^ 15 - 10*PX ^ 16 - 8*PX ^ 17 - 8*PX ^ 18 - 4*PX ^ 19 - 4*PX ^ 20 - PX ^ 21 - PX ^ 22:=by
  refine clear2 2 2 3 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_1_3_0 : (G 2 1*G 3 0)*DK =
    1+PX+3*PX ^ 2+3*PX ^ 3+4*PX ^ 4+4*PX ^ 5+2*PX ^ 6+2*PX ^ 7 - 2*PX ^ 8 - 3*PX ^ 9 - 5*PX ^ 10 - 7*PX ^ 11 - 6*PX ^ 12 - 7*PX ^ 13 - 5*PX ^ 14 - 3*PX ^ 15 - 2*PX ^ 16+2*PX ^ 17+2*PX ^ 18+4*PX ^ 19+4*PX ^ 20+3*PX ^ 21+3*PX ^ 22+PX ^ 23+PX ^ 24:=by
  refine clear2 2 1 3 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_4_0_6_1 : (G 2 0*G 4 0*G 6 1)*DK =
    1+PX+2*PX ^ 2+PX ^ 3+PX ^ 4 - PX ^ 9 - PX ^ 10 - 2*PX ^ 11 - PX ^ 12 - PX ^ 13:=by
  refine clear3 2 0 4 0 6 1 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_4_1_6_0 : (G 2 0*G 4 1*G 6 0)*DK =
    1+PX+2*PX ^ 2+PX ^ 3+2*PX ^ 4+PX ^ 5+PX ^ 6 - PX ^ 9 - PX ^ 10 - 2*PX ^ 11 - PX ^ 12 - 2*PX ^ 13 - PX ^ 14 - PX ^ 15:=by
  refine clear3 2 0 4 1 6 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_4_0_6_0 : (G 2 0*G 4 0*G 6 0)*DK =
    1+PX+2*PX ^ 2+PX ^ 3+PX ^ 4 - PX ^ 6 - PX ^ 7 - 2*PX ^ 8 - 2*PX ^ 9 - 2*PX ^ 10 - 2*PX ^ 11 - PX ^ 12 - PX ^ 13+PX ^ 15+PX ^ 16+2*PX ^ 17+PX ^ 18+PX ^ 19:=by
  refine clear3 2 0 4 0 6 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_3_1_4_0_6_0 : (G 3 1*G 4 0*G 6 0)*DK =
    1+PX+PX ^ 2+2*PX ^ 3+PX ^ 4+PX ^ 5+PX ^ 6 - PX ^ 9 - PX ^ 10 - PX ^ 11 - 2*PX ^ 12 - PX ^ 13 - PX ^ 14 - PX ^ 15:=by
  refine clear3 3 1 4 0 6 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_3_0_4_1_6_0 : (G 3 0*G 4 1*G 6 0)*DK =
    1+PX+PX ^ 2+PX ^ 3+PX ^ 4+PX ^ 5 - PX ^ 9 - PX ^ 10 - PX ^ 11 - PX ^ 12 - PX ^ 13 - PX ^ 14:=by
  refine clear3 3 0 4 1 6 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_3_0_4_0_6_1 : (G 3 0*G 4 0*G 6 1)*DK =
    1+PX+PX ^ 2+PX ^ 3 - PX ^ 9 - PX ^ 10 - PX ^ 11 - PX ^ 12:=by
  refine clear3 3 0 4 0 6 1 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_3_0_4_0_6_0 : (G 3 0*G 4 0*G 6 0)*DK =
    1+PX+PX ^ 2+PX ^ 3 - PX ^ 6 - PX ^ 7 - PX ^ 8 - 2*PX ^ 9 - PX ^ 10 - PX ^ 11 - PX ^ 12+PX ^ 15+PX ^ 16+PX ^ 17+PX ^ 18:=by
  refine clear3 3 0 4 0 6 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_1 : (G 2 0*G 3 1)*DK =
    1+PX+2*PX ^ 2+3*PX ^ 3+2*PX ^ 4+3*PX ^ 5+PX ^ 6 - PX ^ 8 - 4*PX ^ 9 - 3*PX ^ 10 - 5*PX ^ 11 - 5*PX ^ 12 - 3*PX ^ 13 - 4*PX ^ 14 - PX ^ 15+PX ^ 17+3*PX ^ 18+2*PX ^ 19+3*PX ^ 20+2*PX ^ 21+PX ^ 22+PX ^ 23:=by
  refine clear2 2 0 3 1 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_2_0_3_1 : (G 2 0*G 2 0*G 3 1)*DK =
    1+PX+3*PX ^ 2+4*PX ^ 3+5*PX ^ 4+7*PX ^ 5+6*PX ^ 6+7*PX ^ 7+5*PX ^ 8+3*PX ^ 9+2*PX ^ 10 - 2*PX ^ 11 - 3*PX ^ 12 - 5*PX ^ 13 - 7*PX ^ 14 - 6*PX ^ 15 - 7*PX ^ 16 - 5*PX ^ 17 - 4*PX ^ 18 - 3*PX ^ 19 - PX ^ 20 - PX ^ 21:=by
  refine clear3 2 0 2 0 3 1 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_2_1_3_0 : (G 2 0*G 2 1*G 3 0)*DK =
    1+PX+4*PX ^ 2+4*PX ^ 3+8*PX ^ 4+8*PX ^ 5+10*PX ^ 6+10*PX ^ 7+8*PX ^ 8+7*PX ^ 9+3*PX ^ 10 - 3*PX ^ 12 - 7*PX ^ 13 - 8*PX ^ 14 - 10*PX ^ 15 - 10*PX ^ 16 - 8*PX ^ 17 - 8*PX ^ 18 - 4*PX ^ 19 - 4*PX ^ 20 - PX ^ 21 - PX ^ 22:=by
  refine clear3 2 0 2 1 3 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_3 : (G 2 0*G 3 3)*DK =
    1+PX+2*PX ^ 2+5*PX ^ 3+4*PX ^ 4+7*PX ^ 5+10*PX ^ 6+7*PX ^ 7+11*PX ^ 8+11*PX ^ 9+7*PX ^ 10+10*PX ^ 11+7*PX ^ 12+4*PX ^ 13+5*PX ^ 14+2*PX ^ 15+PX ^ 16+PX ^ 17:=by
  refine clear2 2 0 3 3 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_1_3_2 : (G 2 1*G 3 2)*DK =
    1+PX+3*PX ^ 2+5*PX ^ 3+6*PX ^ 4+10*PX ^ 5+11*PX ^ 6+13*PX ^ 7+15*PX ^ 8+14*PX ^ 9+15*PX ^ 10+13*PX ^ 11+11*PX ^ 12+10*PX ^ 13+6*PX ^ 14+5*PX ^ 15+3*PX ^ 16+PX ^ 17+PX ^ 18:=by
  refine clear2 2 1 3 2 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_1_3_1 : (G 2 1*G 3 1)*DK =
    1+PX+3*PX ^ 2+4*PX ^ 3+5*PX ^ 4+7*PX ^ 5+6*PX ^ 6+7*PX ^ 7+5*PX ^ 8+3*PX ^ 9+2*PX ^ 10 - 2*PX ^ 11 - 3*PX ^ 12 - 5*PX ^ 13 - 7*PX ^ 14 - 6*PX ^ 15 - 7*PX ^ 16 - 5*PX ^ 17 - 4*PX ^ 18 - 3*PX ^ 19 - PX ^ 20 - PX ^ 21:=by
  refine clear2 2 1 3 1 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_2_3_1 : (G 2 2*G 3 1)*DK =
    1+PX+4*PX ^ 2+5*PX ^ 3+9*PX ^ 4+12*PX ^ 5+15*PX ^ 6+19*PX ^ 7+20*PX ^ 8+22*PX ^ 9+22*PX ^ 10+20*PX ^ 11+19*PX ^ 12+15*PX ^ 13+12*PX ^ 14+9*PX ^ 15+5*PX ^ 16+4*PX ^ 17+PX ^ 18+PX ^ 19:=by
  refine clear2 2 2 3 1 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_3_3_0 : (G 2 3*G 3 0)*DK =
    1+PX+5*PX ^ 2+5*PX ^ 3+13*PX ^ 4+13*PX ^ 5+23*PX ^ 6+23*PX ^ 7+31*PX ^ 8+30*PX ^ 9+34*PX ^ 10+30*PX ^ 11+31*PX ^ 12+23*PX ^ 13+23*PX ^ 14+13*PX ^ 15+13*PX ^ 16+5*PX ^ 17+5*PX ^ 18+PX ^ 19+PX ^ 20:=by
  refine clear2 2 3 3 0 (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_1_3_0_3_1 : (G 2 1*G 3 0*G 3 1)*DK =
    1+PX+3*PX ^ 2+5*PX ^ 3+6*PX ^ 4+10*PX ^ 5+11*PX ^ 6+13*PX ^ 7+15*PX ^ 8+14*PX ^ 9+15*PX ^ 10+13*PX ^ 11+11*PX ^ 12+10*PX ^ 13+6*PX ^ 14+5*PX ^ 15+3*PX ^ 16+PX ^ 17+PX ^ 18:=by
  refine clear3 2 1 3 0 3 1 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_0_3_2 : (G 2 0*G 3 0*G 3 2)*DK =
    1+PX+2*PX ^ 2+5*PX ^ 3+4*PX ^ 4+7*PX ^ 5+10*PX ^ 6+7*PX ^ 7+11*PX ^ 8+11*PX ^ 9+7*PX ^ 10+10*PX ^ 11+7*PX ^ 12+4*PX ^ 13+5*PX ^ 14+2*PX ^ 15+PX ^ 16+PX ^ 17:=by
  refine clear3 2 0 3 0 3 2 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_0_3_1 : (G 2 0*G 3 0*G 3 1)*DK =
    1+PX+2*PX ^ 2+4*PX ^ 3+3*PX ^ 4+5*PX ^ 5+5*PX ^ 6+3*PX ^ 7+4*PX ^ 8+PX ^ 9 - PX ^ 11 - 4*PX ^ 12 - 3*PX ^ 13 - 5*PX ^ 14 - 5*PX ^ 15 - 3*PX ^ 16 - 4*PX ^ 17 - 2*PX ^ 18 - PX ^ 19 - PX ^ 20:=by
  refine clear3 2 0 3 0 3 1 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_0_3_0 : (G 1 0*G 2 0*G 3 0)*DK =
    1+2*PX+4*PX ^ 2+6*PX ^ 3+7*PX ^ 4+8*PX ^ 5+6*PX ^ 6+4*PX ^ 7 - 5*PX ^ 9 - 8*PX ^ 10 - 12*PX ^ 11 - 13*PX ^ 12 - 13*PX ^ 13 - 12*PX ^ 14 - 8*PX ^ 15 - 5*PX ^ 16+4*PX ^ 18+6*PX ^ 19+8*PX ^ 20+7*PX ^ 21+6*PX ^ 22+4*PX ^ 23+2*PX ^ 24+PX ^ 25:=by
  refine clear3 1 0 2 0 3 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_1_3_0 : (G 1 0*G 2 1*G 3 0)*DK =
    1+2*PX+5*PX ^ 2+8*PX ^ 3+12*PX ^ 4+16*PX ^ 5+18*PX ^ 6+20*PX ^ 7+18*PX ^ 8+15*PX ^ 9+10*PX ^ 10+3*PX ^ 11 - 3*PX ^ 12 - 10*PX ^ 13 - 15*PX ^ 14 - 18*PX ^ 15 - 20*PX ^ 16 - 18*PX ^ 17 - 16*PX ^ 18 - 12*PX ^ 19 - 8*PX ^ 20 - 5*PX ^ 21 - 2*PX ^ 22 - PX ^ 23:=by
  refine clear3 1 0 2 1 3 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_1_2_1_3_0 : (G 1 1*G 2 1*G 3 0)*DK =
    1+3*PX+8*PX ^ 2+16*PX ^ 3+28*PX ^ 4+44*PX ^ 5+62*PX ^ 6+82*PX ^ 7+100*PX ^ 8+115*PX ^ 9+125*PX ^ 10+128*PX ^ 11+125*PX ^ 12+115*PX ^ 13+100*PX ^ 14+82*PX ^ 15+62*PX ^ 16+44*PX ^ 17+28*PX ^ 18+16*PX ^ 19+8*PX ^ 20+3*PX ^ 21+PX ^ 22:=by
  refine clear3 1 1 2 1 3 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_1_2_0_3_0 : (G 1 1*G 2 0*G 3 0)*DK =
    1+3*PX+7*PX ^ 2+13*PX ^ 3+20*PX ^ 4+28*PX ^ 5+34*PX ^ 6+38*PX ^ 7+38*PX ^ 8+33*PX ^ 9+25*PX ^ 10+13*PX ^ 11 - 13*PX ^ 13 - 25*PX ^ 14 - 33*PX ^ 15 - 38*PX ^ 16 - 38*PX ^ 17 - 34*PX ^ 18 - 28*PX ^ 19 - 20*PX ^ 20 - 13*PX ^ 21 - 7*PX ^ 22 - 3*PX ^ 23 - PX ^ 24:=by
  refine clear3 1 1 2 0 3 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_2_3_0 : (G 1 0*G 2 2*G 3 0)*DK =
    1+2*PX+6*PX ^ 2+10*PX ^ 3+18*PX ^ 4+26*PX ^ 5+36*PX ^ 6+46*PX ^ 7+54*PX ^ 8+61*PX ^ 9+64*PX ^ 10+64*PX ^ 11+61*PX ^ 12+54*PX ^ 13+46*PX ^ 14+36*PX ^ 15+26*PX ^ 16+18*PX ^ 17+10*PX ^ 18+6*PX ^ 19+2*PX ^ 20+PX ^ 21:=by
  refine clear3 1 0 2 2 3 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_0_4_0 : (G 1 0*G 2 0*G 4 0)*DK =
    1+2*PX+4*PX ^ 2+5*PX ^ 3+6*PX ^ 4+6*PX ^ 5+4*PX ^ 6+2*PX ^ 7 - 2*PX ^ 8 - 5*PX ^ 9 - 8*PX ^ 10 - 10*PX ^ 11 - 10*PX ^ 12 - 10*PX ^ 13 - 8*PX ^ 14 - 5*PX ^ 15 - 2*PX ^ 16+2*PX ^ 17+4*PX ^ 18+6*PX ^ 19+6*PX ^ 20+5*PX ^ 21+4*PX ^ 22+2*PX ^ 23+PX ^ 24:=by
  refine clear3 1 0 2 0 4 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_1_2_0_3_0_3_0 : (G 1 1*G 2 0*G 3 0*G 3 0)*DK =
    1+3*PX+7*PX ^ 2+14*PX ^ 3+23*PX ^ 4+35*PX ^ 5+48*PX ^ 6+61*PX ^ 7+73*PX ^ 8+81*PX ^ 9+86*PX ^ 10+86*PX ^ 11+81*PX ^ 12+73*PX ^ 13+61*PX ^ 14+48*PX ^ 15+35*PX ^ 16+23*PX ^ 17+14*PX ^ 18+7*PX ^ 19+3*PX ^ 20+PX ^ 21:=by
  refine clear4 1 1 2 0 3 0 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_0_3_1 : (G 1 0*G 2 0*G 3 1)*DK =
    1+2*PX+4*PX ^ 2+7*PX ^ 3+9*PX ^ 4+12*PX ^ 5+13*PX ^ 6+13*PX ^ 7+12*PX ^ 8+8*PX ^ 9+5*PX ^ 10 - 5*PX ^ 12 - 8*PX ^ 13 - 12*PX ^ 14 - 13*PX ^ 15 - 13*PX ^ 16 - 12*PX ^ 17 - 9*PX ^ 18 - 7*PX ^ 19 - 4*PX ^ 20 - 2*PX ^ 21 - PX ^ 22:=by
  refine clear3 1 0 2 0 3 1 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_0_3_1_4_0 : (G 1 0*G 2 0*G 3 1*G 4 0)*DK =
    1+2*PX+4*PX ^ 2+7*PX ^ 3+10*PX ^ 4+14*PX ^ 5+17*PX ^ 6+20*PX ^ 7+22*PX ^ 8+22*PX ^ 9+22*PX ^ 10+20*PX ^ 11+17*PX ^ 12+14*PX ^ 13+10*PX ^ 14+7*PX ^ 15+4*PX ^ 16+2*PX ^ 17+PX ^ 18:=by
  refine clear4 1 0 2 0 3 1 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_0_3_2 : (G 1 0*G 2 0*G 3 2)*DK =
    1+2*PX+4*PX ^ 2+8*PX ^ 3+11*PX ^ 4+16*PX ^ 5+21*PX ^ 6+24*PX ^ 7+28*PX ^ 8+29*PX ^ 9+29*PX ^ 10+28*PX ^ 11+24*PX ^ 12+21*PX ^ 13+16*PX ^ 14+11*PX ^ 15+8*PX ^ 16+4*PX ^ 17+2*PX ^ 18+PX ^ 19:=by
  refine clear3 1 0 2 0 3 2 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_1_0_2_1_3_1 : (G 1 0*G 2 1*G 3 1)*DK =
    1+2*PX+5*PX ^ 2+9*PX ^ 3+14*PX ^ 4+21*PX ^ 5+27*PX ^ 6+34*PX ^ 7+39*PX ^ 8+42*PX ^ 9+44*PX ^ 10+42*PX ^ 11+39*PX ^ 12+34*PX ^ 13+27*PX ^ 14+21*PX ^ 15+14*PX ^ 16+9*PX ^ 17+5*PX ^ 18+2*PX ^ 19+PX ^ 20:=by
  refine clear3 1 0 2 1 3 1 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma g_clear_2_0_3_2_4_0 : (G 2 0*G 3 2*G 4 0)*DK =
    1+PX+2*PX ^ 2+4*PX ^ 3+4*PX ^ 4+6*PX ^ 5+7*PX ^ 6+7*PX ^ 7+8*PX ^ 8+7*PX ^ 9+7*PX ^ 10+6*PX ^ 11+4*PX ^ 12+4*PX ^ 13+2*PX ^ 14+PX ^ 15+PX ^ 16:=by
  refine clear3 2 0 3 2 4 0 (by norm_num) (by norm_num) (by norm_num) DK _ ?_
  rw [DK,DK_expanded];ring
private lemma mul_U_R1_DK : U_R1*DK =
    1+PX+PX ^ 2 - 2*PX ^ 4 - 2*PX ^ 5 - 4*PX ^ 6 - 2*PX ^ 7 - PX ^ 8+4*PX ^ 10+3*PX ^ 11+5*PX ^ 12+3*PX ^ 13+PX ^ 14+2*PX ^ 15 - 2*PX ^ 16 - PX ^ 17 - 3*PX ^ 18 - 5*PX ^ 19 - 3*PX ^ 20 - 4*PX ^ 21+PX ^ 23+2*PX ^ 24+4*PX ^ 25+2*PX ^ 26+2*PX ^ 27 - PX ^ 29 - PX ^ 30 - PX ^ 31:=by
  rw [U_R1,one_mul,DK,DK_expanded]
private lemma mul_U_R2_DK : U_R2*DK =
    PX+2*PX ^ 2+3*PX ^ 3+3*PX ^ 4+PX ^ 5 - PX ^ 6 - 5*PX ^ 7 - 7*PX ^ 8 - 8*PX ^ 9 - 8*PX ^ 10 - 4*PX ^ 11 - PX ^ 12+4*PX ^ 13+7*PX ^ 14+8*PX ^ 15+10*PX ^ 16+8*PX ^ 17+7*PX ^ 18+4*PX ^ 19 - PX ^ 20 - 4*PX ^ 21 - 8*PX ^ 22 - 8*PX ^ 23 - 7*PX ^ 24 - 5*PX ^ 25 - PX ^ 26+PX ^ 27+3*PX ^ 28+3*PX ^ 29+2*PX ^ 30+PX ^ 31:=by
  have h_dist : U_R2*DK =
      PX*((G 1 0)*DK):=by
    dsimp only [U_R2];ring
  rw [h_dist,g_clear_1_0];ring
private lemma mul_U_R3_DK : U_R3*DK =
    4*PX ^ 3+10*PX ^ 4+27*PX ^ 5+47*PX ^ 6+85*PX ^ 7+122*PX ^ 8+179*PX ^ 9+225*PX ^ 10+286*PX ^ 11+322*PX ^ 12+364*PX ^ 13+373*PX ^ 14+379*PX ^ 15+351*PX ^ 16+321*PX ^ 17+264*PX ^ 18+216*PX ^ 19+152*PX ^ 20+109*PX ^ 21+59*PX ^ 22+32*PX ^ 23+6*PX ^ 24 - 4*PX ^ 25 - 11*PX ^ 26 - 11*PX ^ 27 - 9*PX ^ 28 - 6*PX ^ 29 - 3*PX ^ 30 - PX ^ 31:=by
  have h_dist : U_R3*DK =
      2*PX ^ 5*((G 1 0*G 2 3)*DK)+PX ^ 3*((G 1 1*G 2 2)*DK)+PX ^ 3*((G 1 0*G 2 2)*DK)+PX ^ 6*((G 2 0*G 3 2)*DK)+PX ^ 4*((G 1 0*G 3 2)*DK)+PX ^ 5*((G 1 1*G 3 1)*DK)+PX ^ 3*((G 1 0*G 3 0)*DK)+PX ^ 3*((G 1 0*G 2 0)*DK):=by
    dsimp only [U_R3];ring
  rw [h_dist,g_clear_1_0_2_0,g_clear_1_0_2_2,g_clear_1_0_2_3,g_clear_1_0_3_0,g_clear_1_0_3_2,g_clear_1_1_2_2,g_clear_1_1_3_1,g_clear_2_0_3_2];ring
private lemma mul_U_R4_DK : U_R4*DK =
    2*PX ^ 2+2*PX ^ 3+6*PX ^ 4+4*PX ^ 5+9*PX ^ 6+5*PX ^ 7+10*PX ^ 8+5*PX ^ 9+11*PX ^ 10+4*PX ^ 11+12*PX ^ 12+2*PX ^ 13+10*PX ^ 14 - 3*PX ^ 15+3*PX ^ 16 - 8*PX ^ 17 - 4*PX ^ 18 - 12*PX ^ 19 - 8*PX ^ 20 - 15*PX ^ 21 - 9*PX ^ 22 - 14*PX ^ 23 - 6*PX ^ 24 - 8*PX ^ 25 - 2*PX ^ 26 - PX ^ 27+PX ^ 28+2*PX ^ 29+PX ^ 30+PX ^ 31:=by
  have h_dist : U_R4*DK =
      PX ^ 2*((G 2 0)*DK)+PX ^ 4*((G 2 3)*DK)+PX ^ 2*((G 2 1*G 4 0)*DK):=by
    dsimp only [U_R4];ring
  rw [h_dist,g_clear_2_0,g_clear_2_1_4_0,g_clear_2_3];ring
private lemma mul_U_R5_DK : U_R5*DK =
    PX ^ 3+PX ^ 4+PX ^ 5+3*PX ^ 6+PX ^ 7+PX ^ 8+2*PX ^ 9 - 2*PX ^ 10 - PX ^ 11 - PX ^ 12 - 3*PX ^ 13 - PX ^ 14+PX ^ 17+4*PX ^ 18+2*PX ^ 19+2*PX ^ 20+3*PX ^ 21 - 3*PX ^ 22 - 2*PX ^ 23 - 3*PX ^ 24 - 5*PX ^ 25 - 2*PX ^ 26 - 2*PX ^ 27+PX ^ 29+PX ^ 30+PX ^ 31:=by
  have h_dist : U_R5*DK =
      PX ^ 3*((G 3 0*G 6 0)*DK)+PX ^ 6*((G 6 0)*DK)+PX ^ 9*((G 3 0*G 6 0*G 9 0)*DK)+PX ^ 6*((G 3 2*G 9 0)*DK)+PX ^ 12*((G 3 2*G 9 0)*DK):=by
    dsimp only [U_R5];ring
  rw [h_dist,g_clear_3_0_6_0,g_clear_3_0_6_0_9_0,g_clear_3_2_9_0,g_clear_6_0];ring
private lemma mul_U_R6_DK : U_R6*DK =
    4*PX ^ 4+8*PX ^ 5+13*PX ^ 6+22*PX ^ 7+27*PX ^ 8+32*PX ^ 9+42*PX ^ 10+45*PX ^ 11+49*PX ^ 12+62*PX ^ 13+65*PX ^ 14+72*PX ^ 15+87*PX ^ 16+85*PX ^ 17+87*PX ^ 18+94*PX ^ 19+82*PX ^ 20+77*PX ^ 21+71*PX ^ 22+51*PX ^ 23+39*PX ^ 24+27*PX ^ 25+12*PX ^ 26+5*PX ^ 27 - 3*PX ^ 29 - 2*PX ^ 30 - PX ^ 31:=by
  have h_dist : U_R6*DK =
      3*PX ^ 4*((G 1 0*G 3 0)*DK)+PX ^ 8*((G 1 0*G 3 0*G 4 0)*DK)+PX ^ 4*((G 2 0*G 6 1)*DK)+PX ^ 4*((G 2 1*G 6 0)*DK) - PX ^ 4*((G 2 0*G 6 0)*DK)+PX ^ 5*((G 2 0*G 6 1)*DK)+PX ^ 5*((G 2 1*G 6 0)*DK) - PX ^ 5*((G 2 0*G 6 0)*DK)+PX ^ 7*((G 2 0*G 6 1)*DK)+PX ^ 7*((G 2 1*G 6 0)*DK) - PX ^ 7*((G 2 0*G 6 0)*DK)+PX ^ 8*((G 2 0*G 6 1)*DK)+PX ^ 8*((G 2 1*G 6 0)*DK)+2*PX ^ 7*((G 2 0*G 3 0*G 3 1*G 6 0)*DK)+2*PX ^ 7*((G 2 0*G 3 0*G 3 0*G 6 1)*DK)+2*PX ^ 7*((G 2 1*G 3 0*G 3 0*G 6 0)*DK) - 3*PX ^ 7*((G 2 0*G 3 0*G 3 0*G 6 0)*DK)+2*PX ^ 8*((G 2 0*G 3 0*G 3 1*G 6 0)*DK)+2*PX ^ 8*((G 2 0*G 3 0*G 3 0*G 6 1)*DK)+2*PX ^ 8*((G 2 1*G 3 0*G 3 0*G 6 0)*DK) - 2*PX ^ 8*((G 2 0*G 3 0*G 3 0*G 6 0)*DK)+2*PX ^ 10*((G 2 0*G 3 0*G 3 1*G 6 0)*DK)+2*PX ^ 10*((G 2 0*G 3 0*G 3 0*G 6 1)*DK)+2*PX ^ 10*((G 2 1*G 3 0*G 3 0*G 6 0)*DK) - 2*PX ^ 10*((G 2 0*G 3 0*G 3 0*G 6 0)*DK)+2*PX ^ 11*((G 2 0*G 3 0*G 3 1*G 6 0)*DK)+2*PX ^ 11*((G 2 0*G 3 0*G 3 0*G 6 1)*DK)+2*PX ^ 11*((G 2 1*G 3 0*G 3 0*G 6 0)*DK) - PX ^ 11*((G 2 0*G 3 0*G 3 0*G 6 0)*DK)+PX ^ 7*((G 1 0*G 3 0*G 6 0)*DK)+PX ^ 10*((G 1 0*G 3 0*G 6 0)*DK)+PX ^ 10*((G 1 0*G 3 0*G 4 0*G 6 0)*DK)+PX ^ 13*((G 1 0*G 3 0*G 4 0*G 6 0)*DK):=by
    dsimp only [M0_R6,M1_R6,M2_R6,M3_R6,U_R6];ring
  rw [h_dist,g_clear_1_0_3_0,g_clear_1_0_3_0_4_0,g_clear_1_0_3_0_4_0_6_0,g_clear_1_0_3_0_6_0,g_clear_2_0_3_0_3_0_6_0,g_clear_2_0_3_0_3_0_6_1,g_clear_2_0_3_0_3_1_6_0,g_clear_2_0_6_0,g_clear_2_0_6_1,g_clear_2_1_3_0_3_0_6_0,g_clear_2_1_6_0];ring
private lemma mul_U_R7_DK : U_R7*DK =
    6*PX ^ 5+6*PX ^ 6+19*PX ^ 7+28*PX ^ 8+41*PX ^ 9+57*PX ^ 10+81*PX ^ 11+88*PX ^ 12+115*PX ^ 13+133*PX ^ 14+137*PX ^ 15+153*PX ^ 16+166*PX ^ 17+141*PX ^ 18+154*PX ^ 19+137*PX ^ 20+108*PX ^ 21+105*PX ^ 22+81*PX ^ 23+53*PX ^ 24+48*PX ^ 25+26*PX ^ 26+14*PX ^ 27+9*PX ^ 28+2*PX ^ 29:=by
  have h_dist : U_R7*DK =
      PX ^ 5*((G 2 0*G 3 0)*DK)+PX ^ 5*((G 2 2*G 3 0)*DK)+2*PX ^ 5*((G 2 1*G 3 0)*DK)+PX ^ 8*((G 2 0*G 6 1)*DK)+PX ^ 11*((G 2 0*G 6 1)*DK)+PX ^ 5*((G 2 0*G 4 0*G 6 1)*DK)+PX ^ 5*((G 2 0*G 4 1*G 6 0)*DK) - PX ^ 5*((G 2 0*G 4 0*G 6 0)*DK)+PX ^ 7*((G 2 0*G 4 0*G 6 1)*DK)+PX ^ 7*((G 2 0*G 4 1*G 6 0)*DK) - PX ^ 7*((G 2 0*G 4 0*G 6 0)*DK)+PX ^ 8*((G 2 0*G 4 0*G 6 1)*DK)+PX ^ 8*((G 2 0*G 4 1*G 6 0)*DK) - PX ^ 8*((G 2 0*G 4 0*G 6 0)*DK)+PX ^ 10*((G 2 0*G 4 0*G 6 1)*DK)+PX ^ 10*((G 2 0*G 4 1*G 6 0)*DK)+PX ^ 8*((G 3 1*G 4 0*G 6 0)*DK)+PX ^ 8*((G 3 0*G 4 1*G 6 0)*DK)+PX ^ 8*((G 3 0*G 4 0*G 6 1)*DK) - PX ^ 8*((G 3 0*G 4 0*G 6 0)*DK)+PX ^ 10*((G 3 1*G 4 0*G 6 0)*DK)+PX ^ 10*((G 3 0*G 4 1*G 6 0)*DK)+PX ^ 10*((G 3 0*G 4 0*G 6 1)*DK) - PX ^ 10*((G 3 0*G 4 0*G 6 0)*DK)+PX ^ 11*((G 3 1*G 4 0*G 6 0)*DK)+PX ^ 11*((G 3 0*G 4 1*G 6 0)*DK)+PX ^ 11*((G 3 0*G 4 0*G 6 1)*DK) - PX ^ 11*((G 3 0*G 4 0*G 6 0)*DK)+PX ^ 13*((G 3 1*G 4 0*G 6 0)*DK)+PX ^ 13*((G 3 0*G 4 1*G 6 0)*DK)+PX ^ 13*((G 3 0*G 4 0*G 6 1)*DK)+PX ^ 5*((G 2 0*G 3 1)*DK)+PX ^ 8*((G 2 0*G 2 0*G 3 1)*DK)+PX ^ 7*((G 2 0*G 2 1*G 3 0)*DK)+4*PX ^ 8*((G 2 0*G 3 3)*DK)+PX ^ 7*((G 2 1*G 3 2)*DK)+2*PX ^ 10*((G 2 1*G 3 2)*DK)+PX ^ 10*((G 2 1*G 3 1)*DK)+2*PX ^ 12*((G 2 2*G 3 1)*DK)+2*PX ^ 9*((G 2 2*G 3 0)*DK)+PX ^ 11*((G 2 3*G 3 0)*DK)+PX ^ 11*((G 2 1*G 3 0*G 3 1)*DK)+2*PX ^ 11*((G 2 0*G 3 0*G 3 2)*DK) - PX ^ 11*((G 2 0*G 3 0*G 3 1)*DK):=by
    dsimp only [U_R7,U_R7_eq,U_R7_lt,S_64_1,S_64_2,G346_0,G346_1,G346_2,G346_3];ring
  rw [h_dist,g_clear_2_0_2_0_3_1,g_clear_2_0_2_1_3_0,g_clear_2_0_3_0,g_clear_2_0_3_0_3_1,g_clear_2_0_3_0_3_2,g_clear_2_0_3_1,g_clear_2_0_3_3,g_clear_2_0_4_0_6_0,g_clear_2_0_4_0_6_1,g_clear_2_0_4_1_6_0,g_clear_2_0_6_1,g_clear_2_1_3_0,g_clear_2_1_3_0_3_1,g_clear_2_1_3_1,g_clear_2_1_3_2,g_clear_2_2_3_0,g_clear_2_2_3_1,g_clear_2_3_3_0,g_clear_3_0_4_0_6_0,g_clear_3_0_4_0_6_1,g_clear_3_0_4_1_6_0,g_clear_3_1_4_0_6_0];ring
private lemma mul_U_R8_DK : U_R8*DK =
    15*PX ^ 6+34*PX ^ 7+85*PX ^ 8+153*PX ^ 9+248*PX ^ 10+363*PX ^ 11+479*PX ^ 12+596*PX ^ 13+685*PX ^ 14+740*PX ^ 15+762*PX ^ 16+732*PX ^ 17+669*PX ^ 18+574*PX ^ 19+455*PX ^ 20+337*PX ^ 21+220*PX ^ 22+131*PX ^ 23+61*PX ^ 24+20*PX ^ 25 - PX ^ 26 - 6*PX ^ 27 - 6*PX ^ 28 - 2*PX ^ 29:=by
  have h_dist : U_R8*DK =
      4*PX ^ 6*((G 1 0*G 2 0*G 3 0)*DK)+2*PX ^ 6*((G 1 0*G 2 1*G 3 0)*DK)+2*PX ^ 6*((G 1 1*G 2 1*G 3 0)*DK)+2*PX ^ 6*((G 1 1*G 2 0*G 3 0)*DK)+3*PX ^ 6*((G 1 0*G 2 2*G 3 0)*DK) - PX ^ 7*((G 1 0*G 2 0*G 4 0)*DK)+PX ^ 6*((G 1 1*G 2 0*G 3 0*G 3 0)*DK)+2*PX ^ 9*((G 1 0*G 2 0*G 3 1)*DK)+PX ^ 12*((G 1 0*G 2 0*G 3 1*G 4 0)*DK)+PX ^ 9*((G 1 0*G 2 0*G 3 2)*DK)+PX ^ 6*((G 1 0*G 2 1*G 3 1)*DK)+PX ^ 8*((G 1 0*G 2 2*G 3 0)*DK) - PX ^ 15*((G 2 0*G 3 2*G 4 0)*DK)+PX ^ 9*((G 1 0*G 2 1*G 3 1)*DK):=by
    dsimp only [U_R8];ring
  rw [h_dist,g_clear_1_0_2_0_3_0,g_clear_1_0_2_0_3_1,g_clear_1_0_2_0_3_1_4_0,g_clear_1_0_2_0_3_2,g_clear_1_0_2_0_4_0,g_clear_1_0_2_1_3_0,g_clear_1_0_2_1_3_1,g_clear_1_0_2_2_3_0,g_clear_1_1_2_0_3_0,g_clear_1_1_2_0_3_0_3_0,g_clear_1_1_2_1_3_0,g_clear_2_0_3_2_4_0];ring
private lemma mul_Utot_DK : U_tot*DK=N_exp_ps*K_ps:=by
  have hsum : U_tot*DK =
      U_R1*DK+U_R2*DK+U_R3*DK +
      U_R4*DK+U_R5*DK+U_R6*DK +
      U_R7*DK+U_R8*DK:=by
    rw [U_tot];ring
  rw [hsum,mul_U_R1_DK,mul_U_R2_DK,mul_U_R3_DK,mul_U_R4_DK,
    mul_U_R5_DK,mul_U_R6_DK,mul_U_R7_DK,mul_U_R8_DK,N_exp_ps,K_ps]
  ring
end
theorem OMA.solution : OMA.R_oeis_a052281_R1.H2:=by
  unfold OMA.R_oeis_a052281_R1.H2
  dsimp only
  have hB : (PowerSeries.mk fun n : ℕ => (({x : Fin 6→ℕ | (x 3+x 4 ≤ x 1+x 2 ∧
      x 3+x 5 ≤ x 0+x 2∧x 4+x 5 ≤ x 0+x 1 ∧
      ∀ s t : Equiv.Perm (Fin 4),¬ OMA.S_oeis_a052281.flat (fun i j =>
        (![![0,x 0,x 1,x 2],![x 0,x 1+x 2 - (x 3+x 4),x 3,x 4],
           ![x 1,x 3,x 0+x 2 - (x 3+x 5),x 5],
           ![x 2,x 4,x 5,x 0+x 1 - (x 4+x 5)]] : Fin 4→Fin 4→ℕ) (s i) (t j)) <
        OMA.S_oeis_a052281.flat ![![0,x 0,x 1,x 2],![x 0,x 1+x 2 - (x 3+x 4),x 3,x 4],
          ![x 1,x 3,x 0+x 2 - (x 3+x 5),x 5],![x 2,x 4,x 5,x 0+x 1 - (x 4+x 5)]]) ∧
      x 0+x 1+x 2=n∧¬ (0 < x 0∧x 0 < x 1∧x 1 < x 2∧0 < x 3∧0 < x 4∧0 < x 5 ∧
      x 3+x 4 < x 1+x 2∧x 3+x 5 < x 0+x 2∧x 4+x 5 < x 0+x 1)} : Set (Fin 6→ℕ)).ncard : ℤ))=U_tot:=by
    ext n
    rw [PowerSeries.coeff_mk]
    exact B_ncard_eq n
  have hD : ((1 - PX : PowerSeries ℤ) ^ 5*(1+PX) ^ 4 *
      (1+PX ^ 2)*(1 - PX+PX ^ 2) *
      (1+PX+PX ^ 2) ^ 4*(1+PX ^ 3+PX ^ 6))=D_ps:=rfl
  have hN : ((1+3*PX+6*PX ^ 2+11*PX ^ 3 +
      23*PX ^ 4+49*PX ^ 5+96*PX ^ 6 +
      169*PX ^ 7+268*PX ^ 8+381*PX ^ 9 +
      495*PX ^ 10+609*PX ^ 11+685*PX ^ 12 +
      724*PX ^ 13+741*PX ^ 14+704*PX ^ 15 +
      625*PX ^ 16+538*PX ^ 17+416*PX ^ 18 +
      288*PX ^ 19+185*PX ^ 20+98*PX ^ 21 +
      35*PX ^ 22+8*PX ^ 23 - 4*PX ^ 24 -
      6*PX ^ 25 - 2*PX ^ 26) : PowerSeries ℤ)=N_exp_ps:=by
    rw [N_exp_ps]
  rw [hB,hD,hN]
  have hK : K_ps ≠ 0:=by
    intro hk
    have hc:=congrArg (PC 0) hk
    simp [K_ps] at hc
  apply mul_right_cancel₀ hK
  rw [mul_assoc]
  exact mul_Utot_DK
