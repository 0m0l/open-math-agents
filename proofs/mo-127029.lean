import OMAStatements.S_mo_127029
import Mathlib

namespace OMA.Aux127029

open OMA.S_mo_127029 Finset DyckStep Filter
open scoped Topology

abbrev Word := List DyckStep

def pre (x : DyckStep) : Word ↪ Word := ⟨List.cons x, fun _ _ h => (List.cons.inj h).2⟩

@[simp] lemma pre_apply (x : DyckStep) (w : Word) : pre x w = x::w := rfl

def walks : ℕ → ℕ → Finset Word
  | 0, h => if h=0 then {[]} else ∅
  | L+1, 0 => (walks L 1).map (pre U)
  | L+1, h+1 => (walks L (h+2)).map (pre U) ∪ (walks L h).map (pre D)

def good (h : ℕ) (w : Word) : Prop :=
  h+w.count U = w.count D ∧ ∀ i, (w.take i).count D ≤ h+(w.take i).count U

lemma good_up (h : ℕ) (w : Word) : good h (U::w) ↔ good (h+1) w := by
  simp only [good,List.count_cons_self,List.count_cons_of_ne (by decide : U ≠ D)]
  constructor
  · rintro ⟨he,hp⟩
    refine ⟨by omega, fun i => ?_⟩
    have hi := hp (i+1)
    simp at hi
    omega
  · rintro ⟨he,hp⟩
    refine ⟨by omega, ?_⟩
    intro i
    cases i with
    | zero => simp
    | succ i => simpa [Nat.add_right_comm,Nat.add_assoc] using hp i

lemma good_down (h : ℕ) (w : Word) : good h (D::w) ↔ 0 < h ∧ good (h-1) w := by
  constructor
  · rintro ⟨he,hp⟩
    have hpos := hp 1
    simp at he hpos
    refine ⟨by omega,by omega,fun i => ?_⟩
    have hi := hp (i+1)
    simp at hi
    omega
  · rintro ⟨hpos,he,hp⟩
    constructor
    · simp; omega
    · intro i
      cases i with
      | zero => simp
      | succ i => have := hp i; simp; omega

lemma mem_walks (L h : ℕ) (w : Word) :
    w ∈ walks L h ↔ w.length=L ∧ good h w := by
  induction L generalizing h w with
  | zero =>
    cases w <;> by_cases hh : h=0 <;> simp_all [walks,good]
  | succ L ih =>
    cases h <;> cases w with
    | nil => simp [walks]
    | cons x w => cases x <;> simp [walks,ih,good_up,good_down]

lemma separate (s t : Finset Word) : Disjoint (s.map (pre U)) (t.map (pre D)) := by
  rw [Finset.disjoint_left]
  simp

def ct (L h : ℕ) := (walks L h).card

lemma ct_zero (h : ℕ) : ct 0 h = if h=0 then 1 else 0 := by
  by_cases hh : h=0 <;> simp [ct,walks,hh]
lemma ct_edge (L : ℕ) : ct (L+1) 0 = ct L 1 := by simp [ct,walks]
lemma ct_step (L h : ℕ) : ct (L+1) (h+1) = ct L (h+2)+ct L h := by
  simp [ct,walks,card_union_of_disjoint (separate _ _)]

def upct (L h s : ℕ) := ((walks L h).filter fun w => w[s]? = some U).card

lemma filter_map_cons (x : DyckStep) (S : Finset Word) (p : Word → Prop) [DecidablePred p] :
    (S.map (pre x)).filter p = (S.filter (fun w => p (x::w))).map (pre x) := by
  ext w
  simp
  grind

lemma up_first (L h : ℕ) : upct (L+1) h 0 = ct L (h+1) := by
  cases h <;> simp [upct,ct,walks,filter_union,filter_map_cons]
lemma up_edge (L s : ℕ) : upct (L+1) 0 (s+1) = upct L 1 s := by
  simp [upct,walks,filter_map_cons]
lemma up_step (L h s : ℕ) : upct (L+1) (h+1) (s+1) = upct L (h+2) s + upct L h s := by
  simp [upct,walks,filter_union,filter_map_cons,card_union_of_disjoint (separate _ _)]

lemma diff_steps (s t h : ℕ) :
    upct (s+t+2) h s = upct (s+t+2) h (s+1) + ct s h * ct t 0 := by
  induction s generalizing h with
  | zero =>
    cases h with
    | zero => simp [up_first,up_edge,ct_step,ct_zero]
    | succ h => simp [up_first,up_step,ct_step,ct_zero]
  | succ s ih =>
    rw [show s+1+t+2 = (s+t+2)+1 by omega]
    cases h with
    | zero => rw [up_edge,up_edge,ct_edge,ih]
    | succ h => rw [up_step,up_step,ct_step,ih (h+2),ih h]; ring

lemma up_last (L h : ℕ) : upct (L+1) h L = 0 := by
  induction L generalizing h with
  | zero => simp [up_first,ct_zero]
  | succ L ih => cases h <;> simp [up_edge,up_step,ih]

lemma up_tail (s t h : ℕ) : upct (s+t+1) h s =
    ∑ j ∈ range t, ct (s+t-1-j) h * ct j 0 := by
  induction t generalizing s with
  | zero => simp [up_last]
  | succ t ih =>
    rw [show s+(t+1)+1 = s+t+2 by omega, diff_steps]
    rw [show s+t+2=(s+1)+t+1 by omega,ih,Finset.sum_range_succ]
    simp [Nat.add_right_comm,Nat.add_assoc]


lemma count_length (w : Word) : w.count U+w.count D=w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp_all <;> omega

lemma ct_pos_shape {L h : ℕ} (hc : 0 < ct L h) : ∃ u, L = 2*u+h := by
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hc
  obtain ⟨hwL,he,_⟩ := (mem_walks L h w).mp hw
  exact ⟨w.count U,by have := count_length w; omega⟩

lemma ct_all_down (h : ℕ) : ct h h = 1 := by
  induction h with
  | zero => simp [ct_zero]
  | succ h ih =>
    rw [ct_step,ih]
    have ht : ct h (h+2) = 0 := by
      by_contra! hc
      obtain ⟨u,hu⟩ := ct_pos_shape (Nat.pos_of_ne_zero hc)
      omega
    omega

lemma ballot_aux (N : ℕ) : ∀ u h, N=2*u+h →
    (ct N h : ℝ) = ((h:ℝ)+1)*N.factorial/(u.factorial*(u+h+1).factorial:ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u h he
    subst N
    cases u with
    | zero => simp [ct_all_down,Nat.factorial_succ]; field_simp
    | succ u =>
      cases h with
      | zero =>
        rw [show 2*(u+1)+0=(2*u+1)+1 by omega,ct_edge,ih _ (by omega) u 1 (by omega)]
        simp only [Nat.add_zero,Nat.cast_zero,zero_add,Nat.cast_one]
        rw [Nat.factorial_succ (2*u+1),Nat.factorial_succ u]
        push_cast
        field_simp
        ring
      | succ h =>
        let M := 2*(u+1)+h
        rw [show 2*(u+1)+(h+1) = M+1 by dsimp [M];omega,ct_step,Nat.cast_add,
          ih M (by omega) u (h+2) (by dsimp [M]; omega),
          ih M (by omega) (u+1) h rfl]
        rw [show u+(h+2)+1=(u+h+2)+1 by omega,show u+1+h+1=u+h+2 by omega,
          show u+1+(h+1)+1=(u+h+2)+1 by omega]
        rw [Nat.factorial_succ (u+h+2), Nat.factorial_succ u,Nat.factorial_succ M]
        dsimp [M]
        push_cast
        field_simp
        ring

lemma ballot (u h : ℕ) : (ct (2*u+h) h : ℝ) =
    ((h:ℝ)+1)*(2*u+h).factorial/(u.factorial*(u+h+1).factorial:ℝ) := ballot_aux _ _ _ rfl

lemma ballot_pos (u h : ℕ) : (0:ℝ)<ct (2*u+h) h := by rw [ballot]; positivity

noncomputable def rat (N h k : ℕ) : ℝ := (ct (N-2*k) h:ℝ)/ct N h

lemma rat_zero (u h : ℕ) : rat (2*u+h) h 0=1 := by
  simp [rat,ne_of_gt (ballot_pos u h)]

lemma rat_one (u h : ℕ) : rat (2*(u+1)+h) h 1 =
    ((u:ℝ)+1)*(u+h+2)/((2*(u+1)+h)*(2*u+h+1)) := by
  unfold rat
  rw [show 2*(u+1)+h-2*1=2*u+h by omega,ballot,ballot,
    show 2*(u+1)+h=(2*u+h)+2 by omega,
    Nat.factorial_succ (2*u+h+1),Nat.factorial_succ (2*u+h),
    show u+1+h+1=(u+h+1)+1 by omega, Nat.factorial_succ (u+h+1),Nat.factorial_succ u]
  push_cast
  field_simp
  ring

lemma rat_succ (u h k : ℕ) : rat (2*(u+1)+h) h (k+1) =
    rat (2*u+h) h k * rat (2*(u+1)+h) h 1 := by
  have hn := (ballot_pos u h).ne'
  rw [rat,rat,rat, show 2*(u+1)+h-2*1=2*u+h by omega,
    show 2*(u+1)+h-2*(k+1)=2*u+h-2*k by omega]
  field_simp

lemma rat_one_mono (u v h g : ℕ) (he : 2*(u+1)+h=2*(v+1)+g) (hle : g ≤ h) :
    rat (2*(u+1)+h) h 1 ≤ rat (2*(v+1)+g) g 1 := by
  rw [rat_one,rat_one]
  have hh : 2*((u:ℝ)+1)+h=2*((v:ℝ)+1)+g := by exact_mod_cast he
  have hg : (g:ℝ) ≤ h := by exact_mod_cast hle
  rw [hh, show 2*(u:ℝ)+h+1 = 2*v+g+1 by linarith]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ (h:ℝ)+g+2 by positivity),
    sq_eq_sq₀ (show 0 ≤ (2*((u:ℝ)+1)+h) by positivity) (show 0 ≤ (2*((v:ℝ)+1)+g) by positivity) |>.mpr hh]

lemma rat_mono (k u v h g : ℕ) (he : 2*u+h=2*v+g) (hl : g ≤ h) (hk : 2*k ≤ 2*u+h) :
    rat (2*u+h) h k ≤ rat (2*v+g) g k := by
  induction k generalizing u v with
  | zero => simp [rat_zero]
  | succ k ih =>
    cases u with
    | zero =>
      have hz : ct (2*0+h-2*(k+1)) h=0 := by
        by_contra! hp
        obtain ⟨u,hu⟩ := ct_pos_shape (Nat.pos_of_ne_zero hp)
        omega
      rw [rat,hz,Nat.cast_zero,zero_div]
      unfold rat; positivity
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [rat_succ u h k,rat_succ v g k]
        apply mul_le_mul (ih u v (by omega) (by omega)) (rat_one_mono _ _ _ _ he hl)
          (by unfold rat; positivity) (by unfold rat; positivity)



lemma good_append (a w : Word) (ha : ∀ i, (a.take i).count D ≤ (a.take i).count U) :
    good 0 (a++w) ↔ good (a.count U-a.count D) w := by
  have ha' := ha a.length
  simp only [List.take_length] at ha'
  constructor
  · rintro ⟨he,hp⟩
    simp only [List.count_append,zero_add] at he
    refine ⟨by omega,fun i => ?_⟩
    have hh := hp (a.length+i)
    simp [List.take_append,List.take_of_length_le] at hh
    omega
  · rintro ⟨he,hp⟩
    refine ⟨by simp [List.count_append]; omega,fun i => ?_⟩
    by_cases hi : i ≤ a.length
    · simpa [List.take_append_of_le_length hi] using ha i
    · have hhi : a.length ≤ i := by omega
      simp only [List.take_append,List.take_of_length_le hhi,List.count_append,zero_add]
      have := hp (i-a.length)
      omega

def emb (n : ℕ) : PathOfSize n ↪ Word :=
  ⟨fun p => p.val.toList, fun _ _ h => Subtype.ext (DyckWord.ext h)⟩

@[simp] lemma emb_val (n : ℕ) (p : PathOfSize n) : emb n p=p.val.toList := rfl

lemma image_completions (n : ℕ) (a : Word) (hne : (completions n a).Nonempty) :
    (completions n a).map (emb n) =
      (walks (2*n-a.length) (a.count U-a.count D)).image (a++·) := by
  classical
  obtain ⟨p,hp⟩ := hne
  have hpre : p.val.toList.take a.length = a := (Finset.mem_filter.mp hp).2
  have hlen : a.length ≤ 2*n := by
    have h := congrArg List.length hpre
    rw [List.length_take,← p.val.two_mul_semilength_eq_length,p.property] at h
    omega
  have ha (i : ℕ) : (a.take i).count D ≤ (a.take i).count U := by
    conv => lhs; rw [← hpre,List.take_take]
    conv => rhs; rw [← hpre,List.take_take]
    exact p.val.count_D_le_count_U _
  ext w
  constructor
  · rintro hw
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hw
    have hq' : q.val.toList.take a.length = a := (mem_filter.mp hq).2
    refine mem_image.mpr ⟨q.val.toList.drop a.length,?_,?_⟩
    · apply (mem_walks ..).mpr
      refine ⟨by rw [List.length_drop,← q.val.two_mul_semilength_eq_length,q.property], ?_⟩
      apply (good_append _ _ ha).mp
      rw [show a++q.val.toList.drop a.length=q.val.toList by
        calc a++_ = (q.val.toList.take a.length)++q.val.toList.drop a.length := congrArg (·++q.val.toList.drop a.length) hq'.symm
             _ = _ := List.take_append_drop ..]
      exact ⟨by simpa using q.val.count_U_eq_count_D,by simpa using q.val.count_D_le_count_U⟩
    · change a++_ = q.val.toList
      rw [show a++q.val.toList.drop a.length=q.val.toList by
        calc a++_ = (q.val.toList.take a.length)++q.val.toList.drop a.length := congrArg (·++q.val.toList.drop a.length) hq'.symm
             _ = _ := List.take_append_drop ..]
  · intro hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hv,hh⟩ := (mem_walks ..).mp hv
    obtain ⟨he,hp⟩ := (good_append _ _ ha).mpr hh
    let q : DyckWord := ⟨a++v,by simpa using he,by simpa using hp⟩
    have hq : q.semilength=n := by
      have h := q.two_mul_semilength_eq_length
      change 2*q.semilength = (a++v).length at h
      rw [List.length_append,hv] at h
      omega
    exact mem_map.mpr ⟨⟨q,hq⟩,mem_filter.mpr ⟨mem_univ _,by simp [q]⟩,rfl⟩

noncomputable def prob (L h s : ℕ) : ℝ := (upct L h s:ℝ) / ct L h

lemma prob_prefix (n : ℕ) (a : Word) (s : ℕ) (hne : (completions n a).Nonempty) :
    stepProbability (completions n a) (a.length+s+1) U =
      prob (2*n-a.length) (a.count U-a.count D) s := by
  classical
  let S := completions n a
  let V := walks (2*n-a.length) (a.count U-a.count D)
  have he : S.map (emb n) = V.image (a++·) := image_completions n a hne
  have hd : S.card = V.card := by
    simpa [card_image_of_injective _ (List.append_right_injective a)] using congrArg Finset.card he
  have hf := congrArg (fun (l : Finset Word) => (l.filter (fun w => w[a.length+s]? = some U)).card) he
  have hfil : (V.image (a++·)).filter (fun w => w[a.length+s]? = some U) =
      (V.filter (fun w => w[s]? = some U)).image (a++·) := by
    ext w
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,h⟩
      exact ⟨u,⟨hu,by simpa [List.getElem?_append_right (show a.length ≤ a.length+s by omega)] using h⟩,rfl⟩
    · rintro ⟨u,⟨hu,h⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,by simpa [List.getElem?_append_right (show a.length ≤ a.length+s by omega)] using h⟩
  change ((S.map _).filter _).card = ((V.image _).filter _).card at hf
  rw [hfil,card_image_of_injective _ (List.append_right_injective a)] at hf
  have hf' : (S.filter (fun p => TakesStep p (a.length+s+1) U)).map (emb n) =
      (S.map (emb n)).filter (fun w => w[a.length+s]? = some U) := by
    ext w
    simp only [Finset.mem_map,mem_filter]
    constructor
    · rintro ⟨p,⟨hp,ht⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,by simpa [TakesStep] using ht⟩
    · rintro ⟨⟨p,hp,rfl⟩,ht⟩
      exact ⟨p,⟨hp,by simpa [TakesStep] using ht⟩,rfl⟩
  rw [← hf',card_map] at hf
  change (_:ℝ) / (S.card:ℝ) = (_:ℝ) / (V.card:ℝ)
  rw [hd]
  exact congrArg (fun z : ℕ => (z:ℝ)/V.card) hf

lemma shape_prefix (n : ℕ) (a : Word) (hn : (completions n a).Nonempty) :
    ∃ u, 2*n-a.length = 2*u+(a.count U-a.count D) := by
  apply ct_pos_shape
  rw [ct,Finset.card_pos]
  have h : ((completions n a).map (emb n)).Nonempty := hn.map
  rw [image_completions n a hn] at h
  exact h.of_image

lemma empty_completions (n : ℕ) : completions n [] = univ := by
  classical
  simp [completions]



noncomputable def tail (N h t : ℕ) : ℝ :=
  ∑ j ∈ range t, (ct j 0:ℝ)*rat N h (j/2+1)

lemma odd_ct (k : ℕ) : ct (2*k+1) 0=0 := by
  by_contra h
  obtain ⟨u,hu⟩ := ct_pos_shape (Nat.pos_of_ne_zero h)
  omega

lemma prob_tail (s t h : ℕ) : prob (s+t+1) h s = tail (s+t+1) h t := by
  rw [prob,up_tail,Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  by_cases he : j%2=0
  · have hsub : s+t-1-j=s+t+1-2*(j/2+1) := by omega
    simp [rat,hsub]; ring
  · have hzero : ct j 0=0 := by convert! odd_ct (j/2) using 2; omega
    simp [hzero]

lemma tail_mono_r (N h : ℕ) : Monotone (tail N h) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [tail,tail,sum_range_succ]
  apply le_add_of_nonneg_right
  unfold rat
  positivity

lemma tail_mono_h (u v h g t : ℕ) (he : 2*u+h = 2*v+g) (hl : g ≤ h) (ht : t < 2*u+h) :
    tail (2*u+h) h t ≤ tail (2*v+g) g t := by
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rat_mono _ _ _ _ _ he hl (by have := mem_range.mp hj; omega)

lemma up_symm (s t : ℕ) :
    upct (s+t+1) 0 s + upct (s+t+1) 0 t = ct (s+t+1) 0 := by
  induction s generalizing t with
  | zero => simp [up_last,up_first,ct_edge]
  | succ s ih =>
    cases t with
    | zero => simp [up_last,up_first,ct_edge]
    | succ t =>
      have h₁ := diff_steps s (t+1) 0
      have h₂ := diff_steps (t+1) s 0
      have h₃ := ih (t+2)
      rw [show t+1+s+2=s+(t+1)+2 by omega] at h₂
      rw [show s+(t+2)+1=s+(t+1)+2 by omega] at h₃
      rw [show s+1+(t+1)+1=s+(t+1)+2 by omega]
      nlinarith only [h₁,h₂,h₃]

lemma tail_symm (N s t : ℕ) (he : N=s+t+1) (hc : 0 < ct N 0) :
    tail N 0 t + tail N 0 s = 1 := by
  have ht : tail N 0 t=prob N 0 s := he ▸ (prob_tail s t 0).symm
  have hs : tail N 0 s=prob N 0 t := by
    rw [show N=t+s+1 by omega,← prob_tail]
  rw [ht,hs,prob,prob,← add_div,← Nat.cast_add,he,up_symm,div_self]
  rw [he] at hc
  exact_mod_cast hc.ne'

lemma tail_one (N t : ℕ) (ht : t<N) : tail N 1 t=tail (N+1) 0 t := by
  obtain ⟨s,hs⟩ : ∃ s, N=s+t+1 := ⟨N-1-t,by omega⟩
  subst N
  rw [← prob_tail,show s+t+1+1=(s+1)+t+1 by omega,← prob_tail,
    show s+1+t+1=(s+t+1)+1 by omega,prob,prob,ct_edge,up_edge]

noncomputable def bd (t : ℕ) : ℝ := ∑ j ∈ range t, (ct j 0:ℝ)*(1/4:ℝ)^(j/2+1)

noncomputable def cen (k : ℕ) : ℝ := (2*k).factorial / ((k.factorial:ℝ)^2 * 4^k)

lemma cen_succ (k : ℕ) : cen (k+1)=cen k*((2*(k:ℝ)+1)/(2*(k+1))) := by
  unfold cen
  rw [show 2*(k+1)=(2*k+1)+1 by omega,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),Nat.factorial_succ k,pow_succ (4:ℝ) k]
  push_cast; field_simp; ring

lemma bd_even (k : ℕ) : bd (2*k)=(1-cen k)/2 := by
  induction k with
  | zero => norm_num [bd,cen]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,bd,sum_range_succ,sum_range_succ,odd_ct]
    change bd (2*k)+_+_ = _
    rw [ih,cen_succ,show ct (2*k) 0=ct (2*k+0) 0 by simp,ballot,cen]
    simp only [Nat.cast_zero,zero_add,zero_mul,add_zero,
      Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [Nat.factorial_succ]
    push_cast
    simp only [one_div,inv_pow,pow_succ (4:ℝ) k]
    field_simp
    ring

lemma cen_sq (k : ℕ) : (cen k)^2*((k:ℝ)+1) ≤ 1 := by
  induction k with
  | zero => norm_num [cen]
  | succ k ih =>
    rw [cen_succ,Nat.cast_succ,mul_pow,div_pow]
    have hp : 0 < (2*((k:ℝ)+1))^2 := by positivity
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (cen k)) (show 0 ≤ (3*(k:ℝ)+2) by positivity),
      mul_le_mul_of_nonneg_right ih (show 0 ≤ 4*((k:ℝ)+1)^2 by positivity)]

lemma bd_large : Tendsto (fun k => bd (2*k)) atTop (𝓝 (1/2:ℝ)) := by
  have hc : Tendsto cen atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε^2)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold cen; positivity)]
    have hn' : (N:ℝ)≤n := by exact_mod_cast hn
    have heav : 1 < (N:ℝ)*ε^2 := (div_lt_iff₀ (by positivity)).mp hN
    by_contra! hge
    have hh : ε^2≤(cen n)^2 := by gcongr
    nlinarith [cen_sq n,mul_le_mul_of_nonneg_right hh (show 0≤(n:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hn' (sq_nonneg ε)]
  simpa [bd_even] using ((tendsto_const_nhds (x:=(1:ℝ))).sub hc).div_const 2



lemma one_lim (u h : ℕ → ℕ) (hu : Tendsto (fun n => (u n:ℝ)/n) atTop (𝓝 1))
    (hh : Tendsto (fun n => (h n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => rat (2*(u n+1)+h n) (h n) 1) atTop (𝓝 (1/4:ℝ)) := by
  have h1 := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1
  have h2 := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 2
  have hd := ((hu.add h1).const_mul 2).add hh
  have he := ((hu.const_mul 2).add hh).add h1
  have hl := ((hu.add h1).mul ((hu.add hh).add h2)).div (hd.mul he) (by norm_num)
  norm_num at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [rat_one]
  simp only [Pi.div_apply]
  have hN : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp

lemma rat_lim (k : ℕ) (u h : ℕ → ℕ) (hu : Tendsto (fun n => (u n:ℝ)/n) atTop (𝓝 1))
    (hh : Tendsto (fun n => (h n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => rat (2*u n+h n) (h n) k) atTop (𝓝 ((1/4:ℝ)^k)) := by
  induction k generalizing u with
  | zero => simpa [rat_zero] using (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(1:ℝ)))
  | succ k ih =>
    have hpos : ∀ᶠ n in atTop, 1 ≤ u n := by
      filter_upwards [hu.eventually_const_lt (by norm_num : (0:ℝ)<1)] with n hn
      by_contra! he
      have hz : u n=0 := by omega
      simp [hz] at hn
    let v := fun n => u n-1
    have hv : Tendsto (fun n => (v n:ℝ)/n) atTop (𝓝 1) := by
      have hl := hu.sub (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1)
      simp only [sub_zero] at hl
      apply hl.congr'
      filter_upwards [hpos] with n hn
      simp [v,Nat.cast_sub hn,sub_div]
    rw [pow_succ]
    apply ((ih v hv).mul (one_lim v h hv hh)).congr'
    filter_upwards [hpos] with n hn
    have he : u n=v n+1 := by dsimp [v]; omega
    conv_rhs => rw [he]
    exact (rat_succ ..).symm

lemma tail_lim (t : ℕ) (u h : ℕ → ℕ) (hu : Tendsto (fun n => (u n:ℝ)/n) atTop (𝓝 1))
    (hh : Tendsto (fun n => (h n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => tail (2*u n+h n) (h n) t) atTop (𝓝 (bd t)) := by
  apply tendsto_finsetSum
  intro i hi
  exact (rat_lim _ u h hu hh).const_mul _

lemma wide (u h t : ℕ) (ht : t<2*u+h) :
    tail (2*u+h) h t ≤ tail (2*(u+(h+1)/2)) 0 t := by
  have hm := tail_mono_h u (u+h/2) h (h%2) t (by omega) (by omega) ht
  rcases (show h%2=0 ∨ h%2=1 by omega) with he|he
  · simpa [he,show (h+1)/2=h/2 by omega] using hm
  · rw [he, tail_one _ _ (by omega)] at hm
    simpa [show 2*(u+h/2)+1+1=2*(u+(h+1)/2) by omega] using hm

lemma between_bounds (u h r M : ℕ) (hr : M≤r) (hs : r+M<2*u+h) :
    tail (2*u+h) h M ≤ tail (2*u+h) h r ∧
    tail (2*u+h) h r ≤ 1 - tail (2*(u+(h+1)/2)) 0 M := by
  refine ⟨tail_mono_r _ _ hr,(wide _ _ _ (by omega)).trans ?_⟩
  let N := 2*(u+(h+1)/2)
  have he : N=(N-r-1)+r+1 := by dsimp [N]; omega
  have hc : 0<ct N 0 := by
    exact_mod_cast (show (0:ℝ)<ct N 0 by simpa [N] using ballot_pos (u+(h+1)/2) 0)
  have hsym := tail_symm N (N-r-1) r he hc
  have hle := tail_mono_r N 0 (show M≤N-r-1 by dsimp [N]; omega)
  change tail N 0 r ≤ 1-tail N 0 M
  linarith


def height (a : Word) := a.count U-a.count D
def remaining (n : ℕ) (a : Word) := n-a.count U

lemma prefix_info {n : ℕ} {a : Word} (ha : (completions n a).Nonempty) :
    a.count U ≤ n ∧ a.count D ≤ a.count U ∧ a.length ≤ 2*n ∧
    2*remaining n a+height a=2*n-a.length := by
  obtain ⟨p,hp⟩ := ha
  have he : p.val.toList.take a.length=a := (mem_filter.mp hp).2
  have hd := p.val.count_D_le_count_U a.length
  rw [he] at hd
  have hu : a.count U ≤ n := by
    have hs := congrArg (List.count U) (List.take_append_drop a.length p.val.toList)
    rw [List.count_append,he] at hs
    have hn : p.val.toList.count U=n := p.property
    omega
  have hl := count_length a
  unfold remaining height
  omega

lemma prefix_tail {n t : ℕ} {a : Word} (hn : (completions n a).Nonempty)
    (hk : a.length<t) (ht : t≤2*n) :
    stepProbability (completions n a) t U = tail (2*remaining n a+height a) (height a) (2*n-t) := by
  let s := t-a.length-1
  have h₁ : t=a.length+s+1 := by dsimp [s];omega
  have h₂ : 2*n-a.length=s+(2*n-t)+1 := by dsimp [s];omega
  have hp := prob_prefix n a s hn
  rw [← h₁,h₂,prob_tail] at hp
  rwa [← h₂,← (prefix_info hn).2.2.2] at hp

lemma univ_tail {n t : ℕ} (hn : (univ : Finset (PathOfSize n)).Nonempty) (hp : 0<t) (ht : t≤2*n) :
    stepProbability (univ : Finset (PathOfSize n)) t U = tail (2*n) 0 (2*n-t) := by
  have he : (completions n []).Nonempty := by rwa [empty_completions]
  simpa [empty_completions,remaining,height] using prefix_tail he hp ht

lemma step_add {n t : ℕ} (S : Finset (PathOfSize n)) (hne : S.Nonempty) (ht : 0<t) (ht' : t≤2*n) :
    stepProbability S t U + stepProbability S t D=1 := by
  classical
  have hd (p : PathOfSize n) : TakesStep p t D ↔ ¬ TakesStep p t U := by
    have hlen : t-1<p.val.toList.length := by rw [← p.val.two_mul_semilength_eq_length,p.property]; omega
    simp only [TakesStep,List.getElem?_eq_getElem hlen,Option.some.injEq]
    cases p.val.toList[t-1] <;> simp
  unfold stepProbability
  simp_rw [hd]
  rw [← add_div,← Nat.cast_add,card_filter_add_card_filter_not,div_self]
  exact_mod_cast (Finset.card_pos.mpr hne).ne'

lemma small_nat (f k : ℕ → ℕ) (hfk : ∀ n, f n≤k n)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => (f n:ℝ)/n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by positivity) _ hk
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast hfk n) (by positivity)

lemma close_tail (u h : ℕ → ℕ) (hu : Tendsto (fun n => (u n:ℝ)/n) atTop (𝓝 1))
    (hh : Tendsto (fun n => (h n:ℝ)/n) atTop (𝓝 0)) (M : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop, ∀ i ∈ range (M+1), |tail (2*u n+h n) (h n) i-bd i|<δ := by
  apply (Filter.eventually_all_finset _).mpr
  intro i hi
  simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (tail_lim i u h hu hh) δ hδ)


lemma upwards (a : ℕ → Word) (t : ℕ → ℕ)
    (ha : ∀ᶠ n in atTop, (a n).length<t n ∧ t n≤2*n ∧ (completions n (a n)).Nonempty)
    (hk : Tendsto (fun n => ((a n).length:ℝ)/n) atTop (𝓝 0))
    (ht : Tendsto (fun n => ((a n).length:ℝ)/t n) atTop (𝓝 0)) :
    Tendsto (fun n => |stepProbability (completions n (a n)) (t n) U -
      stepProbability (univ : Finset (PathOfSize n)) (t n) U|) atTop (𝓝 0) := by
  let h := fun n => height (a n)
  let u := fun n => remaining n (a n)
  let v := fun n => u n+(h n+1)/2
  have hh : Tendsto (fun n => (h n:ℝ)/n) atTop (𝓝 0) :=
    small_nat _ _ (fun n => by dsimp [h,height]; have := count_length (a n);omega) hk
  have hc := small_nat (fun n => (a n).count U) _ (fun n => by have := count_length (a n); omega) hk
  have hid : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (show n≠0 by omega) : (n:ℝ)≠0)).symm
  have hz : Tendsto (fun n : ℕ => ((0:ℕ):ℝ)/n) atTop (𝓝 0) := by simp
  have hu : Tendsto (fun n => (u n:ℝ)/n) atTop (𝓝 1) := by
    have hsub := hid.sub hc
    simp only [sub_zero] at hsub
    apply hsub.congr'
    filter_upwards [ha] with n hn
    dsimp [u,remaining]
    rw [Nat.cast_sub (prefix_info hn.2.2).1,sub_div]
  have hv : Tendsto (fun n => (v n:ℝ)/n) atTop (𝓝 1) := by
    have hplus : Tendsto (fun n => (((h n+1:ℕ):ℝ))/n) atTop (𝓝 0) := by
      simpa [add_div] using hh.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1)
    have hhalf := small_nat (fun n => (h n+1)/2) (fun n => h n+1) (fun n => Nat.div_le_self ..) hplus
    simpa [v,add_div] using hu.add hhalf
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/8
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨k,hK⟩ := (Metric.tendsto_atTop.mp bd_large) δ hδ
  let M := 2*k
  have hM : |bd M-1/2|<δ := hK k le_rfl
  have hnear := ht.eventually_lt_const (show (0:ℝ)<1/((M:ℝ)+2) by positivity)
  filter_upwards [ha,hnear,close_tail u h hu hh M hδ,close_tail id (fun _ => 0) hid hz M hδ,
    close_tail v (fun _ => 0) hv hz M hδ] with n hn hnear hC hA hW
  obtain ⟨hkt,htn,hn⟩ := hn
  have hnon : (univ : Finset (PathOfSize n)).Nonempty := hn.mono (subset_univ _)
  have hinfo := (prefix_info hn).2.2.2
  change 2*u n+h n=2*n-(a n).length at hinfo
  let r := 2*n-t n
  simp only [Real.dist_eq,sub_zero,abs_abs]
  by_cases he : (a n).length=0
  · rw [List.length_eq_zero_iff.mp he,empty_completions,sub_self,abs_zero]
    exact hε
  have ht1 : 0<t n := by omega
  have hbig : (a n).length+M<t n := by
    have he' : (1:ℝ)≤(a n).length := by exact_mod_cast (show 1≤(a n).length by omega)
    have ht' : (0:ℝ)<t n := by exact_mod_cast ht1
    have hmul := (div_lt_div_iff₀ ht' (by positivity : (0:ℝ)<(M:ℝ)+2)).mp hnear
    have hm : ((a n).length:ℝ)+M<t n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr he') (show 0≤(M:ℝ) by positivity)]
    exact_mod_cast hm
  rw [prefix_tail hn hkt htn,univ_tail hnon ht1 htn]
  change |tail (2*u n+h n) (h n) r - tail (2*n) 0 r|<ε
  simp only [id_eq,add_zero] at hA hW
  by_cases hr : r≤M
  · have h₁ := abs_lt.mp (hC r (mem_range.mpr (by omega)))
    have h₂ := abs_lt.mp (hA r (mem_range.mpr (by omega)))
    apply abs_lt.mpr
    dsimp [δ] at *
    constructor <;> linarith
  · have hr' : M≤r := by omega
    have hs : r+M<2*u n+h n := by dsimp [r]; omega
    have h₁ := between_bounds (u n) (h n) r M hr' hs
    have h₂ := between_bounds n 0 r M hr' (by dsimp [r]; omega)
    simp only [zero_add,Nat.reduceDiv,add_zero] at h₂
    have hrM : M∈range (M+1) := mem_range.mpr (by omega)
    have h₃ := abs_lt.mp (hC M hrM)
    have h₄ := abs_lt.mp (hA M hrM)
    have h₅ := abs_lt.mp (hW M hrM)
    change _ ∧ _ ≤ 1-tail (2*v n) 0 M at h₁
    have h₆ := abs_lt.mp hM
    apply abs_lt.mpr
    dsimp [δ] at *
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end OMA.Aux127029

open OMA.S_mo_127029 OMA.Aux127029 Finset Filter DyckStep
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_127029.main := by
  intro a t ha hk ht x
  have hup := upwards a t ha hk ht
  cases x with
  | U => exact hup
  | D =>
    apply hup.congr'
    filter_upwards [ha] with n hn
    obtain ⟨hkt,htn,hn⟩ := hn
    have hpos : 0<t n := by omega
    have hc := step_add _ hn hpos htn
    have hA := step_add _ (hn.mono (Finset.subset_univ _)) hpos htn
    rw [show stepProbability (completions n (a n)) (t n) D -
      stepProbability univ (t n) D =
      -(stepProbability (completions n (a n)) (t n) U-stepProbability univ (t n) U) by linarith,abs_neg]

