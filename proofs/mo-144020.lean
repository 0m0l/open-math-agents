import OMAStatements.S_mo_144020
import Mathlib

-- Problem: mo-144020
-- Upstream: https://mathoverflow.net/questions/144020
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_144020 Finset
namespace OMA.Aux_mo_144020
variable {c : ℕ} {M D : Type} [AddCommGroup M] [Ring D] [Module D M]
  (i j : Fin c) (w : KoszulChain c M) (s : Finset (Fin c))

lemma si (h : i ∉ s) : koszulSign j (insert i s) =
    if i < j then -koszulSign j s else koszulSign j s := by
  unfold koszulSign
  rw [filter_insert]
  split <;> simp_all [pow_succ]

lemma ss : koszulSign i s * koszulSign i s = 1 := by
  unfold koszulSign
  rw [← mul_pow]
  simp

lemma se (hi : i ∈ s) : koszulSign j (s.erase i) =
    if i < j then -koszulSign j s else koszulSign j s := by
  have h := si i j (s.erase i) (notMem_erase _ _)
  rw [insert_erase hi] at h
  split_ifs at * <;> omega

lemma cc (h : i < j) : koszulContr i (koszulContr j w) =
    -koszulContr j (koszulContr i w) := by
  funext t
  by_cases a : i ∈ t
  · simp [koszulContr, a]
  by_cases b : j ∈ t
  · simp [koszulContr, b]
  simp [koszulContr, a,b,h.ne,h.ne',si i j t a,si j i t b,h,h.not_gt,
    smul_smul, insert_comm i j, mul_comm (koszulSign i t)]

lemma cw : koszulContr i (koszulWedge j w) + koszulWedge j (koszulContr i w) =
    if i = j then w else 0 := by
  funext t
  by_cases e : i = j
  · subst j
    by_cases a : i ∈ t
    · simp [koszulContr,koszulWedge,a,se i i t a,smul_smul,ss]
    · simp [koszulContr,koszulWedge,a,si i i t a,smul_smul,ss]
  by_cases a : i ∈ t
  · simp [koszulContr,koszulWedge,a,e]
  by_cases b : j ∈ t
  · rcases lt_or_gt_of_ne e with l|l <;>
      simp [koszulContr,koszulWedge,a,b,e,Ne.symm e,si i j t a,se j i t b,l,l.not_gt,
        erase_insert_of_ne e,smul_smul,mul_comm (koszulSign i t)]
  · simp [koszulContr,koszulWedge,b,e,Ne.symm e]

abbrev K (c : ℕ) (M : Type) := KoszulChain c M

def C : K c M →+ K c M where
  toFun := koszulContr i
  map_zero' := by ext; simp [koszulContr]
  map_add' := by intros; ext; simp [koszulContr,smul_add]; split <;> simp

def W : K c M →+ K c M where
  toFun := koszulWedge i
  map_zero' := by ext; simp [koszulWedge]
  map_add' := by intros; ext; simp [koszulWedge,smul_add]; split <;> simp

lemma cs (d : D) : C i (d • w) = d • C i w := by
  funext t
  change koszulContr i (d • w) t = d • koszulContr i w t
  simp [koszulContr,smul_comm d]

lemma ws (d : D) : W i (d • w) = d • W i w := by
  funext t
  change koszulWedge i (d • w) t = d • koszulWedge i w t
  simp [koszulWedge,smul_comm d]

variable (x : Fin c → D)
def dK : K c M →+ K c M where
  toFun w := ∑ i, x i • C i w
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,sum_add_distrib]

lemma de : koszulDiff x w = dK x w := by
  change _ = ∑ i, x i • C i w
  funext t
  simp only [koszulDiff,Finset.sum_apply,Pi.smul_apply]
  rfl

lemma ds : dK x w = ∑ i, x i • C i w := rfl

lemma diag : C i (C i w) = 0 := by
  funext t
  change koszulContr i (koszulContr i w) t = 0
  simp [koszulContr]

lemma anti : C i (C j w) = -C j (C i w) := by
  rcases lt_trichotomy i j with h|h|h
  · exact cc i j w h
  · subst j; simp [diag]
  · have e : C j (C i w) = -C i (C j w) := cc j i w h
    rw [e,neg_neg]

lemma dc : dK x (C i w) = - C i (dK x w) := by
  simp only [ds,map_sum,cs,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [anti j i,smul_neg]

lemma dw : dK x (W j w) = x j • w - W j (dK x w) := by
  apply eq_sub_of_add_eq
  simp only [ds,map_sum,ws,← sum_add_distrib,← smul_add]
  have h (i : Fin c) : C i (W j w) + W j (C i w) = if i = j then w else 0 := cw i j w
  simp [h,smul_ite]

lemma square (hx : ∀ i j, x i * x j = x j * x i) : dK x (dK x w) = 0 := by
  simp only [ds,map_sum,cs,smul_smul]
  rw [← sum_product']
  apply sum_involution (fun p _ => p.swap)
  · rintro ⟨a,b⟩ _
    dsimp
    rw [anti a b,smul_neg,hx a b,add_neg_cancel]
  · rintro ⟨a,b⟩ _ hn hh
    simp at hh
    obtain ⟨rfl,_⟩ := hh
    simp [diag] at hn
  · simp
  · simp

lemma commD (d : D) (h : ∀ i, x i * d = d * x i) :
    dK x (d • w) = d • dK x w := by
  simp only [ds,cs,Finset.smul_sum,smul_smul,h]

lemma liftE (a : D) (A : Fin c → Fin c → D) :
    koszulLieLift a A w = a • w + ∑ j, ∑ k, A j k • W k (C j w) := by
  funext t
  simp only [koszulLieLift, Pi.add_apply, Finset.sum_apply,Pi.smul_apply]
  rfl

lemma delta (a : D) : a • dK x w - dK x (a • w) =
    ∑ j, (a * x j - x j * a) • C j w := by
  simp only [ds,cs,Finset.smul_sum,smul_smul,sub_smul,sum_sub_distrib]

lemma chain (a : D) (A : Fin c → Fin c → D)
    (ha : ∀ j, a * x j - x j * a = ∑ k, x k * A j k)
    (hA : ∀ i j k, x i * A j k = A j k * x i) :
    koszulDiff x (koszulLieLift a A w) = koszulLieLift a A (koszulDiff x w) := by
  simp only [de,liftE,map_add,map_sum]
  have h (j k : Fin c) : dK x (A j k • W k (C j w)) =
      (x k * A j k) • C j w + A j k • W k (C j (dK x w)) := by
    rw [commD _ x _ (fun i => hA i j k),dw,dc,map_neg,sub_neg_eq_add,smul_add,
      smul_smul,hA k j k]
  simp only [h,sum_add_distrib,← sum_smul,← ha,← delta]
  abel

lemma nullE (ξ : Fin c → D) :
    koszulNullHomotopy ξ w = ∑ k, W k (ξ k • w) := by
  funext t
  simp only [koszulNullHomotopy,Finset.sum_apply]
  rfl

lemma nullH (ξ : Fin c → D) (A : Fin c → Fin c → D)
    (ha : ∀ j k, ξ k * x j - x j * ξ k = A j k) :
    koszulDiff x (koszulNullHomotopy ξ w) + koszulNullHomotopy ξ (koszulDiff x w) =
    koszulLieLift (∑ k, x k * ξ k) A w := by
  simp only [de,nullE,liftE,map_sum,sum_smul]
  rw [sum_comm (f := fun j k => A j k • W k (C j w)),← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [dw,smul_smul,sub_add,← map_sub]
  rw [← neg_sub (ξ k • dK x w),delta,map_neg,sub_neg_eq_add]
  simp only [ha,map_sum,ws]

lemma degree (q : ℕ) (hw : IsHomog (q+1) w) : IsHomog q (koszulDiff x w) := by
  intro t ht
  apply sum_eq_zero
  intro a _
  by_cases h : a ∈ t
  · simp [koszulContr,h]
  · simp [koszulContr,h,hw _ (by rw [card_insert_of_notMem h]; omega)]

lemma liftDeg (a : D) (A : Fin c → Fin c → D) (q : ℕ) (hw : IsHomog q w) :
    IsHomog q (koszulLieLift a A w) := by
  intro t ht
  unfold koszulLieLift
  rw [hw t ht,smul_zero,zero_add]
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  unfold koszulWedge koszulContr
  split
  · rename_i hk
    split
    · simp
    · rename_i hj
      rw [hw _ (by rw [card_insert_of_notMem hj,card_erase_of_mem hk]
                   have := card_pos.mpr (show t.Nonempty from ⟨k,hk⟩)
                   omega)]
      simp
  · simp

lemma leib (a f : D) (A : Fin c → Fin c → D) (h : ∀ j k, A j k * f = f * A j k) :
    koszulLieLift a A (koszulMap (fun m => f • m) w) =
    f • koszulLieLift a A w + (a * f - f * a) • w := by
  change koszulLieLift a A (f • w) = _
  simp only [liftE,cs,ws,smul_add,Finset.smul_sum,smul_smul,h,sub_smul]
  abel

variable {B : Type} [AddCommGroup B]
abbrev V (c : ℕ) (B : Type) := K c ((Fin c → ℕ) → B)
variable (v : V c B) (b : Fin c → ℕ) (p : Fin c)

def up := Function.update b p (b p + 1)
def dn := Function.update b p (b p - 1)

def term (t : Finset (Fin c)) (z : Fin c → ℕ) (a : Fin c) : B :=
  if 0 < z a ∧ a ∉ t then koszulSign a t • v (insert a t) (dn z a) else 0

lemma pd : pbwKoszulDiff v s b = ∑ a, term v s b a := by
  apply sum_congr rfl
  intro a _
  by_cases h : a ∈ s <;> simp [term,pbwShift,koszulContr,h,dn]

def First (t : Finset (Fin c)) (z : Fin c → ℕ) (a : Fin c) :=
  (a ∈ t ∨ 0 < z a) ∧ ∀ i, i < a → i ∉ t ∧ z i = 0

lemma he (h : First s b p) : pbwHomotopy v s b =
    if p ∈ s then v (s.erase p) (up b p) else 0 := by
  unfold pbwHomotopy
  split
  · rename_i hn
    have hm := min'_mem s hn
    have hl : p ≤ s.min' hn := le_of_not_gt fun l => (h.2 _ l).1 hm
    by_cases hp : p ∈ s
    · have eq := le_antisymm (min'_le s p hp) hl
      rw [if_pos hp,if_pos (by rw [eq]; exact fun i l => (h.2 i l).2)]
      simp [eq,up]
    · have lt := lt_of_le_of_ne hl (by rintro rfl; contradiction)
      rw [if_neg hp,if_neg (fun H => (h.1.resolve_left hp).ne' (H p lt))]
  · rename_i hn
    rw [if_neg (fun hp => hn ⟨p,hp⟩)]

lemma nextF (h : First s b p) (hi : 0 < b i) : First (insert i s) (dn b i) p := by
  have l : p ≤ i := le_of_not_gt fun e => hi.ne' (h.2 i e).2
  constructor
  · by_cases e : p = i
    · simp [e]
    · simp [dn,e,h.1]
  · intro j hj
    have e := (hj.trans_le l).ne
    simp [dn,e,(h.2 j hj).1,(h.2 j hj).2]

lemma oneS (h : First s b p) : koszulSign p s = 1 := by
  have hf : s.filter (· < p) = ∅ := by
    ext a
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun ha => (h.2 a ha.2).1 ha.1
  simp [koszulSign,hf]

lemma updn (hi : 0 < b i) : up (dn b i) i = b := by
  funext j
  by_cases e : j = i <;> simp [up,dn,e,Nat.sub_add_cancel hi]

lemma dnup : dn (up b i) i = b := by
  funext j
  by_cases e : j = i <;> simp [up,dn,e]

lemma swapU (e : i ≠ p) : up (dn b i) p = dn (up b p) i := by
  funext j
  by_cases a : j = i
  · simp [up,dn,a,e]
  by_cases d : j = p <;> simp [up,dn,d,a,e.symm]

lemma cancelT (h : First s b p) (hp : p ∈ s) (e : i ≠ p) :
    term (pbwHomotopy v) s b i + term v (s.erase p) (up b p) i = 0 := by
  have u : up b p i = b i := by simp [up,e]
  by_cases a : 0 < b i ∧ i ∉ s
  · have l : p < i := lt_of_le_of_ne (le_of_not_gt fun r => a.1.ne' (h.2 i r).2) e.symm
    unfold term
    rw [if_pos a,he _ _ _ p (nextF i s b p h a.1)]
    simp [hp,u,a.1,a.2,e,se p i s hp,l,erase_insert_of_ne e,swapU i b p e]
  · simp [term,u,e,a]

lemma contract (hn : s ≠ ∅ ∨ b ≠ 0) :
    pbwKoszulDiff (pbwHomotopy v) s b + pbwHomotopy (pbwKoszulDiff v) s b = v s b := by
  let t := univ.filter (fun i => i ∈ s ∨ 0 < b i)
  have ht : t.Nonempty := by
    rcases hn with a|a
    · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr a
      exact ⟨i, by simp [t,hi]⟩
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp a
      exact ⟨i, by simp [t,Nat.pos_of_ne_zero (show b i ≠ 0 from hi)]⟩
  let k := t.min' ht
  have h : First s b k := by
    refine ⟨(mem_filter.mp (min'_mem t ht)).2,fun i l => ?_⟩
    have a : i ∉ t := fun m => l.not_ge (min'_le t i m)
    simpa [t] using a
  rw [pd,he s _ b k h]
  by_cases hk : k ∈ s
  · rw [if_pos hk,pd,← sum_add_distrib,sum_eq_single k]
    · have hsign : koszulSign k (s.erase k) = 1 := by rw [se k k s hk]; simp [oneS s b k h]
      have hu : 0 < up b k k := by simp [up]
      simp [term,hk,hu,hsign,dnup,insert_erase hk]
    · exact fun i _ e => cancelT i s v b k h hk e
    · simp
  · rw [if_neg hk,add_zero,sum_eq_single k]
    · have a := h.1.resolve_left hk
      unfold term
      rw [if_pos ⟨a,hk⟩,he _ _ _ k (nextF k s b k h a)]
      simp [hk,oneS s b k h,updn k b a]
    · intro i _ e
      unfold term
      split
      · rename_i hi
        rw [he _ _ _ k (nextF i s b k h hi.1)]
        simp [hk,Ne.symm e]
      · rfl
    · simp

lemma hd (q : ℕ) (h : IsHomog q v) : IsHomog (q+1) (pbwHomotopy v) := by
  intro t ht
  funext z
  unfold pbwHomotopy
  split
  · rename_i hn
    rw [h _ (by rw [card_erase_of_mem (min'_mem t hn)]; have := card_pos.mpr hn; omega)]
    simp
  · rfl

lemma exactK (hz : v ∅ 0 = 0) (hc : pbwKoszulDiff v = 0) :
    pbwKoszulDiff (pbwHomotopy v) = v := by
  funext t z
  by_cases hn : t ≠ ∅ ∨ z ≠ 0
  · have a := contract t v z hn
    rw [hc] at a
    simpa [pbwHomotopy] using a
  · push Not at hn
    rw [hn.1,hn.2,hz,pd]
    simp [term]

lemma bim (a r : D) (u : K c D) (ha : ∀ i, a * x i = x i * a) :
    koszulDiff x (koszulMap (fun p => a * p * r) u) s =
    a * koszulDiff x u s * r := by
  simp only [koszulDiff,mul_sum, sum_mul,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · simp [koszulContr,h]
  · simp only [koszulContr,h,if_false,koszulMap]
    rw [← smul_mul_assoc,← mul_smul_comm,← mul_assoc,← mul_assoc,← ha]
    simp [mul_assoc]

lemma pair (u : K c D) (m : M) :
    koszulDiff x (koszulMap (fun p => p • m) u) s = koszulDiff x u s • m := by
  simp only [koszulDiff,sum_smul,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · simp [koszulContr,h]
  · simp only [koszulContr,h,if_false,koszulMap,mul_smul,smul_assoc]

open Polynomial
lemma sign0 (t : Finset (Fin 1)) : koszulSign 0 t = 1 := by
  simp [koszulSign]

lemma polyBad : ∃ u : KoszulChain 1 (Polynomial ℤ), IsHomog 1 u ∧
    polyKoszulDiff (koszulMap polyEuler u) ≠ koszulMap polyEuler (polyKoszulDiff u) := by
  refine ⟨fun t => if t.card = 1 then 1 else 0, fun t h => if_neg h, fun h => ?_⟩
  have a := congrFun h ∅
  simp [polyKoszulDiff,koszulMap,polyEuler,koszulContr,sign0] at a
  exact X_ne_zero a.symm

lemma polyC (u : KoszulChain 1 (Polynomial ℤ)) :
    polyKoszulDiff (polyEulerLift u) = polyEulerLift (polyKoszulDiff u) := by
  funext t
  by_cases h : (0 : Fin 1) ∈ t <;>
    simp [polyKoszulDiff,polyEulerLift,polyEuler,koszulContr,koszulWedge,sign0,h,
      insert_erase,derivative_mul,add_comm]

lemma polyH (u : KoszulChain 1 (Polynomial ℤ)) (t : Finset (Fin 1)) :
    polyKoszulDiff (koszulWedge 0 (koszulMap Polynomial.derivative u)) t +
    koszulWedge 0 (koszulMap Polynomial.derivative (polyKoszulDiff u)) t = polyEulerLift u t := by
  by_cases h : (0 : Fin 1) ∈ t <;>
    simp [polyKoszulDiff,polyEulerLift,polyEuler,koszulContr,koszulWedge,sign0,h,
      koszulMap,insert_erase,derivative_mul,add_comm]

end OMA.Aux_mo_144020

open OMA.Aux_mo_144020

theorem OMA.solution : type_of% @OMA.S_mo_144020.main := by
  refine ⟨?_,?_,?_,polyBad,polyC,polyH⟩
  · intro c D M _ _ _ x hx
    refine ⟨?_,fun q w => degree w x q,?_,?_,?_⟩
    · intro w
      rw [de,de,square w x hx]
    · intro j w s
      rw [de,de]
      exact congrFun (show dK x (W j w) + W j (dK x w) = x j • w by
        rw [dw,sub_add_cancel]) s
    · intro a A ha hA
      refine ⟨fun q w => liftDeg w a A q,fun w => chain w x a A ha hA,?_,?_⟩
      · intro f w s hf
        exact congrFun (leib w a f A hf) s
      · intro f w s
        simp only [koszulLieLift,smul_add,Finset.smul_sum,smul_smul]
    · intro ξ A h w s
      exact congrFun (nullH w x ξ A h) s
  · intro c B _
    refine ⟨?_,?_,?_⟩
    · intro v s b hn
      apply contract
      exact hn.imp_right fun h e => h (Finsupp.ext fun i => congrFun e i)
    · intro q v h hc
      exact ⟨hd v _ h,exactK v (by rw [h ∅ (by simp)]; rfl) hc⟩
    · intro v h
      constructor
      · intro hz
        refine ⟨_,hd v 0 h,exactK v hz ?_⟩
        funext s b
        rw [pd]
        apply sum_eq_zero
        intro i _
        simp [term,h (insert i s) (by simp)]
      · rintro ⟨u,_,rfl⟩
        rw [pd]
        simp [term]
  · intro c Y X M _ _ _ _ f x hf
    refine ⟨fun q r w s => bim s x (f q) r w (hf q),?_⟩
    intro q r w m s
    exact ⟨mul_smul _ _ _,mul_smul _ _ _,pair s x w m⟩
