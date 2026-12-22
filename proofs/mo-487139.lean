import OMAStatements.S_mo_487139
import Mathlib

namespace Frog
open OMA.S_mo_487139

def B (k n : Nat) := ∑ j ∈ Finset.range k, (n+1-2^j)

lemma B_zero (k : Nat) : B k 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have := Nat.two_pow_pos j
  omega

lemma branch (k a b : Nat) : B k (a+b+1) ≤ (a+b+1) + B k a + B k b := by
  cases k with
  | zero => simp [B]
  | succ k =>
    have h : (∑ j ∈ Finset.range k, (a+b+1+1-2^(j+1))) ≤
        (∑ j ∈ Finset.range k, (a+1-2^j)) + (∑ j ∈ Finset.range k, (b+1-2^j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rw [pow_succ]
      omega
    unfold B
    rw [Finset.sum_range_succ', Finset.sum_range_succ (f := fun j => a+1-2^j), Finset.sum_range_succ (f := fun j => b+1-2^j)]
    simp only [pow_zero] at *
    omega

def cap : List Nat → Nat
  | [] => 0
  | h :: t => h-t.length+cap t

def Good (l : List Nat) := ∀ u v w : List Nat, l = u ++ v ++ w → v.length ≤ cap v

lemma peak {l : List Nat} (hl : 0 < cap l) : ∃ a h b, l = a ++ h::b ∧ b.length < h ∧ cap l = h-b.length+cap b := by
  induction l with
  | nil => simp [cap] at hl
  | cons x xs ih =>
    by_cases q : xs.length < x
    · exact ⟨[], x, xs, rfl, q, rfl⟩
    · have e : cap (x::xs) = cap xs := by simp [cap, Nat.sub_eq_zero_of_le (by omega : x ≤ xs.length)]
      obtain ⟨a,h,b,eq,hb,hc⟩ := ih (by omega)
      exact ⟨x::a, h, b, by simp [eq], hb, e.trans hc⟩

lemma good_part {l a b c : List Nat} (hl : Good l) (e : l = a++b++c) : Good b := by
  intro u v w h
  apply hl (a++u) v (w++c)
  simp [e,h,List.append_assoc]

lemma bound (k : Nat) (l : List Nat) (hl : Good l) : B k l.length + cap l ≤ l.sum + l.length := by
  have allc : l.length ≤ cap l := hl [] l [] (by simp)
  by_cases h : l = []
  · subst l
    simp [cap,B_zero]
  · have pos : 0 < l.length := List.length_pos_iff.mpr h
    obtain ⟨a,x,b,e,hx,ec⟩ := peak (l := l) (by omega)
    have ea : Good a := good_part (a := []) (c := x::b) hl (by simpa using e)
    have eb : Good b := good_part (a := a++[x]) (c := []) hl (by simpa using e)
    have xa := bound k a ea
    have xb := bound k b eb
    have ca : a.length ≤ cap a := ea [] a [] (by simp)
    have cc := branch k a.length b.length
    have el : l.length = a.length+b.length+1 := by simp [e]; omega
    have es : l.sum = a.sum+x+b.sum := by simp [e]; omega
    rw [el] at *
    omega
termination_by l.length
decreasing_by all_goals simp_all <;> omega

lemma hop_eq {p : Population} {x y : Nat} (h : x < y) (hp : 0 < p x) (z : Nat) :
    hop p x y z + (if z = x then 1 else 0) = p z + (if z = y then 1 else 0) := by
  by_cases hx : z = x
  · subst z; simp [hop,ne_of_lt h]; omega
  · simp [hop,hx]; split <;> omega

def total (p : Population) (S : Finset Nat) := ∑ z ∈ S, p z

lemma totalHop {p : Population} {x y : Nat} (h : x < y) (hp : 0 < p x) (S : Finset Nat) :
    total (hop p x y) S + (if x ∈ S then 1 else 0) = total p S + (if y ∈ S then 1 else 0) := by
  simpa [total,Finset.sum_add_distrib] using
    (Finset.sum_congr rfl (fun z (_ : z ∈ S) => hop_eq h hp z))

lemma occAux {n} {p q : Population} {ms} (h : Plays n p ms q) (z : Nat) : p z ≤ (ms.map Prod.fst).count z + q z := by
  induction h with
  | done => simp
  | @step p q x y rest hxy hy hn tail ih =>
    have H := hop_eq hxy (by omega : 0 < p x) z
    by_cases hz : z = x
    · subst z
      simp only [List.map_cons,List.count_cons_self]
      simp [ne_of_lt hxy] at H
      omega
    · simp [List.count_cons,beq_iff_eq,hz,Ne.symm hz]
      simp [hz] at H
      omega

lemma occ_le {n} {p : Population} {ms} (h : Plays n p ms (pile n n)) (z : Nat) (hz : z < n) : p z ≤ (ms.map Prod.fst).count z := by
  simpa [pile,ne_of_lt hz] using occAux h z

def capacity (l : List Nat) (s e : Nat) := ∑ t ∈ Finset.Ico s e, (l.count t - (e-1-t))

lemma nextCap (x : Nat) (l : List Nat) (s e : Nat) : capacity (x::l) s e = capacity l s e + (if x ∈ Finset.Ico s e ∧ e-1-x ≤ l.count x then 1 else 0) := by
  unfold capacity
  have eq : ∀ t ∈ Finset.Ico s e, (x::l).count t - (e-1-t) = l.count t - (e-1-t) + (if t=x then (if e-1-x ≤ l.count x then 1 else 0) else 0) := by
    intro t _
    by_cases h : t=x
    · subst t; simp; split <;> omega
    · simp [h,Ne.symm h]
  rw [Finset.sum_congr rfl eq, Finset.sum_add_distrib]
  simp
  split <;> split <;> simp_all

lemma capRun {n} {p q : Population} {ms} (h : Plays n p ms q) (s e : Nat) (hs : s ≤ e) (he : e ≤ n) :
    (∀ z < n, q z = 0) → min (e-s) (total p (Finset.range s)) + total p (Finset.Ico s e) ≤ capacity (ms.map Prod.fst) s e := by
  induction h with
  | done p =>
    intro ht
    have h1 : total p (Finset.range s) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have := Finset.mem_range.mp hz
      exact ht z (by omega)
    have h2 : total p (Finset.Ico s e) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have := (Finset.mem_Ico.mp hz).2
      exact ht z (by omega)
    simp [h1,h2]
  | @step p q x y rest hxy hy hn tail ih =>
    intro ht
    have hi := ih ht
    have h1 := totalHop hxy (by omega : 0 < p x) (Finset.range s)
    have h2 := totalHop hxy (by omega : 0 < p x) (Finset.Ico s e)
    have ha := occAux (Plays.step hxy hy hn tail) x
    rw [ht x (by omega)] at ha
    have hb : x < s → p x ≤ total p (Finset.range s) := by
      intro hxs
      exact Finset.single_le_sum (fun b _ => Nat.zero_le (p b)) (Finset.mem_range.mpr hxs)
    simp only [Finset.mem_range,Finset.mem_Ico] at h1 h2
    simp only [List.map_cons,List.count_cons_self,add_zero] at ha
    rw [List.map_cons,nextCap]
    simp only [Finset.mem_Ico]
    split <;> split at h1 <;> split at h1 <;> split at h2 <;> split at h2 <;> omega

lemma capStart {n} {ms} (h : Plays n (pile 0 n) ms (pile n n)) (s e : Nat) (hs : 0<s) (hse : s≤e) (he : e≤n) : e-s ≤ capacity (ms.map Prod.fst) s e := by
  have hh := capRun h s e hse he (fun z hz => by simp [pile,ne_of_lt hz])
  simpa [total,pile,hs,show ¬s≤0 by omega, Nat.min_eq_left (by omega : e-s≤n)] using hh

def heights (l : List Nat) (s d : Nat) := (List.range' s d).map l.count

lemma capHeights (l : List Nat) (s d : Nat) : cap (heights l s d) = capacity l s (s+d) := by
  induction d generalizing s with
  | zero => simp [heights,capacity,cap]
  | succ d ih =>
    simp only [heights,List.range'_succ,List.map_cons,cap,List.length_map,List.length_range']
    change _ + cap (heights l (s+1) d) = _
    rw [ih]
    unfold capacity
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s+(d+1))]
    simp [Nat.add_comm,Nat.add_left_comm]

lemma hAdd (l : List Nat) (s a b : Nat) : heights l s (a+b) = heights l s a ++ heights l (s+a) b := by
  induction a generalizing s with
  | zero => simp [heights]
  | succ a ih =>
    rw [Nat.succ_add]; simp only [heights,List.range'_succ,List.map_cons,List.cons_append]
    simpa [heights,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg (List.cons (l.count s)) (ih (s+1))

lemma goodH {l : List Nat} {n : Nat} (H : ∀ s e, 0<s → s≤e → e≤n → e-s ≤ capacity l s e) (hn : 0<n) : Good (heights l 1 (n-1)) := by
  intro u v w h
  have el := congrArg List.length h
  simp [heights] at el
  have ep : n-1 = u.length + v.length + w.length := by omega
  have e : heights l 1 (n-1) = heights l 1 u.length ++ heights l (1+u.length) v.length ++ heights l (1+u.length+v.length) w.length := by
    rw [ep,hAdd,hAdd l 1 u.length]; simp [Nat.add_assoc]
  have vv := congrArg (fun z => (z.drop u.length).take v.length) (h.symm.trans e)
  simp [heights,List.append_assoc] at vv
  have c := H (1+u.length) (1+u.length+v.length) (by omega) (by omega) (by omega)
  rw [vv]
  change _ ≤ cap (heights l (1+u.length) v.length)
  rw [capHeights]
  simpa using c

lemma sumCounts (l : List Nat) (s d : Nat) : (heights l s d).sum ≤ l.length := by
  have h : ∀ L : List Nat, L.Nodup → (L.map l.count).sum ≤ l.length := by
    intro L hn
    induction l with
    | nil => simp
    | cons x xs ih =>
      have zz : (L.map (x::xs).count).sum = (L.map xs.count).sum + L.count x := by
        clear ih hn
        induction L with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons,List.sum_cons]; rw [ih]
          simp only [List.count_cons,beq_iff_eq]; split <;> split <;> omega
      rw [zz]
      have := List.nodup_iff_count_le_one.mp hn x
      simp; omega
  exact h _ (List.nodup_range' _)

lemma lower {n} {ms} (hn : 0<n) (h : Plays n (pile 0 n) ms (pile n n)) (k : Nat) : n+B k (n-1) ≤ ms.length := by
  let l := ms.map Prod.fst
  let v := heights l 1 (n-1)
  have g : Good v := goodH (capStart h) hn
  have c := g [] v [] (by simp)
  have b := bound k v g
  have len : v.length = n-1 := by simp [v,heights]
  have o : n ≤ l.count 0 := by simpa [pile,l] using occ_le h 0 hn
  have sc := sumCounts l 0 n
  have sn : (heights l 0 n).sum = l.count 0 + v.sum := by
    cases n with
    | zero => omega
    | succ n => simp [heights,List.range'_succ,v]
  have el : l.length = ms.length := List.length_map _
  rw [len] at b c
  omega

lemma chain {f p q r u v} (h : Plays f p u q) (h' : Plays f q v r) : Plays f p (u ++ v) r := by
  induction h with
  | done => exact h'
  | step hxy hy hf tail ih => exact Plays.step hxy hy hf (ih h')

lemma pad {f p q l} (h : Plays f p l q) (r : Population) : Plays f (p+r) l (q+r) := by
  induction h with
  | done => exact Plays.done _
  | @step p q x y rest hxy hy hf tail ih =>
    have hp : 0 < p x := by omega
    have eq : hop (p+r) x y = hop p x y + r := by
      funext j
      simp only [hop,Pi.add_apply]
      split
      · rename_i hj
        subst j
        omega
      · split <;> omega
    exact Plays.step hxy (by simp only [Pi.add_apply]; omega) hf (eq.symm ▸ ih)

lemma widen {f g p q l} (h : Plays f p l q) (hg : f ≤ g) : Plays g p l q := by
  induction h with
  | done => exact Plays.done _
  | step hxy hy hf tail ih => exact Plays.step hxy hy (hf.trans hg) ih

def shift (d : Nat) (p : Population) : Population := fun j => if d ≤ j then p (j-d) else 0

lemma shiftPile (d x k : Nat) : shift d (pile x k) = pile (d+x) k := by
  funext j
  unfold shift pile
  split <;> split <;> simp_all <;> omega

lemma shifted {f p q l} (h : Plays f p l q) (d : Nat) :
    Plays (d+f) (shift d p) (l.map fun m => (d+m.1,d+m.2)) (shift d q) := by
  induction h with
  | done => exact Plays.done _
  | @step p q x y rest hxy hy hf tail ih =>
    have eq : hop (shift d p) (d+x) (d+y) = shift d (hop p x y) := by
      funext j
      unfold hop shift
      by_cases hj : d ≤ j
      · simp only [hj,if_true,show j = d+x ↔ j-d = x by omega,show j = d+y ↔ j-d = y by omega]
      · simp [hj,show j ≠ d+x by omega,show j ≠ d+y by omega]
    refine Plays.step (by omega : d+x<d+y) ?_ (by omega) (eq.symm ▸ ih)
    simp [shift]; omega

def two (x y a b : Nat) (p : Population) := pile x a + pile y b + p

lemma send (f x y k r c : Nat) (p : Population) (hxy : x<y) (hf : y≤f) (hr : y≤x+r+1) :
    ∃ l, l.length = k ∧ Plays f (two x y (k+r) c p) l (two x y r (c+k) p) := by
  induction k generalizing c with
  | zero => exact ⟨[],rfl,by simpa using Plays.done (finish := f) (two x y r c p)⟩
  | succ k ih =>
    obtain ⟨l,hl,h⟩ := ih (c+1)
    have eq : hop (two x y (k+1+r) c p) x y = two x y (k+r) (c+1) p := by
      funext j
      simp only [hop,two,Pi.add_apply,pile]
      by_cases hj : j = x
      · subst j; simp [ne_of_lt hxy]; omega
      · simp [hj]; split <;> omega
    have he : c+1+k = c+(k+1) := by omega
    rw [he] at h
    refine ⟨(x,y)::l,by simp [hl],Plays.step hxy ?_ hf (eq.symm ▸ h)⟩
    simp [two,pile,Pi.add_apply,ne_of_lt hxy]; omega

lemma combine {a b : Nat} (ha : 0<a) (hb : 0<b) {l r}
    (hl : Plays a (pile 0 a) l (pile a a)) (hr : Plays b (pile 0 b) r (pile b b)) :
    ∃ z, z.length = l.length+r.length+(a+b-1) ∧ Plays (a+b) (pile 0 (a+b)) z (pile (a+b) (a+b)) := by
  let n := a+b
  let extra := pile n 1
  obtain ⟨u,hu,pu⟩ := send n 0 a (b-1) a 0 extra ha (by dsimp [n]; omega) (by omega)
  obtain ⟨v,hv,pv⟩ := send n a n (a-1) b 1 0 (by dsimp [n]; omega) le_rfl (by dsimp [n]; omega)
  have pl := pad (widen hl (by dsimp [n]; omega : a≤n)) (pile a (b-1)+extra)
  have pr := pad (shifted hr a) (pile n a)
  rw [shiftPile,shiftPile] at pr
  simp only [Nat.add_zero] at pr
  change Plays n (pile a b + pile n a) _ (pile n b + pile n a) at pr
  have e0 : hop (pile 0 n) 0 n = two 0 a (b-1+a) 0 extra := by
    funext j
    simp only [two,pile,hop,Pi.add_apply,extra]
    by_cases hj : j=0
    · subst j; simp [show 0≠n by dsimp [n]; omega]; dsimp [n]; omega
    · simp [hj]
  have e1 : two 0 a a (0+(b-1)) extra = pile 0 a + (pile a (b-1)+extra) := by
    simp [two,add_assoc]
  have e2 : pile a a + (pile a (b-1)+extra) = two a n (a-1+b) 1 0 := by
    funext j
    simp only [two,pile,Pi.add_apply,Pi.zero_apply,extra]
    split <;> split <;> omega
  have e3 : two a n b (1+(a-1)) 0 = pile a b + pile n a := by
    simp [two,show 1+(a-1)=a by omega]
  have e4 : pile n b + pile n a = pile n n := by
    funext j
    simp only [pile,Pi.add_apply,n]
    split <;> omega
  rw [← e0,e1] at pu
  rw [← e2,e3] at pv
  rw [e4] at pr
  refine ⟨(0,n)::(u++l++v++r.map (fun m => (a+m.1,a+m.2))), ?_, ?_⟩
  · simp [hu,hv]; omega
  · refine Plays.step (by dsimp [n]; omega : 0<n) (by simp [pile]; exact le_rfl) le_rfl ?_
    exact chain (chain (chain pu pl) pv) pr

lemma binSplit (k a b : Nat) (ha : 0<a) (hb : 0<b) (h₁ : a≤b) (h₂ : b≤a+1) :
    B (k+1) (a+b-1) = a+b-1+B k (a-1)+B k (b-1) := by
  have eq : (∑ j ∈ Finset.range k, (a+b-2^(j+1))) =
      (∑ j ∈ Finset.range k, (a-2^j)) + (∑ j ∈ Finset.range k, (b-2^j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    omega
  simp only [B,show a+b-1+1=a+b by omega,show a-1+1=a by omega,show b-1+1=b by omega]
  rw [Finset.sum_range_succ',pow_zero,eq]
  omega

lemma geom (m : Nat) : (∑ j ∈ Finset.range m, (2:Nat)^j) + 1 = 2^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,pow_succ]; omega

lemma formula (n : Nat) (hn : 0<n) : n+B (Nat.clog 2 n) (n-1) = conjecturedCount n := by
  let k := Nat.clog 2 n
  have hpow : ∀ j ∈ Finset.range k, 2^j ≤ n := by
    intro j hj
    have e : j < Nat.clog 2 n := Finset.mem_range.mp hj
    have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp e
    omega
  have he : B k (n-1) + (∑ j ∈ Finset.range k, (2:Nat)^j) = n*k := by
    rw [B,← Finset.sum_add_distrib]
    simp only [show n-1+1=n by omega]
    calc
      _ = ∑ j ∈ Finset.range k, n := Finset.sum_congr rfl (fun j hj => by have := hpow j hj; omega)
      _ = _ := by simp [Nat.mul_comm]
  have g := geom k
  unfold conjecturedCount
  change n+B k (n-1) = 1+n*(k+1)-2^k
  rw [Nat.mul_succ]
  omega

lemma one (k : Nat) : ∃ l, l.length = 1+B k 0 ∧ Plays 1 (pile 0 1) l (pile 1 1) := by
  refine ⟨[(0,1)],by simp [B_zero],Plays.step (by decide : 0<1) (by simp [pile]) le_rfl ?_⟩
  have hp : hop (pile 0 1) 0 1 = pile 1 1 := by
    funext j
    rcases eq_or_ne j 0 with h | h <;> simp [hop,pile,h]
  rw [hp]
  exact Plays.done _

lemma upper (k n : Nat) (hn : 0<n) (hk : n≤2^k) :
    ∃ l, l.length = n+B k (n-1) ∧ Plays n (pile 0 n) l (pile n n) := by
  induction k generalizing n with
  | zero =>
    have h : n=1 := by simp at hk; omega
    subst n
    exact one 0
  | succ k ih =>
    by_cases h : n=1
    · subst n; exact one (k+1)
    let a := n/2
    let b := n-a
    have e : a+b=n := by dsimp [b,a]; omega
    have ha : 0<a := by dsimp [a]; omega
    have hb : 0<b := by dsimp [b,a]; omega
    have h₁ : a≤b := by dsimp [b,a]; omega
    have h₂ : b≤a+1 := by dsimp [b,a]; omega
    rw [pow_succ] at hk
    obtain ⟨l,el,hl⟩ := ih a ha (by omega)
    obtain ⟨r,er,hr⟩ := ih b hb (by omega)
    obtain ⟨z,ez,hz⟩ := combine ha hb hl hr
    have eq := binSplit k a b ha hb h₁ h₂
    rw [e] at eq ez hz
    exact ⟨z,by omega,hz⟩

end Frog

open OMA.S_mo_487139 in
theorem OMA.solution : type_of% @OMA.S_mo_487139.main := by
  intro n hn
  rw [← Frog.formula n hn]
  refine ⟨Frog.upper _ n hn (Nat.le_pow_clog (by decide) n), ?_⟩
  intro m hm
  obtain ⟨l,rfl,hl⟩ := hm
  exact Frog.lower hn hl _