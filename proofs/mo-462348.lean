import OMAStatements.S_mo_462348
import Mathlib

-- Problem: mo-462348
-- Upstream: https://mathoverflow.net/questions/462348
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_462348
open OMA.S_mo_462348
variable {n : ℕ}

lemma app (l k : List (Fin (n+1))) (v : Fin (n+1) → ℤ) :
    applyWord (l ++ k) v = applyWord l (applyWord k v) := by
  induction l <;> simp [applyWord, *]

lemma inv (l : List (Fin (n+1))) (v : Fin (n+1) → ℤ) :
    applyWord l (applyWord l.reverse v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, app, applyWord, ih, applyWord, applyWord]
    funext a
    unfold simpleRefl
    split <;> simp only [Fin.ext_iff] <;> split_ifs <;> (try simp only [neg_neg]) <;> first | omega | exact congrArg v (Fin.ext (by (try dsimp only); omega))

lemma pref (m : ℕ) (h : m ≤ n) :
    (ascPrefix n m (by omega)).length = m ∧
    ∀ (v : Fin (n+1) → ℤ) a,
      applyWord (ascPrefix n m (by omega)) v a =
        if a = 0 then v ⟨m, by omega⟩ else if a.val ≤ m then v ⟨a.val-1, by omega⟩ else v a := by
  induction m with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro v a
    rw [ascPrefix, applyWord]
    simp only [Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega | exact congrArg v (Fin.ext (by simpa using ‹a.val = 0›))
  | succ m ih =>
    obtain ⟨hl, hv⟩ := ih (by omega)
    simp only [ascPrefix, List.length_append, hl, List.length_singleton, true_and]
    intro v a
    rw [app, hv, applyWord, applyWord]
    simp only [Fin.ext_iff, Fin.val_zero, simpleRefl, dif_pos (show m < n by omega)]
    split_ifs <;> first | rfl | omega | exact congrArg v (Fin.ext (by simp only; omega))

lemma act (v : Fin (n+1) → ℤ) (a : Fin (n+1)) :
    applyWord (weylWord n) v a = if a = 0 then -v a else v a := by
  let l := ascPrefix n n (by omega)
  let u := applyWord l.reverse v
  have H := (pref n (le_refl n)).2
  have e := congrFun (inv l v) a
  change applyWord l u a = v a at e
  unfold l at e
  rw [H] at e
  rw [weylWord, app, app, applyWord, applyWord, H]
  change (if a = 0 then simpleRefl (Fin.last n) u ⟨n,_⟩ else _) = _
  simp only [simpleRefl, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at e ⊢
  split_ifs at * <;> first | omega | exact e | exact congrArg Neg.neg e

lemma pos (v : Fin (n+1) → ℤ) (hv : isPosRootB v) :
    ∃ a, v a = 1 ∧ ∀ b, b < a → v b = 0 := by
  rcases hv with ⟨a,rfl⟩ | ⟨a,b,h,rfl|rfl⟩ <;>
    refine ⟨a, ?_, ?_⟩ <;> intros <;> simp only [rootBasis] <;> split_ifs <;> omega

lemma coord (r : Fin (2*n+1)) (a : Fin (n+1)) :
    convexRoot n r a = if a.val = 0 then 1 else if r.val+1 = a.val then -1
      else if r.val+a.val = 2*n+1 then 1 else 0 := by
  unfold convexRoot
  split_ifs <;> simp only [rootBasis, Fin.ext_iff, Fin.val_zero] <;> split_ifs <;> omega


lemma reflRoot (r : Fin (2*n+1)) :
    isPosRootB (convexRoot n r) ∧
    applyWord (weylWord n) (convexRoot n r) = negRoot (convexRoot n ⟨2*n-r.val,by omega⟩) := by
  constructor
  · unfold convexRoot
    split
    · exact Or.inr ⟨0, ⟨r.val+1,by omega⟩, by simp [Fin.lt_def], Or.inl rfl⟩
    split
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inr ⟨0, ⟨2*n+1-r.val,by omega⟩, by simp [Fin.lt_def]; omega, Or.inr rfl⟩
  · funext a
    rw [act]
    simp only [negRoot, coord, Fin.val_zero, Fin.ext_iff]
    split_ifs <;> omega

lemma inner (r s : Fin (2*n+1)) (h : r < s) :
    rootInner (convexRoot n r) (convexRoot n s) = if r.val+s.val = 2*n then 0 else 1 := by
  unfold rootInner
  conv_lhs =>
    arg 2
    ext a
    lhs
    unfold convexRoot
  by_cases hr : r.val < n
  · simp only [dif_pos hr, sub_mul, Finset.sum_sub_distrib, rootBasis, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, coord, Fin.val_zero]
    split_ifs <;> first | contradiction | omega
  by_cases he : r.val = n
  · simp only [dif_neg hr, dif_pos he, rootBasis, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, coord, Fin.val_zero]
    split_ifs <;> omega
  simp only [dif_neg hr, dif_neg he, add_mul, Finset.sum_add_distrib, rootBasis, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, coord, Fin.val_zero]
  split_ifs <;> omega

lemma paired (r s : Fin (2*n+1)) (h : r.val+s.val = 2*n) :
    (fun a => convexRoot n r a + convexRoot n s a) =
      fun a => 2 * rootBasis (0 : Fin (n+1)) a := by
  funext a
  simp only [coord, rootBasis, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

lemma support (r s u v : Fin (2*n+1)) (hr : r < u) (hu : u ≤ v) (hv : v < s)
    (e : (fun a => convexRoot n u a + convexRoot n v a) =
      (fun a => convexRoot n r a + convexRoot n s a)) :
    r.val+s.val = 2*n ∧ u.val+v.val = 2*n := by
  have H : r.val+s.val = 2*n := by
    rcases lt_trichotomy (r.val+s.val) (2*n) with h|h|h
    · have E := congrFun e ⟨r.val+1,by omega⟩
      simp only [coord] at E
      split_ifs at E <;> first | contradiction | omega
    · exact h
    · have E := congrFun e ⟨2*n+1-s.val,by omega⟩
      simp only [coord] at E
      split_ifs at E <;> first | contradiction | omega
  refine ⟨H, ?_⟩
  rw [paired r s H] at e
  rcases lt_trichotomy (u.val+v.val) (2*n) with h|h|h
  · have E := congrFun e ⟨u.val+1,by omega⟩
    simp only [coord, rootBasis, Fin.ext_iff, Fin.val_zero] at E
    split_ifs at E <;> first | contradiction | omega
  · exact h
  · have E := congrFun e ⟨2*n+1-v.val,by omega⟩
    simp only [coord, rootBasis, Fin.ext_iff, Fin.val_zero] at E
    split_ifs at E <;> first | contradiction | omega

lemma inversion (g : Fin (n+1) → ℤ) (p : isPosRootB g)
    (q : isPosRootB (negRoot (applyWord (weylWord n) g))) :
    ∃ r, g = convexRoot n r := by
  have hn : g 0 ≠ 0 := by
    intro hz
    obtain ⟨a,ha,ha'⟩ := pos _ p
    obtain ⟨b,hb,hb'⟩ := pos _ q
    have H (i) : negRoot (applyWord (weylWord n) g) i = -g i := by
      rw [negRoot,act]
      split <;> simp_all only [neg_zero]
    rw [H] at hb
    rcases lt_trichotomy a b with h|h|h
    · have e := hb' a h
      rw [H] at e
      omega
    · subst b; omega
    · have := ha' b h
      omega
  rcases p with ⟨a,rfl⟩ | ⟨a,b,h,hg⟩
  · have : a = 0 := by by_contra e; simp [rootBasis, Ne.symm e] at hn
    subst a
    exact ⟨⟨n,by omega⟩,by simp [convexRoot]⟩
  have hb : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) h).ne'
  have : a = 0 := by
    by_contra e
    rcases hg with rfl|rfl <;> simp [rootBasis, Ne.symm e, Ne.symm hb] at hn
  subst a
  simp only [Fin.lt_def, Fin.val_zero] at h
  rcases hg with rfl|rfl
  · refine ⟨⟨b.val-1,by omega⟩,?_⟩
    simp only [convexRoot, dif_pos (show b.val-1 < n by omega)]
    all_goals funext i; simp only [rootBasis, Fin.ext_iff]; split_ifs <;> omega
  · refine ⟨⟨2*n+1-b.val,by omega⟩,?_⟩
    simp only [convexRoot, dif_neg (show ¬2*n+1-b.val < n by omega),
      dif_neg (show ¬2*n+1-b.val = n by omega)]
    funext i
    simp only [rootBasis, Fin.ext_iff]
    split_ifs <;> omega

def L (i : Fin n) : Fin (2*n+1) := ⟨n-1-i.val,by omega⟩
def R (i : Fin n) : Fin (2*n+1) := ⟨n+1+i.val,by omega⟩
def M (n : ℕ) : Fin (2*n+1) := ⟨n,by omega⟩

lemma leftIdx (r : Fin (2*n+1)) (h : r.val < n) : ∃ i : Fin n, r = L i :=
  ⟨⟨n-1-r.val,by omega⟩, Fin.ext (by simp only [L]; omega)⟩

lemma idx (r : Fin (2*n+1)) :
    (∃ i : Fin n, r = L i) ∨ r = M n ∨ ∃ i : Fin n, r = R i := by
  rcases lt_trichotomy r.val n with h|h|h
  · exact Or.inl (leftIdx r h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr ⟨⟨r.val-(n+1),by omega⟩,Fin.ext (by simp only [R]; omega)⟩)

variable {A : Type*} (z : A) (x y : Fin n → A)
lemma el (i : Fin n) : eucToSchubert z x y (L i) = y i := by
  unfold eucToSchubert L
  dsimp only
  split <;> try omega
  apply congrArg y
  apply Fin.ext
  simp only
  omega
lemma er (i : Fin n) : eucToSchubert z x y (R i) = x i := by
  unfold eucToSchubert R
  dsimp only
  split_ifs <;> try omega
  apply congrArg x
  apply Fin.ext
  simp only
  omega
lemma em : eucToSchubert z x y (M n) = z := by simp [eucToSchubert,M]

variable [Ring A]
lemma diag (t d : A) (i : Fin n) :
    let E := eucToSchubert z x y
    let r := L i
    E ⟨2*n-r.val,by omega⟩ * E r =
      E r * E ⟨2*n-r.val,by omega⟩ +
      (1-t*t) * (∑ u : Fin (2*n+1), if _ : r.val < u.val ∧ u.val < n then
        E u * E ⟨2*n-u.val,by omega⟩ else 0) +
      d * (E ⟨n,by omega⟩ * E ⟨n,by omega⟩) ↔
    x i * y i = y i * x i + (1-t*t) * (∑ j, if j < i then y j * x j else 0) +
      d * (z*z) := by
  dsimp only
  have mir (j : Fin n) : (⟨2*n-(L j).val,by omega⟩ : Fin (2*n+1)) = R j :=
    Fin.ext (by simp only [L,R]; omega)
  rw [mir, er, el, show (⟨n,by omega⟩ : Fin (2*n+1)) = M n from rfl, em]
  suffices H : (∑ u : Fin (2*n+1), if _ : (L i).val < u.val ∧ u.val < n then
      eucToSchubert z x y u * eucToSchubert z x y ⟨2*n-u.val,by omega⟩ else 0) =
      ∑ j, if j < i then y j * x j else 0 by rw [H]
  have hin : Function.Injective (@L n) := by
    intro a b h
    simp only [L, Fin.ext_iff] at h
    omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (@L n))) (by
    intro u _ hu
    split
    · obtain ⟨j,rfl⟩ := leftIdx u (by omega)
      exact False.elim (hu (Finset.mem_image_of_mem L (Finset.mem_univ j)))
    · rfl), Finset.sum_image hin.injOn]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mir, el, er]
  rw [dite_eq_ite]
  split_ifs <;> first | rfl | (simp only [L, Fin.lt_def] at *; omega)

lemma flip {q t : A} (h : isCentralScalar q) (e : q*t = 1) (a b : A) :
    a*b = q*(b*a) ↔ b*a = t*(a*b) := by
  constructor
  · intro f
    rw [f, ← mul_assoc, ← h, e, one_mul]
  · intro f
    rw [f, ← mul_assoc, e, one_mul]

lemma pres (q t d : A) (h : isCentralScalar q) (e : q*t = 1) :
    satisfiesOddQuantumEuclidean q t d z x y ↔
    satisfiesSchubertCellB t d (eucToSchubert z x y) := by
  constructor
  · rintro ⟨zx,zy,yy,xy,xx,eq⟩
    constructor
    · intro r s hs hn
      rcases idx r with ⟨i,rfl⟩|rfl|⟨i,rfl⟩ <;>
        rcases idx s with ⟨j,rfl⟩|rfl|⟨j,rfl⟩ <;>
        simp only [Fin.lt_def,L,R,M] at hs hn <;> try omega
      all_goals simp only [el,er,em]
      · exact yy j i (by omega)
      · exact zy i
      · exact xy j i (by omega)
      · exact (flip h e _ _).mp (zx j)
      · exact (flip h e _ _).mp (xx i j (by omega))
    · intro r hr
      obtain ⟨i,rfl⟩ := leftIdx r hr
      exact (diag z x y t d i).mpr (eq i)
  · rintro ⟨H,D⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i
      apply (flip h e _ _).mpr
      simpa only [er,em] using H (M n) (R i) (by simp only [M,R,Fin.lt_def]; omega)
        (by simp only [M,R]; omega)
    · intro i
      simpa only [el,em] using H (L i) (M n) (by simp only [M,L,Fin.lt_def]; omega)
        (by simp only [M,L]; omega)
    · intro i j hij
      simpa only [el] using H (L j) (L i) (by simp only [L,Fin.lt_def]; omega)
        (by simp only [L]; omega)
    · intro i j hij
      simpa only [el,er] using H (L j) (R i) (by simp only [L,R,Fin.lt_def]; omega)
        (by simp only [L,R]; omega)
    · intro i j hij
      apply (flip h e _ _).mpr
      simpa only [er] using H (R i) (R j) (by simp only [R,Fin.lt_def]; omega)
        (by simp only [R]; omega)
    · intro i
      exact (diag z x y t d i).mp (D (L i) (by simp only [L]; omega))

lemma scale {c : A} (hc : isCentralScalar c) (a b : A) :
    a*(c*b) = c*(a*b) := by rw [← mul_assoc, ← hc, mul_assoc]

lemma twice {c d a b f : A} (hd : isCentralScalar d)
    (h : a*b = c*(b*a)) (k : a*f = d*(f*a)) :
    a*(b*f) = c*d*((b*f)*a) := by
  rw [← mul_assoc,h,mul_assoc c,mul_assoc b,k,scale hd,← mul_assoc b,← mul_assoc c]

lemma twiceR {c d a b f : A} (hd : isCentralScalar d)
    (h : b*a = c*(a*b)) (k : f*a = d*(a*f)) :
    b*f*a = d*c*(a*(b*f)) := by
  rw [mul_assoc,k,scale hd,← mul_assoc b,h,mul_assoc c,mul_assoc a,← mul_assoc d]

lemma total (a B c : A) (T W : Fin n → A) (i : Fin n)
    (hc : isCentralScalar c) (V : A)
    (hb : a*B-B*a = -(c*V))
    (ht : ∀ j, a*T j-T j*a = (if j=i then V+c*(∑ k, W k) else 0) - c*W j) :
    a*(B+c*(∑ j,T j)) = (B+c*(∑ j,T j))*a := by
  have E := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => ht j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    ← Finset.mul_sum, add_sub_cancel_right] at E
  rw [mul_add,add_mul,scale hc,mul_assoc c]
  rw [sub_eq_iff_eq_add.mp hb, sub_eq_iff_eq_add.mp E, mul_add]
  abel

lemma central (q t d : A) (hq : isCentralScalar q) (ht : isCentralScalar t)
    (hd : isCentralScalar d) (e : q*t = 1)
    (H : satisfiesOddQuantumEuclidean q t d z x y) :
    z * quantumRadius t d z x y = quantumRadius t d z x y * z ∧
    (∀ i, y i * quantumRadius t d z x y = quantumRadius t d z x y * y i) ∧
    (∀ i, x i * quantumRadius t d z x y = quantumRadius t d z x y * x i) := by
  obtain ⟨zx,zy,yy,xy,xx,eq⟩ := H
  have et : t*q = 1 := by rw [← hq,e]
  have hc : isCentralScalar (1-t*t) := by
    intro a
    rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,ht a,← mul_assoc,ht a,mul_assoc]
  have st : isCentralScalar (t*t) := by
    intro a
    rw [mul_assoc,ht a,← mul_assoc,ht a,mul_assoc]
  unfold quantumRadius
  refine ⟨?_,?_,?_⟩
  · rw [mul_add,add_mul,scale hd,scale hc,mul_assoc d,mul_assoc (1-t*t),
      mul_assoc z,Finset.mul_sum,Finset.sum_mul]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [twice hq (zy j) (zx j),et,one_mul]
  · intro i
    apply total (y i) (d*(z*z)) (1-t*t) (fun j => y j*x j)
      (fun j => if j < i then -(y i*(y j*x j)) else 0) i hc (-(y i*(d*(z*z))))
    · rw [mul_assoc d,twiceR ht (zy i) (zy i),scale st,← scale hd (y i) (z*z)]
      noncomm_ring
    intro j
    rcases lt_trichotomy j i with h|h|h
    · simp only [if_neg h.ne,if_pos h,twiceR ht (yy j i h) (xy j i h.ne)]
      noncomm_ring
    · subst j
      have W : (∑ j, if j < i then -(y i*(y j*x j)) else 0) =
          -(y i * ∑ j, if j < i then y j*x j else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp
      simp only [if_true,lt_self_iff_false,if_false,mul_zero,sub_zero,W]
      rw [mul_assoc (y i) (x i),eq, mul_add,mul_add,scale hc]
      noncomm_ring
    · simp only [if_neg h.ne',if_neg h.not_gt,mul_zero,sub_zero]
      rw [twiceR ht ((flip hq e _ _).mpr (yy i j h)) (xy j i h.ne'),et,one_mul,sub_self]
  · intro i
    apply total (x i) (d*(z*z)) (1-t*t) (fun j => y j*x j)
      (fun j => if j < i then y j*x j*x i else 0) i hc (d*(z*z)*x i)
    · rw [scale hd,twice ht ((flip hq e _ _).mp (zx i)) ((flip hq e _ _).mp (zx i)),
        scale st,← mul_assoc d]
      noncomm_ring
    intro j
    rcases lt_trichotomy j i with h|h|h
    · simp only [if_neg h.ne,if_pos h,twice ht (xy i j h.ne') ((flip hq e _ _).mp (xx j i h))]
      noncomm_ring
    · subst j
      simp only [if_true,lt_self_iff_false,if_false,mul_zero,sub_zero]
      rw [← mul_assoc,eq,add_mul,add_mul,mul_assoc (1-t*t),Finset.sum_mul]
      simp only [ite_mul,zero_mul]
      noncomm_ring
    · simp only [if_neg h.ne',if_neg h.not_gt,mul_zero,sub_zero]
      rw [twice hq (xy i j h.ne) (xx i j h),et,one_mul,sub_self]

end OMA.Aux_mo_462348

open OMA.Aux_mo_462348 OMA.S_mo_462348

theorem OMA.solution : type_of% @OMA.S_mo_462348.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    refine ⟨?_,?_,reflRoot,inversion⟩
    · simp [weylWord,(pref n (le_refl n)).1]
      omega
    · intro v
      exact ⟨by simp [act],fun a ha => by simp [act,ha]⟩
  · intro n r s h
    refine ⟨fun e => ⟨by rw [inner r s h,if_pos e],paired r s e⟩,
      fun e => by rw [inner r s h,if_neg e],?_⟩
    intro u v hr hu hv
    exact ⟨support r s u v hr hu hv, fun ⟨a,b⟩ => (paired u v b).trans (paired r s a).symm⟩
  · intro A inst n q t d h e
    refine ⟨fun z x y => pres z x y q t d h e,?_,?_⟩
    · intro E
      funext r
      rcases idx r with ⟨i,rfl⟩|rfl|⟨i,rfl⟩
      · exact el _ _ _ i
      · exact em _ _ _
      · exact er _ _ _ i
    · intro z x y
      exact ⟨em z x y,funext (er z x y),funext (el z x y)⟩
  · intro A inst n q t d z x y
    exact central z x y q t d
