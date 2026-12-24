import OMAStatements.S_mo_91414
import Mathlib.Tactic

open OMA.S_mo_91414 Polynomial Finset
namespace KL
noncomputable section
abbrev W (n : ℕ) := Equiv.Perm (Fin n)
abbrev R := Polynomial ℤ
variable {n : ℕ} {J : Finset (Fin (n-1))} {u : Bool} {x y z : W n}

abbrev S (n : ℕ) := Fin (n-1)
abbrev a (s : S n) : Fin n := ⟨s.val, by omega⟩
abbrev b (s : S n) : Fin n := ⟨s.val+1, by omega⟩

lemma tr (h : BruhatLe x y) (k : BruhatLe y z) : BruhatLe x z :=
  fun i j => (k i j).trans (h i j)

lemma first (h : BruhatLe x y) (i : Fin n) (e : ∀ j < i, x j = y j) :
    x i ≤ y i := by
  by_contra! p
  apply (not_lt_of_ge (h i (y i)))
  apply card_lt_card
  constructor
  · intro j hj
    simp at hj ⊢
    obtain ⟨l,r⟩ := hj
    rcases l.eq_or_lt with rfl | lt
    · exact (p.not_ge r).elim
    exact ⟨l, e j lt ▸ r⟩
  · intro k
    have := @k i (by simp)
    simp [p.not_ge] at this

lemma anti (h : BruhatLe x y) (k : BruhatLe y x) : x = y := by
  apply Equiv.ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact le_antisymm (first h i ih) (first k i fun j l => (ih j l).symm)

lemma invLen (x : W n) : coxeterLen x⁻¹ = coxeterLen x := by
  apply card_bijective (fun p => (x⁻¹ p.2, x⁻¹ p.1))
    (Function.bijective_iff_has_inverse.mpr ⟨fun p => (x p.2, x p.1),
      by intro p; simp, by intro p; simp⟩)
  intro i
  simp [and_comm]

lemma unitLen : coxeterLen (1 : W n) = 0 := by
  simp [coxeterLen]
  grind

lemma sq (s : S n) (x : W n) : simpleRefl s * (simpleRefl s * x) = x := by
  simp [← mul_assoc, simpleRefl]

lemma flipLt (s : S n) {i j : Fin n} (l : i < j) :
    simpleRefl s j < simpleRefl s i ↔ i = a s ∧ j = b s := by
  simp only [simpleRefl, Equiv.swap_apply_def, a, b]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

lemma up (x : W n) (s : S n) (l : x⁻¹ (a s) < x⁻¹ (b s)) :
    coxeterLen (simpleRefl s * x) = coxeterLen x + 1 := by
  unfold coxeterLen
  rw [← card_insert_of_notMem (a := (x⁻¹ (a s), x⁻¹ (b s))) (by simp)]
  congr 1
  ext ⟨i,j⟩
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
  simp only [mem_univ, true_and, Prod.mk.injEq,
    Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
  by_cases ij : i < j
  · rcases (x.injective.ne ij.ne).lt_or_gt with t|t
    · simp [ij, t.not_gt, flipLt s t, eq_comm]
    · have h := flipLt s t
      have ne := (simpleRefl s).injective.ne t.ne
      have d : ¬ (x j = a s ∧ x i = b s) := by
        rintro ⟨hj,hi⟩
        rw [← hj, ← hi] at l
        simp at l
        exact ij.not_gt l
      exact iff_of_true ⟨ij, lt_of_le_of_ne (le_of_not_gt (mt h.mp d)) ne⟩ (Or.inr ⟨ij,t⟩)
  · have h : ¬ (a s = x i ∧ b s = x j) := by
      rintro ⟨hi,hj⟩
      rw [hi,hj] at l
      simp at l
      omega
    simp only [ij, false_and, or_false, false_iff]
    simpa only [eq_comm] using h

lemma step (x : W n) (s : S n) :
    (x⁻¹ (a s) < x⁻¹ (b s) ∧ coxeterLen (simpleRefl s * x) = coxeterLen x + 1) ∨
    (x⁻¹ (b s) < x⁻¹ (a s) ∧ coxeterLen x = coxeterLen (simpleRefl s * x) + 1) := by
  rcases ((x⁻¹).injective.ne (show a s ≠ b s by simp [a,b])).lt_or_gt with l|l
  · exact .inl ⟨l,up x s l⟩
  refine .inr ⟨l, ?_⟩
  have t := up (simpleRefl s * x) s (by simpa [simpleRefl, a, b] using l)
  rwa [sq] at t

lemma rightLt (x : W n) (s : S n) :
    coxeterLen x < coxeterLen (x * simpleRefl s) ↔ x (a s) < x (b s) := by
  rw [← invLen x, ← invLen (x * _), mul_inv_rev, show (simpleRefl s)⁻¹ = simpleRefl s by simp [simpleRefl]]
  have h := step x⁻¹ s
  rw [inv_inv] at h
  omega

lemma full (x : W n) : IsMinCosetRep univ x ↔ x = 1 := by
  simp only [IsMinCosetRep, mem_univ, forall_const, rightLt]
  constructor
  · intro h
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      have t : StrictMono x := Fin.strictMono_iff_lt_succ.mpr h
      exact Equiv.ext (congrFun t.eq_id)
  · rintro rfl s
    exact show a s < b s by simp [a,b]

lemma deod (hy : IsMinCosetRep J y) (s : S n)
    (l : coxeterLen (simpleRefl s * y) < coxeterLen y) :
    IsMinCosetRep J (simpleRefl s * y) := by
  intro t ht
  rw [rightLt]
  have p := (rightLt y t).mp (hy t ht)
  have f := flipLt s p
  have q := (simpleRefl s).injective.ne p.ne
  apply lt_of_le_of_ne _ q
  apply le_of_not_gt
  intro k
  obtain ⟨e,g⟩ := f.mp k
  have r := step y s
  rw [← e, ← g] at r
  simp at r
  omega

lemma quad (s : S n) (v : W n → R) (hy : IsMinCosetRep J y) :
    heckeTilde J u s (heckeT J u s v) y = X * v y := by
  have hy' : IsMinCosetRep J (simpleRefl s * (simpleRefl s * y)) := by rwa [sq]
  by_cases h : IsMinCosetRep J (simpleRefl s * y)
  · rcases step y s with ⟨_,l⟩|⟨_,l⟩
    all_goals
      simp only [heckeTilde, heckeT, sq, if_pos hy', if_pos hy, if_pos h, l,
        Nat.lt_succ_self, Nat.not_succ_lt_self, if_false, if_true]
      ring
  · cases u <;> simp [heckeTilde, heckeT, hy, h] <;> ring

variable {B D P Q : W n → W n → R}

lemma uniqueBar (h : IsParabolicBarBasis J u B) (k : IsParabolicBarBasis J u D)
    (hy : IsMinCosetRep J y) : ∀ x, B y x = D y x := by
  induction y using (measure (fun w : W n => coxeterLen w)).wf.induction with
  | h y ih =>
    by_cases e : y = 1
    · subst y
      exact fun x => (h.1 x).trans (k.1 x).symm
    have d := mt (full y⁻¹).mp (by simpa using e)
    simp only [IsMinCosetRep, rightLt, mem_univ, forall_const, not_forall] at d
    obtain ⟨s,t⟩ := d
    have l : coxeterLen (simpleRefl s * y) < coxeterLen y := by
      have := step y s
      omega
    have m := deod hy s l
    intro x
    rw [h.2.2 y hy s m l, k.2.2 y hy s m l, funext (ih _ l m)]

lemma low (h : IsParabolicKL J B P) (hy : IsMinCosetRep J y)
    (hz : IsMinCosetRep J z) (r : R) (d : ℕ) (l : 2*d < coxeterLen y - coxeterLen z) :
    (polyRev (coxeterLen y - coxeterLen z) (P z y) * r).coeff d = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have t := Finset.mem_antidiagonal.mp hi
  apply mul_eq_zero_of_left
  rw [polyRev, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  rw [coeff_C_mul_X_pow]
  split
  · exact (h y hy).2.2.1 z hz (by omega) j (by omega)
  · rfl

open Classical in
lemma uniqueKL
    (tri : ∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → coxeterLen z < coxeterLen x → B z x = 0)
    (h : IsParabolicKL J B P) (k : IsParabolicKL J B Q)
    (hx : IsMinCosetRep J x) (hy : IsMinCosetRep J y) : P x y = Q x y := by
  induction x using (measure (fun w : W n => coxeterLen y - coxeterLen w)).wf.induction with
  | h x ih =>
    by_cases e : x = y
    · subst x
      rw [(h y hy).1,(k y hy).1]
    by_cases l : coxeterLen y ≤ coxeterLen x
    · rw [(h y hy).2.1 x (.inr ⟨e,l⟩),(k y hy).2.1 x (.inr ⟨e,l⟩)]
    apply Polynomial.ext
    intro d
    by_cases t : coxeterLen y - coxeterLen x ≤ 2*d
    · rw [(h y hy).2.2.1 x hx (by omega) d t, (k y hy).2.2.1 x hx (by omega) d t]
    rw [← (h y hy).2.2.2 x hx, ← (k y hy).2.2.2 x hx, finsetSum_coeff, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro z hz
    have m := (mem_filter.mp hz).2
    rcases lt_trichotomy (coxeterLen z) (coxeterLen x) with a|a|a
    · simp [tri z x m hx a]
    · rw [low h hy m _ d (by omega), low k hy m _ d (by omega)]
    · rw [ih z (show coxeterLen y - coxeterLen z < coxeterLen y - coxeterLen x by omega) m]

open Classical in
lemma supportKL
    (tri : ∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → B z x ≠ 0 → BruhatLe x z)
    (h : IsParabolicKL J B P) (hx : IsMinCosetRep J x) (hy : IsMinCosetRep J y)
    (e : ¬ BruhatLe x y) : P x y = 0 := by
  let U := fun w : W n => univ.filter (BruhatLe w)
  induction x using (measure (fun w => (U w).card)).wf.induction with
  | h x ih =>
    by_cases l : coxeterLen y ≤ coxeterLen x
    · exact (h y hy).2.1 x (.inr ⟨by rintro rfl; exact e fun i j => le_rfl,l⟩)
    apply Polynomial.ext
    intro d
    rw [coeff_zero]
    by_cases t : coxeterLen y - coxeterLen x ≤ 2*d
    · exact (h y hy).2.2.1 x hx (by omega) d t
    rw [← (h y hy).2.2.2 x hx, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro z hz
    have m := (mem_filter.mp hz).2
    by_cases eq : z = x
    · subst z
      exact low h hy hx _ d (by omega)
    by_cases b : B z x = 0
    · simp [b]
    have p := tri z x m hx b
    have sub : U z ⊂ U x := by
      constructor
      · exact fun w hw => mem_filter.mpr ⟨mem_univ _, tr p (mem_filter.mp hw).2⟩
      · exact fun f => eq (anti (mem_filter.mp (f (mem_filter.mpr ⟨mem_univ x, fun i j => le_rfl⟩))).2 p)
    rw [ih z (card_lt_card sub) m (fun r => e (tr p r))]
    simp [polyRev]

lemma oneMin : IsMinCosetRep J 1 :=
  fun s _ => ((full (1 : W n)).mpr rfl) s (mem_univ _)

section Projective
abbrev M {m : ℕ} (w : W m) := IsMinCosetRep (projParabolic m) w
variable {v w : W (n+1)}
abbrev lastVal (w : W (n+1)) := w (Fin.last n)

lemma ordered (h : M w) : StrictMono (fun i : Fin n => w i.castSucc) := by
  cases n with
  | zero => exact fun {i} => Fin.elim0 i
  | succ k =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (rightLt w i.castSucc).mp (h i.castSucc (by simp [projParabolic]))

lemma form (h : M w) (i : Fin n) : w i.castSucc = (lastVal w).succAbove i := by
  apply congrFun (((ordered h).range_inj (Fin.strictMono_succAbove (lastVal w))).mp ?_) i
  rw [Fin.range_succAbove]
  ext j
  obtain ⟨k,rfl⟩ := w.surjective j
  simp [lastVal, Fin.exists_castSucc_eq]

lemma len (h : M w) : coxeterLen w = n - (lastVal w).val := by
  rw [← show #(Ioi (lastVal w)) = n - (lastVal w).val by rw [Fin.card_Ioi]; rfl]
  have last : ∀ i j, i < j → w j < w i → j = Fin.last n := by
    intro i j ij t
    by_contra e
    obtain ⟨k,rfl⟩ := Fin.exists_castSucc_eq.mpr e
    obtain ⟨l,rfl⟩ := Fin.exists_castSucc_eq.mpr (show i ≠ Fin.last n from (ij.trans_le (Fin.le_last _)).ne)
    exact t.not_gt (ordered h (Fin.castSucc_lt_castSucc_iff.mp ij))
  apply card_bij (fun p _ => w p.1)
  · rintro ⟨i,j⟩ hj
    simp [lastVal] at hj ⊢
    rw [← last i j hj.1 hj.2]
    exact hj.2
  · rintro ⟨i,j⟩ hj ⟨k,l⟩ hl e
    simp at hj hl
    exact Prod.ext (w.injective e) ((last _ _ hj.1 hj.2).trans (last _ _ hl.1 hl.2).symm)
  · intro j hj
    obtain ⟨i,rfl⟩ := w.surjective j
    have l := mem_Ioi.mp hj
    have e : i ≠ Fin.last n := by rintro rfl; exact lt_irrefl _ l
    exact ⟨(i,Fin.last n),mem_filter.mpr ⟨mem_univ _, ⟨lt_of_le_of_ne (Fin.le_last i) e,l⟩⟩,rfl⟩

lemma chain (h : M v) (k : M w) (l : coxeterLen v ≤ coxeterLen w) : BruhatLe v w := by
  rw [len h,len k] at l
  intro i j
  by_cases e : i = Fin.last n
  · apply le_of_eq
    apply card_bijective (w.trans v.symm) (w.trans v.symm).bijective
    intro z
    simp [e,Fin.le_last]
  apply card_le_card
  intro z hz
  simp at hz ⊢
  refine ⟨hz.1, le_trans ?_ hz.2⟩
  obtain ⟨r,rfl⟩ := Fin.exists_castSucc_eq.mpr (show z ≠ Fin.last n from (hz.1.trans_lt (lt_of_le_of_ne (Fin.le_last i) e)).ne)
  rw [form h,form k]
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma inj (h : M v) (k : M w) (e : coxeterLen v = coxeterLen w) : v = w :=
  anti (chain h k e.le) (chain k h e.ge)

lemma chainIff (h : M v) (k : M w) : BruhatLe v w ↔ coxeterLen v ≤ coxeterLen w := by
  refine ⟨fun p => ?_,chain h k⟩
  by_contra! l
  exact l.ne (congrArg coxeterLen (anti (chain k h l.le) p))

lemma move (h : M w) (s : S (n+1)) :
    M (simpleRefl s * w) ↔ lastVal w = a s ∨ lastVal w = b s := by
  constructor
  · intro k
    by_contra! e
    have t : lastVal (simpleRefl s * w) = lastVal w :=
      Equiv.swap_apply_of_ne_of_ne e.1 e.2
    have l := len k
    rw [t,← len h] at l
    have := step w s
    omega
  · intro e r hr
    rw [rightLt]
    have p := (rightLt w r).mp (h r hr)
    apply lt_of_le_of_ne _ ((simpleRefl s).injective.ne p.ne)
    apply le_of_not_gt
    intro f
    obtain ⟨i,j⟩ := (flipLt s p).mp f
    simp [projParabolic] at hr
    rcases e with e|e
    · have := w.injective (e.trans i.symm)
      simp [a,Fin.ext_iff] at this
      omega
    · have := w.injective (e.trans j.symm)
      simp [b,Fin.ext_iff] at this
      omega

lemma existsLen (m : ℕ) (l : m ≤ n) : ∃ w : W (n+1), M w ∧ coxeterLen w = m := by
  induction m with
  | zero => exact ⟨1,oneMin,unitLen⟩
  | succ m ih =>
    obtain ⟨w,h,e⟩ := ih (by omega)
    rw [len h] at e
    let s : S (n+1) := ⟨n-m-1,by omega⟩
    have g : lastVal w = b s := Fin.ext (by simp [s]; omega)
    have k := (move h s).mpr (.inr g)
    refine ⟨_,k,?_⟩
    have t : lastVal (simpleRefl s * w) = a s := by
      change Equiv.swap (a s) (b s) (lastVal w) = _
      rw [g,Equiv.swap_apply_right]
    rw [len k,t]
    simp [s]
    omega

def c (u : Bool) : R := if u then 1 else -X
def f (u : Bool) (m i : ℕ) : R :=
  if i = m then 1 else if i < m then (1-X) * c u ^ (m-i-1) else 0
def g (u : Bool) (m i : ℕ) : R :=
  if i = m ∨ (i < m ∧ (u = true ∨ m = i+1)) then 1 else 0

open Classical
def bar (u : Bool) (v w : W (n+1)) : R :=
  if M w then f u (coxeterLen v) (coxeterLen w) else 0
def pol (u : Bool) (w v : W (n+1)) : R :=
  if M w then g u (coxeterLen v) (coxeterLen w) else 0

lemma shift (s : S (n+1)) (h : M w) :
    M (simpleRefl s * w) ↔
      coxeterLen w = n - s.val ∨ coxeterLen w + 1 = n - s.val := by
  rw [move h, len h]
  simp only [Fin.ext_iff, a, b]
  omega

lemma after (s : S (n+1)) (h : M w) (k : M (simpleRefl s * w)) :
    coxeterLen w + coxeterLen (simpleRefl s * w) + 1 = 2*(n-s.val) := by
  rw [len h, len k]
  change _ + (n - (Equiv.swap (a s) (b s) (lastVal w)).val) + 1 = _
  rcases (move h s).mp k with e|e <;> rw [e] <;> simp [a,b] <;> omega

lemma fstep (u : Bool) (i m : ℕ) (e : i ≠ m+1) (d : i ≠ m) :
    f u (m+1) i = c u * f u m i := by
  by_cases l : i < m
  · simp only [f, if_neg e, if_neg d, if_pos l, if_pos (show i < m+1 by omega),
      show m+1-i-1 = m-i-1+1 by omega, pow_succ]
    ring
  simp [f,e,d,l,show ¬ i < m+1 by omega]

lemma barOK (u : Bool) : IsParabolicBarBasis (projParabolic (n+1)) u (@bar n u) := by
  refine ⟨?_,?_,?_⟩
  · intro w
    by_cases e : w = 1
    · subst w
      simp [bar,show M (1 : W (n+1)) from oneMin,f]
    rw [if_neg e,bar]
    split
    next h =>
      have t : coxeterLen w ≠ 0 := fun p => e (inj h oneMin (p.trans unitLen.symm))
      simp [unitLen,f,t]
    rfl
  · intro _ _ e
    exact if_neg e
  intro v hv s hs l w
  have t := after s hv hs
  have z := step v s
  have lv : coxeterLen v = coxeterLen (simpleRefl s * v) + 1 := by omega
  by_cases h : M w
  · rw [heckeTilde, heckeT, if_pos h, bar, if_pos h]
    dsimp only
    by_cases k : M (simpleRefl s * w)
    · rw [if_pos k,bar,if_pos h,bar,if_pos k]
      have r := after s h k
      have q := step w s
      split
      · rw [show coxeterLen w = coxeterLen v by omega,
            show coxeterLen (simpleRefl s * w) = coxeterLen (simpleRefl s * v) by omega]
        simp [f,show coxeterLen v ≠ coxeterLen (simpleRefl s * v) by omega, l.not_gt]
      · rw [show coxeterLen w = coxeterLen (simpleRefl s * v) by omega,
            show coxeterLen (simpleRefl s * w) = coxeterLen v by omega,lv]
        simp [f]
    rw [if_neg k,bar,if_pos h,lv]
    rw [shift s h] at k
    rw [fstep u _ _ (by omega) (by omega)]
    cases u <;> simp [c] <;> ring
  · simp only [heckeTilde,heckeT,bar, if_neg h, mul_zero, sub_zero]

lemma rev0 (d : ℕ) : polyRev d 0 = 0 := by simp [polyRev]
lemma rev1 (d : ℕ) : polyRev d 1 = X^d := by
  simp [polyRev,coeff_one,ite_mul]

def weight (u : Bool) (m j : ℕ) := polyRev (m-j) (g u m j)

lemma weightStep (u : Bool) (m j : ℕ) :
    weight u (m+1) j = (if j = m+1 then 1 else 0) +
      X * (if u then weight u m j else if j = m then 1 else 0) := by
  cases u
  · simp only [weight,g,Bool.false_eq_true,false_or,if_false]
    split_ifs <;> first | omega | simp [rev1,show m+1-j = 1 by omega] | skip
    all_goals simp_all [rev0,rev1]
  · rcases lt_or_ge m j with l|l
    · simp [weight,g,show ¬ j < m+1 by omega, l.ne',l.not_gt,rev0]
      split <;> simp_all [rev0,rev1]
    · have h : j = m ∨ j < m := by omega
      simp [weight,g,h,show j < m+1 by omega, show j ≠ m+1 by omega,
        rev1,show m+1-j = m-j+1 by omega,pow_succ,mul_comm]

lemma delta (m : ℕ) (l : m ≤ n) (p : ℕ → R) :
    ∑ z ∈ univ.filter (@M (n+1)), (if coxeterLen z = m then (1:R) else 0) * p (coxeterLen z) = p m := by
  obtain ⟨w,h,e⟩ := existsLen m l
  rw [Finset.sum_eq_single_of_mem w (mem_filter.mpr ⟨mem_univ _,h⟩)]
  · simp [e]
  intro v hv ne
  have t : coxeterLen v ≠ m := fun q => ne (inj (mem_filter.mp hv).2 h (q.trans e.symm))
  simp [t]

lemma conv (u : Bool) (m i : ℕ) (l : m ≤ n) :
    ∑ z ∈ univ.filter (@M (n+1)), weight u m (coxeterLen z) * f u (coxeterLen z) i = g u m i := by
  induction m with
  | zero =>
    have e : ∀ j, weight u 0 j = if j = 0 then 1 else 0 := by
      intro j
      simp [weight,g]
      split <;> simp_all [rev0,rev1]
    simp_rw [e]
    rw [delta 0 l (fun j => f u j i)]
    simp [f,g]
  | succ m ih =>
    simp_rw [weightStep,add_mul,mul_assoc]
    rw [Finset.sum_add_distrib,delta _ l (fun j => f u j i),← Finset.mul_sum]
    cases u
    · simp only [Bool.false_eq_true, if_false]
      rw [delta _ (show m ≤ n by omega) (fun j => f false j i)]
      by_cases e : i = m+1
      · subst i
        simp [f,g]
      by_cases d : i = m
      · subst i
        simp [f,g]
      rw [fstep _ _ _ e d]
      simp [c,g,e,Ne.symm d]
    · simp only [if_true]
      rw [ih (by omega)]
      rcases lt_trichotomy i (m+1) with t|t|t
      · have h : i = m ∨ i < m := by omega
        simp [g,f,c,t,h,t.ne]
      · subst i
        simp [g,f]
      · simp [g,f,t.ne',t.not_gt,show i ≠ m by omega,show ¬i < m by omega]

lemma polOK (u : Bool) : IsParabolicKL (projParabolic (n+1)) (@bar n u) (pol u) := by
  intro v hv
  change M v at hv
  refine ⟨by simp [pol,hv,g],?_,?_,?_⟩
  · rintro w (h|⟨ne,l⟩)
    · exact if_neg h
    rw [pol]
    split
    next hw => simp [g,l.not_gt,mt (inj hw hv) ne]
    rfl
  · intro w hw l d hd
    have e : d ≠ 0 := by omega
    unfold pol g
    split_ifs <;> simp [coeff_one,e]
  · intro w hw
    change M w at hw
    rw [pol,if_pos hw]
    refine Eq.trans ?_ (conv u _ _ (show coxeterLen v ≤ n by rw [len hv]; omega))
    apply Finset.sum_congr rfl
    intro z hz
    rw [pol,if_pos (show M z from (mem_filter.mp hz).2),bar,if_pos hw]
    rfl

end Projective

abbrev I := Fin 6
def E : I → W 4 :=
  let r := @simpleRefl 4
  ![1,r 1,r 2 * r 1,r 0 * r 1,r 0 * (r 2 * r 1),r 1 * (r 0 * (r 2 * r 1))]
def F : I → W 3 :=
  let r := @simpleRefl 3
  ![1,r 0,r 1,r 0 * r 1,r 1 * r 0,r 0 * (r 1 * r 0)]
def L : I → ℕ := ![0,1,2,2,3,4]
def K : I → ℕ := ![0,1,1,2,2,3]
def A : Fin 3 → I → I :=
  ![![0,3,4,1,2,5],![1,0,2,3,5,4],![0,2,1,4,3,5]]
def D3 : Fin 2 → I → I := ![![1,0,3,2,5,4],![2,4,0,5,1,3]]

structure Model (J : Finset (S n)) (e : I → W n) (l : I → ℕ) (d : S n → I → I) : Prop where
  start : e 0 = 1
  allMin : ∀ i, IsMinCosetRep J (e i)
  onto : ∀ w, IsMinCosetRep J w → ∃ i, e i = w
  unique : ∀ i j, e i = e j → i = j
  size : ∀ i, coxeterLen (e i) = l i
  rank : ∀ i j, BruhatLe (e i) (e j) ↔ i = j ∨ l i < l j
  act : ∀ s i, if d s i = i then ¬ IsMinCosetRep J (simpleRefl s * e i)
               else simpleRefl s * e i = e (d s i)

set_option maxHeartbeats 4000000 in
lemma four : Model gr24Parabolic E L A := by
  constructor
  · rfl
  · unfold IsMinCosetRep
    decide +kernel
  · intro w hw
    have t : ∀ i j k l : Fin 4, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
        ∃ m, E m 0 = i ∧ E m 1 = j ∧ E m 2 = k ∧ E m 3 = l := by decide +kernel
    obtain ⟨m,h⟩ := t (w 0) (w 1) (w 2) (w 3)
      ((rightLt w 0).mp (hw 0 (by decide)))
      ((rightLt w 2).mp (hw 2 (by decide)))
      (w.injective.ne (by decide)) (w.injective.ne (by decide))
      (w.injective.ne (by decide)) (w.injective.ne (by decide))
    refine ⟨m,Equiv.ext fun i => ?_⟩
    fin_cases i <;> simp_all
  · decide +kernel
  · decide +kernel
  · unfold BruhatLe
    decide +kernel
  · unfold IsMinCosetRep
    decide +kernel

set_option maxHeartbeats 4000000 in
lemma three : Model ∅ F K D3 := by
  constructor
  · rfl
  · simp [IsMinCosetRep]
  · intro w _
    have t : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        ∃ m, F m 0 = i ∧ F m 1 = j ∧ F m 2 = k := by decide +kernel
    obtain ⟨m,h⟩ := t (w 0) (w 1) (w 2)
      (w.injective.ne (by decide)) (w.injective.ne (by decide)) (w.injective.ne (by decide))
    refine ⟨m,Equiv.ext fun i => ?_⟩
    fin_cases i <;> simp_all
  · decide +kernel
  · decide +kernel
  · unfold BruhatLe
    decide +kernel
  · unfold IsMinCosetRep
    decide +kernel

abbrev Digit := Fin 4
def valP (r : Digit) : R :=
  if r = 0 then 0 else if r = 1 then 1 else if r = 2 then X else X+1

lemma degP {r : Digit} {m d : ℕ} (hm : 0 < m) (hr : 2 ≤ r → 2 < m)
    (hd : m ≤ 2*d) : (valP r).coeff d = 0 := by
  have t : d ≠ 0 := by omega
  by_cases e : 2 ≤ r
  · have q : 1 ≠ d := by have := hr e; omega
    unfold valP
    split_ifs <;> simp [coeff_X,coeff_one,q,t]
  have : r = 0 ∨ r = 1 := by fin_cases r <;> simp_all
  rcases this with rfl|rfl <;> simp [valP,coeff_one,t]

open Classical
def table (J : Finset (S n)) (e : I → W n) (p : I → I → R) (x y : W n) :=
  if IsMinCosetRep J x ∧ IsMinCosetRep J y then p (Function.invFun e x) (Function.invFun e y) else 0

variable {e : I → W n} {l : I → ℕ} {d : S n → I → I}

lemma tab (H : Model J e l d) (p : I → I → R) (i j : I) :
    table J e p (e i) (e j) = p i j := by
  have t := Function.leftInverse_invFun (show Function.Injective e from fun _ _ => H.unique _ _)
  rw [table,if_pos ⟨H.allMin _,H.allMin _⟩, t, t]

def tilt (u : Bool) (l : I → ℕ) (r : I → I) (v : I → R) (i : I) :=
  if r i = i then c u * v i else
  if l (r i) < l i then v (r i) else X * v (r i) + (1-X)*v i

structure Check (u : Bool) (l : I → ℕ) (d : S n → I → I)
    (b : I → I → R) (p : I → I → Digit) : Prop where
  start : ∀ i, b 0 i = if i = 0 then 1 else 0
  next : ∀ s j, l (d s j) < l j → ∀ i, b j i = tilt u l (d s) (b (d s j)) i
  diag : ∀ i, p i i = 1
  zero : ∀ i j, i ≠ j → l j ≤ l i → p i j = 0
  deg : ∀ i j, 2 ≤ p i j → 2 < l j - l i
  eqn : ∀ i j, ∑ k, polyRev (l j - l k) (valP (p k j)) * b k i = valP (p i j)

def values (p : I → I → Digit) (i j : I) := valP (p i j)
variable {bb : I → I → R} {pp : I → I → Digit}

lemma certify (H : Model J e l d) (T : Check (n:=n) u l d bb pp) :
    IsParabolicBarBasis J u (table J e bb) ∧ IsParabolicKL J (table J e bb) (table J e (values pp)) := by
  have act (s : S n) (i : I) : IsMinCosetRep J (simpleRefl s * e i) → simpleRefl s * e i = e (d s i) := by
    have g := H.act s i
    split at g
    · exact fun h => (g h).elim
    exact fun _ => g
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro x
      by_cases h : IsMinCosetRep J x
      · obtain ⟨i,rfl⟩ := H.onto x h
        rw [← H.start,tab H,T.start]
        simp only [(show Function.Injective e from fun _ _ => H.unique _ _).eq_iff]
      have ne : x ≠ 1 := by rintro rfl; exact h oneMin
      simp [table,h,ne]
    · intro y x h
      simp [table,h]
    intro y hy s k t x
    obtain ⟨j,rfl⟩ := H.onto y hy
    rw [act s j k,H.size,H.size] at t
    rw [act s j k]
    by_cases h : IsMinCosetRep J x
    · obtain ⟨i,rfl⟩ := H.onto x h
      rw [tab H, T.next s j t i, tilt, heckeTilde, heckeT, if_pos h]
      dsimp only
      by_cases g : IsMinCosetRep J (simpleRefl s * e i)
      · have ne : d s i ≠ i := by
          intro eq
          have r := H.act s i
          rw [if_pos eq] at r
          exact r g
        rw [if_neg ne,if_pos g,act s i g,H.size,H.size,tab H,tab H]
        split <;> ring
      have eq : d s i = i := by
        by_contra ne
        have r := H.act s i
        rw [if_neg ne] at r
        exact g (r.symm ▸ H.allMin _)
      rw [if_pos eq,if_neg g,tab H]
      cases u <;> simp [c] <;> ring
    simp [heckeTilde,heckeT,table,h]
  intro y hy
  obtain ⟨j,rfl⟩ := H.onto y hy
  refine ⟨?_,?_,?_,?_⟩
  · rw [tab H,values,T.diag]
    rfl
  · rintro x (h|⟨ne,t⟩)
    · simp [table,h]
    by_cases hx : IsMinCosetRep J x
    · obtain ⟨i,rfl⟩ := H.onto x hx
      rw [H.size,H.size] at t
      rw [tab H,values,T.zero i j (fun eq => ne (congrArg e eq)) t]
      rfl
    simp [table,hx]
  · intro x hx t m hm
    obtain ⟨i,rfl⟩ := H.onto x hx
    rw [H.size,H.size] at t hm
    rw [tab H]
    exact degP (by omega) (T.deg i j) hm
  intro x hx
  obtain ⟨i,rfl⟩ := H.onto x hx
  rw [tab H _ i j,values,← T.eqn i j]
  symm
  apply Finset.sum_bij (fun k _ => e k)
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,H.allMin _⟩
  · exact fun _ _ _ _ => H.unique _ _
  · intro w hw
    obtain ⟨k,rfl⟩ := H.onto w (mem_filter.mp hw).2
    exact ⟨k,mem_univ _,rfl⟩
  · intro k _
    rw [H.size,H.size,tab H,tab H]
    rfl

def GB (u : Bool) : I → I → R :=
  let t : R := 1-X
  let r := c u
  ![![1,0,0,0,0,0],![t,1,0,0,0,0],![r*t,t,1,0,0,0],![r*t,t,0,1,0,0],
    ![r^2*t,t^2,t,t,1,0],![X*t^2+r^2*t^2,r^2*t,r*t,r*t,t,1]]
def SB : I → I → R :=
  let t : R := 1-X
  ![![1,0,0,0,0,0],![t,1,0,0,0,0],![t,0,1,0,0,0],![t^2,t,t,1,0,0],
    ![t^2,t,t,0,1,0],![X*t+t^3,t^2,t^2,t,t,1]]
def GP (u : Bool) : I → I → Digit :=
  if u then
    ![![1,1,1,1,3,1],![0,1,1,1,1,1],![0,0,1,0,1,1],
      ![0,0,0,1,1,1],![0,0,0,0,1,1],![0,0,0,0,0,1]]
  else
    ![![1,1,0,0,0,2],![0,1,1,1,1,2],![0,0,1,0,1,0],
      ![0,0,0,1,1,0],![0,0,0,0,1,1],![0,0,0,0,0,1]]
def SP : I → I → Digit :=
  ![![1,1,1,1,1,1],![0,1,0,1,1,1],![0,0,1,1,1,1],
    ![0,0,0,1,0,1],![0,0,0,0,1,1],![0,0,0,0,0,1]]

lemma revX (m : ℕ) : polyRev (m+1) X = X^m := by
  simp [polyRev,coeff_X,ite_mul]
lemma revPlus (m : ℕ) : polyRev (m+1) (X+1) = X^m + X^(m+1) := by
  rw [← revX,← rev1]
  simp [polyRev,add_mul,Finset.sum_add_distrib]

set_option maxHeartbeats 8000000 in
lemma checkG (u : Bool) : Check (n:=4) u L A (GB u) (GP u) := by
  constructor
  · intro i
    fin_cases i <;> simp [GB]
  · intro s j
    fin_cases s <;> fin_cases j <;> simp [A,L] <;> intro i <;> fin_cases i <;>
      simp [tilt,GB] <;> cases u <;> (try simp [c]) <;> ring
  · cases u <;> decide
  · cases u <;> decide
  · cases u <;> decide
  · intro i j
    cases u <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ,L,GB,c,GP,valP,rev0,rev1,revX,revPlus] <;> ring

set_option maxHeartbeats 5000000 in
lemma checkS : Check (n:=3) false K D3 SB SP := by
  constructor
  · intro i
    fin_cases i <;> simp [SB]
  · intro s j
    fin_cases s <;> fin_cases j <;> simp [D3,K] <;> intro i <;> fin_cases i <;>
      simp [tilt,SB] <;> ring
  · decide
  · decide
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ,K,SB,SP,valP,rev0,rev1] <;> ring

lemma nz (r : Digit) : valP r ≠ 0 ↔ r ≠ 0 := by
  have t : (X + 1 : R) ≠ 0 := by
    intro h
    have := congrArg (fun p : R => p.coeff 0) h
    simp at this
  fin_cases r <;> simp [valP,t]

lemma gfalse : ∀ i j, GP false i j ≠ 0 ↔
    (i = j ∨ L i < L j) ∧ ¬ (L i = 0 ∧ (L j = 2 ∨ L j = 3)) ∧ ¬ (L i = 2 ∧ L j = 4) := by
  decide

lemma gtrue (i j : I) : (valP (GP true i j) ≠ 0 ↔ i = j ∨ L i < L j) ∧
    (i = j ∨ L i < L j → (valP (GP true i j)).coeff 0 = 1) := by
  rw [nz]
  have h : ∀ i j, (GP true i j ≠ 0 ↔ i = j ∨ L i < L j) ∧
      (i = j ∨ L i < L j → GP true i j = 1 ∨ GP true i j = 3) := by decide
  refine ⟨(h i j).1,fun p => ?_⟩
  rcases (h i j).2 p with t|t <;> simp [t,valP]

lemma ordinary (i j : I) :
    (i = j ∨ K i < K j → valP (SP i j) = 1) ∧
    (¬ (i = j ∨ K i < K j) → valP (SP i j) = 0) := by
  have h : ∀ i j, (i = j ∨ K i < K j → SP i j = 1) ∧
      (¬ (i = j ∨ K i < K j) → SP i j = 0) := by decide
  constructor
  · intro p
    rw [(h i j).1 p]
    rfl
  · intro p
    rw [(h i j).2 p]
    rfl

lemma alternating {x y : W 3} (hx : M x) (hy : M y) :
    pol false x y = table ∅ F (values SP) x y -
      table ∅ F (values SP) (x * simpleRefl 0) y := by
  have all3 : ∀ w : W 3, IsMinCosetRep ∅ w := by simp [IsMinCosetRep]
  obtain ⟨i,rfl⟩ := three.onto x (all3 x)
  obtain ⟨j,rfl⟩ := three.onto y (all3 y)
  let swapR : I → I := ![1,0,4,5,2,3]
  have sw : ∀ i, F i * simpleRefl 0 = F (swapR i) := by unfold swapR; decide +kernel
  rw [pol,if_pos hx,sw,tab three,tab three,three.size,three.size]
  have restrict : ∀ i, M (F i) → i = 0 ∨ i = 2 ∨ i = 3 := by
    unfold M IsMinCosetRep
    decide +kernel
  rcases restrict i hx with rfl|rfl|rfl <;> rcases restrict j hy with rfl|rfl|rfl <;>
    simp [g,K,values,valP,SP,swapR]

def diag (x y : W n) : R := if y = 1 ∧ x = 1 then 1 else 0
lemma boundary (n : ℕ) (u : Bool) : IsParabolicBarBasis univ u (@diag n) ∧
    IsParabolicKL univ (@diag n) diag := by
  constructor
  · refine ⟨by simp [diag],?_,?_⟩
    · intro w x h
      simp [diag,mt (full x).mpr h]
    intro y hy s _ t
    rw [(full y).mp hy,unitLen] at t
    omega
  intro y hy
  obtain rfl := (full y).mp hy
  refine ⟨by simp [diag],?_,?_,?_⟩
  · rintro w (h|⟨h,_⟩)
    · simp [diag,mt (full w).mpr h]
    simp [diag,h]
  · intro x _ h
    rw [unitLen] at h
    omega
  intro x hx
  obtain rfl := (full x).mp hx
  rw [Finset.sum_eq_single_of_mem 1 (mem_filter.mpr ⟨mem_univ _,oneMin⟩)]
  · simp [diag,rev1]
  · exact fun z hz ne => (ne ((full z).mp (mem_filter.mp hz).2)).elim

end
end KL

open KL

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_91414.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n J x y z
    refine ⟨fun _ _ => le_rfl,fun h k => tr h k,fun h k => anti h k,
      unitLen,?_,rightLt x,fun s h l => deod h s l⟩
    intro s
    have t := up (1 : W n) s (by simp [a,b])
    simpa [unitLen] using t
  · intro n J u
    refine ⟨fun s v _ y h => quad s v h,
      fun _ _ h k _ hy => uniqueBar h k hy,
      fun _ _ _ _ t h k _ _ hx hy => uniqueKL t h k hx hy,?_⟩
    intro B P _ t h x y hx hy ne
    exact of_not_not fun e => ne (supportKL t h hx hy e)
  · rintro (_|n) hn
    · omega
    refine ⟨bar false,pol false,barOK false,polOK false,?_,?_⟩
    · intro x y hx hy
      rw [pol,if_pos hx,g]
      split_ifs <;> simp_all <;> omega
    intro l
    obtain ⟨y,h,e⟩ := existsLen 2 (show 2 ≤ n by omega)
    refine ⟨1,y,oneMin,h,chain oneMin h (by rw [unitLen,e]; omega),?_,?_⟩
    · rintro rfl
      rw [unitLen] at e
      omega
    rw [pol,if_pos (show M (1 : W (n+1)) from oneMin),g,unitLen,e]
    simp
  · rintro (_|n) hn
    · omega
    refine ⟨bar true,pol true,barOK true,polOK true,?_⟩
    intro x y hx hy
    rw [pol,if_pos hx,g,chainIff hx hy]
    simp only [eq_self, true_or, and_true, ← le_iff_eq_or_lt]
    by_cases l : coxeterLen x ≤ coxeterLen y <;> simp [l]
  · obtain ⟨b,p⟩ := certify four (checkG false)
    refine ⟨_,_,b,p,?_,?_,?_⟩
    · intro x y hx hy
      obtain ⟨i,rfl⟩ := four.onto x hx
      obtain ⟨j,rfl⟩ := four.onto y hy
      rw [tab four,values,nz,four.rank,four.size,four.size]
      exact gfalse i j
    · refine ⟨E 4,four.allMin _,four.size _,?_,?_⟩
      · rw [← four.start,four.rank]
        decide
      rw [← four.start,tab four]
      rfl
    refine ⟨E 5,four.allMin _,four.size _,?_⟩
    rw [← four.start,tab four]
    change (X : R) = X ∧ (X : R) ≠ 0 ∧ (X : R).coeff 0 = 0
    simp
  · obtain ⟨b,p⟩ := certify four (checkG true)
    refine ⟨_,_,b,p,?_,?_⟩
    · intro x y hx hy
      obtain ⟨i,rfl⟩ := four.onto x hx
      obtain ⟨j,rfl⟩ := four.onto y hy
      rw [tab four,values,four.rank]
      exact gtrue i j
    refine ⟨E 4,four.allMin _,four.size _,?_⟩
    rw [← four.start,tab four]
    rfl
  · intro n u
    exact ⟨KL.diag,KL.diag,(boundary n u).1,(boundary n u).2,full,by simp [KL.diag]⟩
  · obtain ⟨b,p⟩ := certify three checkS
    have h : ({0} : Finset (Fin (3-1))) = projParabolic 3 := by decide
    rw [show (⟨0,by omega⟩ : Fin (3-1)) = 0 from rfl,h]
    refine ⟨_,_,bar false,pol false,b,p,barOK false,polOK false,?_,fun _ _ hx hy => alternating hx hy⟩
    intro x y
    have all3 : ∀ w : W 3, IsMinCosetRep ∅ w := by simp [IsMinCosetRep]
    obtain ⟨i,rfl⟩ := three.onto x (all3 x)
    obtain ⟨j,rfl⟩ := three.onto y (all3 y)
    rw [tab three,values,three.rank]
    exact ordinary i j
