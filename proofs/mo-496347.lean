import OMAStatements.S_mo_496347
import Mathlib

-- Problem: mo-496347
-- Upstream: https://mathoverflow.net/questions/496347
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_496347
namespace OMA.Aux_mo_496347

variable {X Y : YoungDiag} {r c s t i j : ℕ}

lemma monoR (X : YoungDiag) {i k : ℕ} (h : i ≤ k) : X.rowLen k ≤ X.rowLen i :=
  antitone_nat_of_succ_le X.anti h

lemma cardRange (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ((Finset.range n).filter fun i => f i = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter f)]
  congr 1
  ext
  simp

lemma rc (X : YoungDiag) (i j : ℕ) : i < X.colLen j ↔ j < X.rowLen i := by
  unfold YoungDiag.colLen
  rw [cardRange]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    by_contra hn
    have le := Finset.card_le_card (show (Finset.range X.bound).filter
        (fun k => j < X.rowLen k) ⊆ Finset.range i from by
      intro k hk
      simp at hk ⊢
      by_contra! hki
      have := monoR X hki
      omega)
    rw [Finset.card_range] at le
    omega
  · intro h
    have le := Finset.card_le_card (show Finset.range (i+1) ⊆
        (Finset.range X.bound).filter (fun k => j < X.rowLen k) from by
      intro k hk
      simp at hk ⊢
      have := monoR X (show k ≤ i by omega)
      constructor
      · by_contra! hb
        have := X.zero_ge k hb
        omega
      · omega)
    rw [Finset.card_range] at le
    omega

lemma extN {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b := by
  have := h a
  have := h b
  omega

lemma cc (X : YoungDiag) (i : ℕ) : X.conj.colLen i = X.rowLen i := by
  apply extN
  intro j
  rw [rc]
  exact rc X i j

structure Move (X Y : YoungDiag) (r c s t : ℕ) : Prop where
  rs : s < r
  ct : c < t
  xr : X.rowLen r = c+1
  xs : X.rowLen s = t
  xc : X.colLen c = r+1
  xt : X.colLen t = s
  yr : Y.rowLen r = c
  ys : Y.rowLen s = t+1
  yc : Y.colLen c = r
  yt : Y.colLen t = s+1
  row : ∀ i, i ≠ r → i ≠ s → Y.rowLen i = X.rowLen i
  col : ∀ j, j ≠ c → j ≠ t → Y.colLen j = X.colLen j

lemma dual (m : Move X Y r c s t) : Move Y.conj X.conj t s c r := by
  refine ⟨m.ct,m.rs,m.yt,m.yc,?_,?_,m.xt,m.xc,?_,?_,?_,?_⟩
  · rw [cc,m.ys]
  · rw [cc,m.yr]
  · rw [cc,m.xs]
  · rw [cc,m.xr]
  · exact fun i a b => (m.col i b a).symm
  · intro i a b
    rw [cc,cc,m.row i b a]

lemma corners (a : isInnerCorner X (r,c)) (b : isOuterCorner X (s,t)) (ct : c < t) :
    X.rowLen r = c+1 ∧ X.rowLen s = t ∧ X.colLen c = r+1 ∧ X.colLen t = s := by
  simp only [isInnerCorner,isOuterCorner,YoungDiag.mem] at a b
  have := rc X r c
  have := rc X (r+1) c
  have := rc X s t
  have := rc X (s-1) t
  omega

lemma existsY (a : isInnerCorner X (r,c)) (b : isOuterCorner X (s,t))
    (rs : s < r) (ct : c < t) :
    ∃ Y : YoungDiag, ∀ p, Y.mem p ↔ (X.mem p ∧ p ≠ (r,c)) ∨ p = (s,t) := by
  obtain ⟨xr,xs,xc,xt⟩ := corners a b ct
  let f := fun i => if i = r then c else if i = s then t+1 else X.rowLen i
  have anti : ∀ i, f (i+1) ≤ f i := by
    intro i
    have := X.anti i
    have := rc X i t
    have := rc X (i+1) c
    unfold f
    split_ifs <;> subst_vars <;> omega
  have zero : ∀ i, X.bound ≤ i → f i = 0 := by
    intro i hi
    have := X.zero_ge i hi
    unfold f
    split_ifs <;> subst_vars <;> omega
  refine ⟨⟨f,anti,X.bound,zero⟩,?_⟩
  rintro ⟨i,j⟩
  simp only [YoungDiag.mem,f,ne_eq,Prod.mk.injEq]
  split_ifs <;> subst_vars <;> omega

lemma mkMove (a : isInnerCorner X (r,c)) (b : isOuterCorner X (s,t))
    (rs : s < r) (ct : c < t)
    (h : ∀ p, Y.mem p ↔ (X.mem p ∧ p ≠ (r,c)) ∨ p = (s,t)) :
    Move X Y r c s t := by
  obtain ⟨xr,xs,xc,xt⟩ := corners a b ct
  have hr : ∀ i j, j < Y.rowLen i ↔ (j < X.rowLen i ∧ ¬ (i=r ∧ j=c)) ∨ (i=s ∧ j=t) := by
    intro i j
    simpa only [YoungDiag.mem,ne_eq,Prod.mk.injEq] using h (i,j)
  have hc : ∀ i j, i < Y.colLen j ↔ (i < X.colLen j ∧ ¬ (i=r ∧ j=c)) ∨ (i=s ∧ j=t) := by
    intro i j
    rw [rc,rc,hr]
  refine ⟨rs,ct,xr,xs,xc,xt,?_,?_,?_,?_,?_,?_⟩
  · apply extN; intro j; rw [hr]; omega
  · apply extN; intro j; rw [hr]; omega
  · apply extN; intro i; rw [hc]; omega
  · apply extN; intro i; rw [hc]; omega
  · intro i u v; apply extN; intro j; rw [hr]; omega
  · intro j u v; apply extN; intro i; rw [hc]; omega

lemma pivot (_m : Move X Y r c s t)  :
    ldMap X Y (r,c) (s,t) (s,c) = (s,c) ∧
    ldFlip X Y (r,c) (s,t) (s,c) = true := by
  simp [ldMap,ldFlip]

lemma leftA (m : Move X Y r c s t) (h : j < c) :
    ldMap X Y (r,c) (s,t) (r,j) = (s,j) ∧
    ldFlip X Y (r,c) (s,t) (r,j) = false := by
  have := m.rs
  have := m.ct
  have e0 : (r,j) ≠ (s,c) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have e1 : (r=r ∧ j < c) := by omega
  have e5 : ¬ (j=c ∧ s < r ∧ r≤r) := by omega
  have e6 : ¬ (r=s ∧ c < j ∧ j < t) := by omega
  unfold ldMap ldFlip
  constructor
  · rw [if_neg e0, if_pos e1]
  · rw [if_neg e0, if_neg e5, if_neg e6]

lemma leftB (m : Move X Y r c s t) (h : j < c) :
    ldMap X Y (r,c) (s,t) (s,j) = (r,j) ∧
    ldFlip X Y (r,c) (s,t) (s,j) = false := by
  have := m.rs
  have := m.ct
  have e0 : (s,j) ≠ (s,c) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have e1 : ¬ (s=r ∧ j < c) := by omega
  have e2 : (s=s ∧ j < c) := by omega
  have e5 : ¬ (j=c ∧ s  <  s ∧ s≤r) := by omega
  have e6 : ¬ (s=s ∧ c < j ∧ j < t) := by omega
  unfold ldMap ldFlip
  constructor
  · rw [if_neg e0, if_neg e1, if_pos e2]
  · rw [if_neg e0, if_neg e5, if_neg e6]

lemma lowA (m : Move X Y r c s t) (h : i < s) :
    ldMap X Y (r,c) (s,t) (i,c) = (i,t) ∧
    ldFlip X Y (r,c) (s,t) (i,c) = false := by
  have := m.rs
  have := m.ct
  have e0 : (i,c) ≠ (s,c) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have e1 : ¬ (i=r ∧ c < c) := by omega
  have e2 : ¬ (i=s ∧ c < c) := by omega
  have e3 : (c=c ∧ i  <  s) := by omega
  have e5 : ¬ (c=c ∧ s < i ∧ i≤r) := by omega
  have e6 : ¬ (i=s ∧ c < c ∧ c < t) := by omega
  unfold ldMap ldFlip
  constructor
  · rw [if_neg e0, if_neg e1, if_neg e2, if_pos e3]
  · rw [if_neg e0, if_neg e5, if_neg e6]

lemma lowB (m : Move X Y r c s t) (h : i < s) :
    ldMap X Y (r,c) (s,t) (i,t) = (i,c) ∧
    ldFlip X Y (r,c) (s,t) (i,t) = false := by
  have := m.rs
  have := m.ct
  have e0 : (i,t) ≠ (s,c) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have e1 : ¬ (i=r ∧ t < c) := by omega
  have e2 : ¬ (i=s ∧ t < c) := by omega
  have e3 : ¬ (t=c ∧ i  <  s) := by omega
  have e4 : (t=t ∧ i  <  s) := by omega
  have e5 : ¬ (t=c ∧ s < i ∧ i≤r) := by omega
  have e6 : ¬ (i=s ∧ c < t ∧ t < t) := by omega
  unfold ldMap ldFlip
  constructor
  · rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_pos e4]
  · rw [if_neg e0, if_neg e5, if_neg e6]

lemma up (m : Move X Y r c s t) (h : s < i) (k : i ≤ r) :
    ldMap X Y (r,c) (s,t) (i,c) = (if X.rowLen i < Y.rowLen (i-1) then (s,X.rowLen i) else (i-1,c)) ∧
    ldFlip X Y (r,c) (s,t) (i,c) = decide (X.rowLen i < Y.rowLen (i-1)) := by
  have := m.rs
  have := m.ct
  have e0 : (i,c) ≠ (s,c) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have e1 : ¬ (i=r ∧ c < c) := by omega
  have e2 : ¬ (i=s ∧ c < c) := by omega
  have e3 : ¬ (c=c ∧ i  <  s) := by omega
  have e4 : ¬ (c=t ∧ i  <  s) := by omega
  have e5 : (c=c ∧ s < i ∧ i≤r) := by omega
  unfold ldMap ldFlip
  constructor
  · rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_pos e5]
  · rw [if_neg e0, if_pos e5]

lemma right (m : Move X Y r c s t) (h : c < j) (k : j < t) :
    ldMap X Y (r,c) (s,t) (s,j) = (if Y.colLen (j+1) < X.colLen j then (X.colLen j-1,c) else (s,j+1)) ∧
    ldFlip X Y (r,c) (s,t) (s,j) = decide (Y.colLen (j+1) < X.colLen j) := by
  have := m.rs
  have := m.ct
  have e0 : (s,j) ≠ (s,c) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have e1 : ¬ (s=r ∧ j < c) := by omega
  have e2 : ¬ (s=s ∧ j < c) := by omega
  have e3 : ¬ (j=c ∧ s  <  s) := by omega
  have e4 : ¬ (j=t ∧ s  <  s) := by omega
  have e5 : ¬ (j=c ∧ s  <  s ∧ s≤r) := by omega
  have e6 : (s=s ∧ c < j ∧ j < t) := by omega
  unfold ldMap ldFlip
  constructor
  · rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_pos e6]
  · rw [if_neg e0, if_neg e5, if_pos e6]

lemma fixed (m : Move X Y r c s t) (h : i ≠ r) (k : i ≠ s) (l : j ≠ c) (n : j ≠ t) :
    ldMap X Y (r,c) (s,t) (i,j) = (i,j) ∧
    ldFlip X Y (r,c) (s,t) (i,j) = false := by
  have := m.rs
  have := m.ct
  have e0 : (i,j) ≠ (s,c) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have e1 : ¬ (i=r ∧ j < c) := by omega
  have e2 : ¬ (i=s ∧ j < c) := by omega
  have e3 : ¬ (j=c ∧ i  <  s) := by omega
  have e4 : ¬ (j=t ∧ i  <  s) := by omega
  have e5 : ¬ (j=c ∧ s < i ∧ i≤r) := by omega
  have e6 : ¬ (i=s ∧ c < j ∧ j < t) := by omega
  unfold ldMap ldFlip
  constructor
  · rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6]
  · rw [if_neg e0, if_neg e5, if_neg e6]

lemma rightStep (m : Move X Y r c s t) (h : c < j) (k : j < t)
    (d : Y.colLen (j+1) < X.colLen j) :
    s+1 < X.colLen j ∧ X.colLen j ≤ r ∧
    X.rowLen (X.colLen j) < Y.rowLen (X.colLen j-1) ∧
    Y.rowLen (X.colLen j-1) = j+1 := by
  have := m.ys
  have := m.xr
  have := rc Y s (j+1)
  have := rc X r j
  have le : X.colLen j ≤ r := by omega
  have gt : s+1 < X.colLen j := by omega
  have := m.row (X.colLen j-1) (by omega) (by omega)
  have := rc X (X.colLen j-1) j
  have := rc Y (X.colLen j-1) (j+1)
  have := rc X (X.colLen j) j
  omega

lemma upStep (m : Move X Y r c s t) (h : s+1 < i) (k : i ≤ r)
    (d : X.rowLen i < Y.rowLen (i-1)) :
    c < Y.rowLen (i-1)-1 ∧ Y.rowLen (i-1)-1 < t ∧
    Y.colLen (Y.rowLen (i-1)-1+1) < X.colLen (Y.rowLen (i-1)-1) ∧
    X.colLen (Y.rowLen (i-1)-1) = i := by
  have := m.row (i-1) (by omega) (by omega)
  have := m.xc
  have := m.xt
  have := rc X i c
  have := rc X (i-1) t
  have := rc X i (Y.rowLen (i-1)-1)
  have := rc X (i-1) (Y.rowLen (i-1)-1)
  have := rc Y (i-1) (Y.rowLen (i-1)-1+1)
  omega

lemma counts (m : Move X Y r c s t) :
    countFlipsUp X Y (r,c) (s,t) = countFlipsRight X Y (r,c) (s,t) + 1 := by
  let U := (Finset.range (r+1)).filter fun i => s+1 < i ∧ X.rowLen i < Y.rowLen (i-1)
  let R := (Finset.range t).filter fun j => c < j ∧ Y.colLen (j+1) < X.colLen j
  have hu : countFlipsUp X Y (r,c) (s,t) = (insert (s+1) U).card := by
    unfold countFlipsUp
    rw [cardRange]
    congr 1
    ext i
    simp only [U,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true,decide_eq_true_eq,
      Finset.mem_insert]
    have := m.rs
    by_cases h : s < i ∧ i ≤ r
    · rw [(up m h.1 h.2).2,decide_eq_true_eq]
      by_cases e : i = s+1
      · subst i
        have := m.ys
        have := m.xs
        have := X.anti s
        simp [m.ys]; omega
      · omega
    · omega
  have hr : countFlipsRight X Y (r,c) (s,t) = R.card := by
    unfold countFlipsRight
    rw [cardRange]
    congr 1
    ext j
    simp only [R,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : c < j ∧ j < t
    · rw [(right m h.1 h.2).2,decide_eq_true_eq]
    · omega
  rw [hu,hr,Finset.card_insert_of_notMem (by simp [U])]
  congr 1
  apply Finset.card_bij' (fun i _ => Y.rowLen (i-1)-1) (fun j _ => X.colLen j)
  · intro i hi
    simp [U] at hi
    obtain ⟨a,b,d,_⟩ := upStep m hi.2.1 (by omega) hi.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,a,d⟩
  · intro j hj
    simp [R] at hj
    obtain ⟨a,b,d,_⟩ := rightStep m hj.2.1 hj.1 hj.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),a,d⟩
  · intro i hi
    simp [U] at hi
    exact (upStep m hi.2.1 (by omega) hi.2.2).2.2.2
  · intro j hj
    simp [R] at hj
    rw [(rightStep m hj.2.1 hj.1 hj.2.2).2.2.2,Nat.add_sub_cancel]

def Good (X Y : YoungDiag) (r c s t : ℕ) (p q : ℕ × ℕ) (f : Bool) : Prop :=
  Y.mem q ∧
  ldMap Y.conj X.conj (t,s) (c,r) (swapBox q) = swapBox p ∧
  ldFlip Y.conj X.conj (t,s) (c,r) (swapBox q) = f ∧
  (f = false → ¬ ((p.1 = r ∨ p.1 = s) ∧ p.2 < c) →
   ¬ ((p.2 = c ∨ p.2 = t) ∧ p.1 < s) →
   armLen Y q = armLen X p ∧ legLen Y q = legLen X p)

lemma goodUp (m : Move X Y r c s t) (h : s < i) (k : i ≤ r) :
    Good X Y r c s t (i,c) (ldMap X Y (r,c) (s,t) (i,c)) (ldFlip X Y (r,c) (s,t) (i,c)) := by
  rw [(up m h k).1,(up m h k).2]
  have := m.xc
  have := m.yc
  have := m.xt
  have := m.ys
  have := rc X i c
  have := rc X i t
  by_cases d : X.rowLen i < Y.rowLen (i-1)
  · rw [if_pos d,decide_eq_true d]
    have a : c < X.rowLen i := by omega
    have b : X.rowLen i ≤ t := by omega
    have e : Y.colLen (X.rowLen i) = i := by
      have := rc Y (i-1) (X.rowLen i)
      have := rc Y i (X.rowLen i)
      have le : Y.rowLen i ≤ X.rowLen i := by
        by_cases u : i = r
        · subst i; rw [m.yr,m.xr]; omega
        · rw [m.row i u (by omega)]
      omega
    have g : Y.colLen (X.rowLen i) < X.colLen (X.rowLen i-1) := by
      have := rc X i (X.rowLen i-1)
      omega
    obtain ⟨u,v⟩ := up (dual m) a b
    change ldMap _ _ _ _ _ = (if Y.colLen (X.rowLen i) < X.colLen (X.rowLen i-1)
      then (c,Y.colLen (X.rowLen i)) else _) at u
    rw [if_pos g,e] at u
    exact ⟨show X.rowLen i < Y.rowLen s by omega,u,v.trans (decide_eq_true g),by simp⟩
  · rw [if_neg d,decide_eq_false d]
    have a : s < i-1 := by
      by_contra hn
      have e : i-1 = s := by omega
      rw [e,m.ys] at d
      omega
    have e : Y.rowLen (i-1) = X.rowLen i := by
      have eq := m.row (i-1) (by omega) (by omega)
      have := monoR X (show i-1 ≤ i by omega)
      omega
    obtain ⟨u,v⟩ := right (dual m) a (show i-1 < r by omega)
    simp only [cc,show i-1+1 = i by omega,e,lt_self_iff_false,↓reduceIte,decide_false] at u v
    refine ⟨show c < Y.rowLen (i-1) by omega,u,v,?_⟩
    simp only [armLen,legLen]
    omega

lemma goodRight (m : Move X Y r c s t) (h : c < j) (k : j < t) :
    Good X Y r c s t (s,j) (ldMap X Y (r,c) (s,t) (s,j)) (ldFlip X Y (r,c) (s,t) (s,j)) := by
  rw [(right m h k).1,(right m h k).2]
  have := m.xs
  have := m.ys
  by_cases d : Y.colLen (j+1) < X.colLen j
  · rw [if_pos d,decide_eq_true d]
    obtain ⟨a,b,g,e⟩ := rightStep m h k d
    obtain ⟨u,v⟩ := right (dual m) (show s < X.colLen j-1 by omega)
      (show X.colLen j-1 < r by omega)
    simp only [cc,show X.colLen j-1+1 = X.colLen j by omega,if_pos g,decide_eq_true g] at u v
    rw [e,Nat.add_sub_cancel] at u
    exact ⟨show c < Y.rowLen (X.colLen j-1) by omega,u,v,by simp⟩
  · rw [if_neg d,decide_eq_false d]
    have e : Y.colLen (j+1) = X.colLen j := by
      have := m.col j (by omega) (by omega)
      have le : Y.colLen (j+1) ≤ Y.colLen j := Y.conj.anti j
      omega
    obtain ⟨u,v⟩ := up (dual m) (show c < j+1 by omega) k
    change ldMap _ _ _ _ _ = (if Y.colLen (j+1) < X.colLen (j+1-1)
      then (c,Y.colLen (j+1)) else _) at u
    rw [Nat.add_sub_cancel,if_neg d] at u
    change _ = decide (Y.colLen (j+1) < X.colLen (j+1-1)) at v
    rw [Nat.add_sub_cancel,decide_eq_false d] at v
    refine ⟨show j+1 < Y.rowLen s by omega,u,v,?_⟩
    simp only [armLen,legLen]
    omega

lemma outside (m : Move X Y r c s t) (p : ℕ × ℕ) (hp : X.mem p)
    (hn : ¬ isHighlighted (r,c) (s,t) p) :
    p.1 ≠ r ∧ p.1 ≠ s ∧ p.2 ≠ c ∧ p.2 ≠ t := by
  obtain ⟨i,j⟩ := p
  simp only [isHighlighted,Prod.mk.injEq] at hn
  change j < X.rowLen i at hp
  have hc := (rc X i j).mpr hp
  have := m.rs
  have := m.ct
  simp only
  refine ⟨?_,?_,?_,?_⟩
  · intro e; subst i; rw [m.xr] at hp; omega
  · intro e; subst i; rw [m.xs] at hp; omega
  · intro e; subst j; rw [m.xc] at hc; omega
  · intro e; subst j; rw [m.xt] at hc; omega

lemma good (m : Move X Y r c s t) (p : ℕ × ℕ) (hp : X.mem p) :
    Good X Y r c s t p (ldMap X Y (r,c) (s,t) p) (ldFlip X Y (r,c) (s,t) p) := by
  obtain ⟨i,j⟩ := p
  by_cases hn : isHighlighted (r,c) (s,t) (i,j)
  · have := m.rs
    have := m.ct
    have := m.ys
    have := m.yr
    have := m.yc
    have := m.yt
    simp only [isHighlighted,Prod.mk.injEq] at hn
    rcases hn with ⟨rfl,rfl⟩ | ⟨rfl | rfl,h⟩ | ⟨rfl | rfl,h⟩ | ⟨rfl,h,k⟩ | ⟨rfl,h,k⟩
    · rw [(pivot m).1,(pivot m).2]
      exact ⟨show j < Y.rowLen i by omega,(pivot (dual m)).1,(pivot (dual m)).2,by simp⟩
    · rw [(leftA m h).1,(leftA m h).2]
      obtain ⟨u,v⟩ := lowA (dual m) h
      exact ⟨show j < Y.rowLen s by omega,u,v,by simp [h]⟩
    · rw [(leftB m h).1,(leftB m h).2]
      obtain ⟨u,v⟩ := lowB (dual m) h
      exact ⟨show j < Y.rowLen r by omega,u,v,by simp [h]⟩
    · rw [(lowA m h).1,(lowA m h).2]
      obtain ⟨u,v⟩ := leftA (dual m) h
      exact ⟨(rc Y i t).mp (by omega),u,v,by simp [h]⟩
    · rw [(lowB m h).1,(lowB m h).2]
      obtain ⟨u,v⟩ := leftB (dual m) h
      exact ⟨(rc Y i c).mp (by omega),u,v,by simp [h]⟩
    · exact goodUp m h k
    · exact goodRight m h k
  · obtain ⟨a,b,d,e⟩ := outside m (i,j) hp hn
    rw [(fixed m a b d e).1,(fixed m a b d e).2]
    obtain ⟨u,v⟩ := fixed (dual m) e d b a
    refine ⟨?_,u,v,?_⟩
    · change j < Y.rowLen i
      rw [m.row i a b]
      exact hp
    · simp [armLen,legLen,m.row i a b,m.col j d e]

lemma doubleMap (X Y : YoungDiag) (a b p : ℕ × ℕ) :
    ldMap X.conj.conj Y.conj.conj a b p = ldMap X Y a b p := by
  have hr (Z : YoungDiag) (i : ℕ) : Z.conj.conj.rowLen i = Z.rowLen i := cc Z i
  have hc (Z : YoungDiag) (i : ℕ) : Z.conj.conj.colLen i = Z.colLen i := cc Z.conj i
  simp only [ldMap,hr,hc]

lemma act (m : Move X Y r c s t) (L : ℕ × ℕ → HookKind) (p : ℕ × ℕ) (hp : X.mem p) :
    ldAction X Y (r,c) (s,t) L (ldMap X Y (r,c) (s,t) p) =
      (if ldFlip X Y (r,c) (s,t) p then (L p).flip else L p) := by
  obtain ⟨_,u,_,_⟩ := good m p hp
  unfold ldAction
  rw [show swapBox (s,t) = (t,s) from rfl,show swapBox (r,c) = (c,r) from rfl,u]
  rfl

lemma twice (m : Move X Y r c s t) (L : ℕ × ℕ → HookKind) (p : ℕ × ℕ) (hp : X.mem p) :
    ldAction Y.conj X.conj (t,s) (c,r)
      (fun q => ldAction X Y (r,c) (s,t) L (swapBox q)) (swapBox p) = L p := by
  obtain ⟨_,_,v,_⟩ := good m p hp
  rw [ldAction]
  simp only [doubleMap,show swapBox (c,r) = (r,c) from rfl,
    show swapBox (t,s) = (s,t) from rfl,show ∀ z, swapBox (swapBox z) = z from fun _ => rfl,
    v,act m L p hp]
  cases ldFlip X Y (r,c) (s,t) p <;> cases L p <;> rfl

end OMA.Aux_mo_496347
open OMA.Aux_mo_496347

theorem OMA.solution : type_of% @OMA.S_mo_496347.main := by
  constructor
  · rintro X ⟨r,c⟩ ⟨s,t⟩ a b rs ct
    refine ⟨existsY a b rs ct,?_⟩
    intro Y hy
    have m := mkMove a b rs ct hy
    refine ⟨?_,?_,?_,?_,?_,?_,counts m⟩
    · simp only [jackHook,armLen,legLen,m.xs,m.ys,m.xc,m.yc,Prod.mk.injEq]
      have := m.rs
      have := m.ct
      omega
    · rintro ⟨i,j⟩ hp hn
      obtain ⟨u,v,w,z⟩ := outside m (i,j) hp hn
      exact ⟨(fixed m u v w z).1,(fixed m u v w z).2,by
        simp [armLen,legLen,m.row i u v,m.col j w z]⟩
    · intro p hp
      obtain ⟨h,u,v,_⟩ := good m p hp
      exact ⟨h,u,v⟩
    · intro q hq
      obtain ⟨h,u,_,_⟩ := good (dual m) (swapBox q) ((rc Y q.1 q.2).mpr hq)
      rw [doubleMap] at u
      exact ⟨(rc X _ _).mp h,u⟩
    · intro L p hp
      exact ⟨act m L p hp,twice m L p hp⟩
    · intro p hp
      exact (good m p hp).2.2.2
  · rintro ⟨i,j⟩ hp
    simp only [YoungDiag.mem,diag321] at hp
    split at hp
    · have hj : j < 3 := by omega
      interval_cases i <;> interval_cases j <;> first | omega | decide
    · omega
