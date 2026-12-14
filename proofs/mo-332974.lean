import OMAStatements.S_mo_332974
import Mathlib

open OMA.S_mo_332974 Equiv
namespace FlagProof
noncomputable section
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) Quat
abbrev G (n : ℕ) := (M n)ˣ
abbrev W (n : ℕ) := Perm (Fin n)
def U (a : G n) := IsUpperTri a.val

lemma oneU : U (1 : G n) := by
  intro i j h
  simp [h.ne']

lemma prodU {a b : G n} (ha : U a) (hb : U b) : U (a*b) := by
  intro i j h
  rw [Units.val_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with e|e
  · rw [ha i k e, zero_mul]
  rw [hb k j (h.trans_le e), mul_zero]

lemma invDiag {a : G n} (ha : U a) :
    U a⁻¹ ∧ ∀ j, a.val j j ≠ 0 := by
  have H (j : Fin n) : (∀ i, j < i → (a⁻¹).val i j = 0) ∧ a.val j j ≠ 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have E (i : Fin n) (hi : j ≤ i) :
          (a⁻¹).val i j * a.val j j = if i = j then 1 else 0 := by
        have h := congrArg (fun m : M n => m i j) a.inv_val
        dsimp at h
        rw [Matrix.one_apply, Matrix.mul_apply, Finset.sum_eq_single j] at h
        · exact h
        · intro k _ hk
          rcases hk.lt_or_gt with l|l
          · rw [(ih k l).1 i (l.trans_le hi), zero_mul]
          rw [ha k j l, mul_zero]
        · simp
      have d : a.val j j ≠ 0 := by
        intro z
        simpa [z] using E j le_rfl
      refine ⟨fun i hi => ?_, d⟩
      simpa [hi.ne', d] using E i hi.le
  exact ⟨fun i j h => (H j).1 i h, fun j => (H j).2⟩

lemma rp (a : M n) (w : W n) (i j : Fin n) :
    (a * permMat w) i j = a i (w j) := by
  simp [Matrix.mul_apply, permMat]

lemma lp (a : M n) (w : W n) (i j : Fin n) :
    (permMat w * a) i j = a (w.symm i) j := by
  simp [Matrix.mul_apply, permMat, ← w.symm_apply_eq]

lemma pp (v w : W n) : permUnit (v*w) = permUnit v * permUnit w := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (rp (permMat v) w i j).symm

def T (i j : Fin n) (h : i ≠ j) (x : Quat) : G n where
  val := 1 + Matrix.single i j x
  inv := 1 - Matrix.single i j x
  val_inv := by simp [mul_sub, add_mul, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  inv_val := by simp [sub_mul, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]

lemma tu {i j : Fin n} (h : i < j) (x : Quat) : U (T i j h.ne x) := by
  intro k l e
  simp [T, e.ne', show ¬(i = k ∧ j = l) by omega]

lemma rt (a : G n) {i j : Fin n} (h : i ≠ j) (x : Quat) (k l : Fin n) :
    (a*T i j h x).val k l = a.val k l + if l = j then a.val k i * x else 0 := by
  by_cases e : l = j
  · subst l
    simp [T, mul_add, Matrix.mul_single_apply_same]
  simp [T, mul_add, Matrix.mul_single_apply_of_ne _ _ _ _ _ e, e]

def D (j : Fin n) (x : Quat) (h : x ≠ 0) : G n where
  val := Matrix.diagonal (fun k => if k = j then x⁻¹ else 1)
  inv := Matrix.diagonal (fun k => if k = j then x else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := Quat) using 2
    funext k
    split <;> simp [h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := Quat) using 2
    funext k
    split <;> simp [h]

def Good (a : G n) (p : Fin n → Fin n) (k : ℕ) :=
  ∀ j : Fin n, j.val < k → a.val (p j) j = 1 ∧
    (∀ i, p j < i → a.val i j = 0) ∧ (∀ l, l < j → a.val (p l) j = 0)

lemma reduceCols (g : G n) (k : ℕ) (hk : k ≤ n) :
    ∃ (b : G n) (p : Fin n → Fin n), U b ∧ Good (g*b) p k := by
  classical
  induction k with
  | zero => exact ⟨1, id, oneU, fun j h => by omega⟩
  | succ k ih =>
    obtain ⟨b,p,hb,H⟩ := ih (by omega)
    let j : Fin n := ⟨k,hk⟩
    have jk : j.val = k := rfl
    have clearCol (m : ℕ) (hm : m ≤ k) :
        ∃ c : G n, U c ∧ Good (g*c) p k ∧
          ∀ l : Fin n, l.val < m → (g*c).val (p l) j = 0 := by
      induction m with
      | zero => exact ⟨b,hb,H,fun l h => by omega⟩
      | succ m im =>
        obtain ⟨c,hc,F,Z⟩ := im (by omega)
        let i : Fin n := ⟨m,by omega⟩
        have im' : i.val = m := rfl
        have ij : i < j := hm
        refine ⟨c*T i j ij.ne (-(g*c).val (p i) j), prodU hc (tu ij _), ?_, ?_⟩
        · intro l hl
          have e : l ≠ j := by omega
          simp only [← mul_assoc, rt, if_neg e, add_zero]
          exact F l hl
        intro l hl
        rw [← mul_assoc, rt, if_pos rfl]
        by_cases e : l = i
        · subst l
          rw [(F i hm).1, one_mul, add_neg_cancel]
        rw [Z l (by omega), (F i hm).2.2 l (by omega), zero_mul, add_zero]
    obtain ⟨c,hc,F,Z⟩ := clearCol k le_rfl
    let a := g*c
    let S := Finset.univ.filter (fun i => a.val i j ≠ 0)
    have hs : S.Nonempty := by
      by_contra e
      have z (i) : a.val i j = 0 := by
        by_contra hi
        exact e ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      have q := congrArg (fun m : M n => m j j) a.inv_val
      simp [Matrix.mul_apply,z] at q
    let r := S.max' hs
    have d := (Finset.mem_filter.mp (S.max'_mem hs)).2
    let t := D j (a.val r j) d
    have ht : U t := by
      intro i l h
      simp [t,D,h.ne']
    have E (i l) : (g*(c*t)).val i l = a.val i l * (if l = j then (a.val r j)⁻¹ else 1) := by
      rw [← mul_assoc, Units.val_mul]
      exact Matrix.mul_diagonal _ _ _ _
    refine ⟨c*t, Function.update p j r, prodU hc ht, ?_⟩
    intro l hl
    by_cases e : l = j
    · subst l
      rw [Function.update_self]
      refine ⟨by simpa [E] using mul_inv_cancel₀ d, ?_, ?_⟩
      · intro i hi
        have z : a.val i j = 0 := by
          by_contra hi'
          exact hi.not_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩))
        simp [E,z]
      intro i hi
      have z : a.val (p i) j = 0 := Z i hi
      simp [E,Function.update_of_ne hi.ne,z]
    have L := F l (by omega)
    simp only [E, if_neg e, mul_one, Function.update_of_ne e]
    exact ⟨L.1,L.2.1,fun i hi => by rw [Function.update_of_ne (show i ≠ j by omega)]; exact L.2.2 i hi⟩

lemma normal (g : G n) : ∃ (w : W n) (u b : G n),
    IsSchubertUnipotent w u.val ∧ U b ∧ g = u * permUnit w * b := by
  obtain ⟨b,p,hb,H⟩ := reduceCols g n le_rfl
  have F (j : Fin n) := H j j.isLt
  have N (i j) (h : i < j) : p i ≠ p j := by
    intro e
    have z := (F j).2.2 i h
    rw [e,(F j).1] at z
    exact one_ne_zero z
  have inj : Function.Injective p := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => N j i h e.symm) (le_of_not_gt fun h => N i j h e)
  let w := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  let u := g*b*(permUnit w)⁻¹
  have E (i j) : u.val i j = (g*b).val i (w.symm j) := rp _ w.symm _ _
  have P (j) : p (w.symm j) = j := w.apply_symm_apply j
  refine ⟨w,u,b⁻¹,⟨⟨?_,?_⟩,?_⟩,(invDiag hb).1,by simp [u,mul_assoc]⟩
  · intro i j h
    rw [E]
    exact (F _).2.1 i (by rwa [P])
  · intro i
    rw [E]
    simpa only [P] using (F (w.symm i)).1
  intro i j _ h
  rw [E]
  simpa only [P] using (F (w.symm j)).2.2 _ h

lemma cellLe {g : G n} {v w : W n} (h : InBruhatCell v g) (k : InBruhatCell w g)
    (j : Fin n) : v j ≤ w j := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,E⟩ := k
  have L := prodU (invDiag ha).1 hc
  have R := prodU hb (invDiag hd).1
  have q : permUnit v * (b*d⁻¹) = (a⁻¹*c)*permUnit w := by
    calc
      _ = a⁻¹ * (a * permUnit v * b) * d⁻¹ := by group
      _ = _ := by rw [E]; group
  have t := congrArg (fun x : G n => x.val (v j) j) q
  change (permMat v * (b*d⁻¹).val) _ _ = ((a⁻¹*c).val * permMat w) _ _ at t
  rw [lp,rp,v.symm_apply_apply] at t
  exact le_of_not_gt fun h => (invDiag R).2 j (t.trans (L _ _ h))

lemma uniqueW {g : G n} {v w : W n} (h : InBruhatCell v g) (k : InBruhatCell w g) :
    v = w := by
  ext j
  exact le_antisymm (cellLe h k j) (cellLe k h j)

lemma lower {w : W n} {u : M n} (h : IsSchubertUnipotent w u) (i j : Fin n)
    (e : i < j) : u (w i) (w j) = 0 := by
  rcases (w.injective.ne e.ne).lt_or_gt with t|t
  · exact h.2 _ _ t (by simpa)
  exact h.1.1 _ _ t

lemma uniqueU {w : W n} {u v : M n} (hu : IsSchubertUnipotent w u)
    (hv : IsSchubertUnipotent w v) {b : G n} (hb : U b)
    (E : u * permMat w * b.val = v * permMat w) : u = v := by
  have B (i : Fin n) : ∀ j, b.val i j = if i = j then 1 else 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro j
      rcases lt_or_ge j i with e|e
      · rw [hb _ _ e,if_neg e.ne']
      have q := congrArg (fun x : M n => x (w i) j) E
      change (u * permMat w * b.val) _ _ = (v * permMat w) _ _ at q
      rw [rp,Matrix.mul_apply,Finset.sum_eq_single i] at q
      · rw [rp,hu.1.2,one_mul] at q
        rw [q]
        rcases e.eq_or_lt with rfl|l
        · simp [hv.1.2]
        rw [lower hv i j l,if_neg l.ne]
      · intro k _ h
        rw [rp]
        rcases h.lt_or_gt with l|l
        · rw [ih k l, if_neg (l.trans_le e).ne,mul_zero]
        rw [lower hu i k l,zero_mul]
      simp
  have q : b.val = 1 := Matrix.ext fun i j => by rw [B,Matrix.one_apply]
  rw [q,mul_one] at E
  apply Matrix.ext
  intro i j
  have t := congrArg (fun x : M n => x i (w.symm j)) E
  simpa only [rp,apply_symm_apply] using t

lemma canonical {w : W n} {g : G n} (h : InBruhatCell w g) :
    ∃! u : M n, IsSchubertUnipotent w u ∧
      ∃ b : G n, IsUpperTri b.val ∧ g.val = u * permMat w * b.val := by
  obtain ⟨v,u,b,hu,hb,E⟩ := normal g
  have e := uniqueW h (show InBruhatCell v g from ⟨u,b,hu.1.1,hb,E⟩)
  subst v
  refine ⟨u.val,⟨hu,b,hb,congrArg Units.val E⟩,?_⟩
  rintro x ⟨hx,c,hc,q⟩
  apply uniqueU hx hu (prodU hc (invDiag hb).1)
  rw [Units.val_mul, ← mul_assoc, ← q,E,Units.val_mul,mul_assoc]
  simp
  rfl

lemma entry (a : G n) (w : W n) (i j : Fin n) :
    (permUnit w * a).val i j = a.val (w.symm i) j := lp _ _ _ _

lemma conjEntry (a : G n) (w : W n) (i j : Fin n) :
    (permUnit w * a * (permUnit w)⁻¹).val i j = a.val (w.symm i) (w.symm j) :=
  (rp (permUnit w * a).val w.symm i j).trans (entry _ _ _ _)

lemma moveT (w : W n) {i j : Fin n} (h : i ≠ j) (x : Quat)
    (l : w.symm i < w.symm j) :
    U ((permUnit w)⁻¹ * T i j h x * permUnit w) := by
  intro k m e
  have E : (permUnit w)⁻¹ = permUnit w.symm := rfl
  change (((permUnit w)⁻¹ * T i j h x).val * permMat w) k m = 0
  rw [rp,E,entry]
  have z : ¬(i = w k ∧ j = w m) := by
    rintro ⟨rfl,rfl⟩
    simp at l
    exact e.not_ge l.le
  simp [T,z,w.injective.ne e.ne']

lemma cross {i j : Fin n} (h : j.val = i.val + 1) {b : G n} (hb : U b)
    (z : b.val i j = 0) :
    U (permUnit (swap i j) * b * (permUnit (swap i j))⁻¹) := by
  intro k l e
  rw [conjEntry,show (swap i j).symm = swap i j from rfl]
  by_cases q : k = j ∧ l = i
  · rw [q.1,q.2,swap_apply_right,swap_apply_left,z]
  apply hb
  simp only [swap_apply_def]
  split_ifs <;> omega

lemma upCase {i j : Fin n} (h : j.val = i.val + 1) {b : G n} (hb : U b)
    (w : W n) (l : w.symm i < w.symm j ∨ b.val i j = 0) :
    InBruhatCell (swap i j * w) (permUnit (swap i j) * b * permUnit w) := by
  let s := permUnit (swap i j)
  suffices ∃ t : G n, U (b*t) ∧ (b*t).val i j = 0 ∧ U ((permUnit w)⁻¹*t*permUnit w) by
    obtain ⟨t,ht,z,r⟩ := this
    refine ⟨s*(b*t)*s⁻¹, ((permUnit w)⁻¹*t*permUnit w)⁻¹, cross h ht z,(invDiag r).1,?_⟩
    rw [pp]
    dsimp [s]
    group
  rcases l with l|z
  · have ij : i < j := by omega
    let x := -(b.val i i)⁻¹ * b.val i j
    refine ⟨T i j ij.ne x, prodU hb (tu ij x), ?_, moveT w _ _ l⟩
    rw [rt,if_pos rfl]
    simp [x,(invDiag hb).2 i]
  exact ⟨1,by simpa,by simpa,by simpa using (oneU (n := n))⟩

lemma downCase {i j : Fin n} (h : j.val = i.val + 1) {b : G n} (hb : U b)
    (w : W n) (l : w.symm j < w.symm i) (z : b.val i j ≠ 0) :
    InBruhatCell w (permUnit (swap i j) * b * permUnit w) := by
  have ji : j ≠ i := by omega
  let x := -(b.val i j)⁻¹ * b.val i i
  let t := T j i ji x
  have r := moveT w ji x l
  refine ⟨permUnit (swap i j)*b*t, ((permUnit w)⁻¹*t*permUnit w)⁻¹, ?_,(invDiag r).1,by group⟩
  intro k m e
  unfold t
  rw [rt,entry,entry,show (swap i j).symm = swap i j from rfl]
  by_cases q : k = j ∧ m = i
  · rw [q.1,q.2,swap_apply_right,if_pos rfl]
    simp [x,z]
  have a : m < swap i j k := by simp only [swap_apply_def]; split_ifs <;> omega
  rw [hb _ _ a,zero_add]
  split
  · rw [hb _ _ (show j < swap i j k by simp only [swap_apply_def]; split_ifs <;> omega),zero_mul]
  rfl

lemma wrap {v w y : W n} {a b c d : G n} (ha : U a) (hd : U d)
    (h : InBruhatCell y (permUnit v * (b*c) * permUnit w)) :
    InBruhatCell y (a*permUnit v*b*(c*permUnit w*d)) := by
  obtain ⟨p,q,hp,hq,E⟩ := h
  refine ⟨a*p,q*d,prodU ha hp,prodU hq hd,?_⟩
  simpa only [mul_assoc] using congrArg (fun x => a*x*d) E

lemma plain (w : W n) : InBruhatCell w (permUnit w) :=
  ⟨1,1,oneU,oneU,by simp⟩

lemma count (w : W n) : (schubertPairs w).card = coxeterLen w := by
  unfold coxeterLen schubertPairs
  apply Finset.card_bij (fun p _ => (w.symm p.2,w.symm p.1))
  · rintro ⟨i,j⟩ h
    simp at h ⊢
    exact h.symm
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    simp at h ⊢
    exact h.symm
  rintro ⟨i,j⟩ h
  simp at h
  exact ⟨(w j,w i),by simp [h.1,h.2],by simp⟩

lemma coords (w : W n) (f : {p // p ∈ schubertPairs w} → Quat) :
    ∃! u : M n, IsSchubertUnipotent w u ∧
      ∀ p : {p // p ∈ schubertPairs w}, u p.val.1 p.val.2 = f p := by
  let u : M n := fun i j =>
    if h : (i,j) ∈ schubertPairs w then f ⟨(i,j),h⟩ else if i = j then 1 else 0
  refine ⟨u,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro i j h
    simp [u,schubertPairs,h.not_gt,h.ne']
  · intro i
    simp [u,schubertPairs]
  · intro i j h l
    simp [u,schubertPairs,l.not_gt,h.ne]
  · rintro ⟨⟨i,j⟩,h⟩
    simp [u,h]
  rintro v ⟨hv,H⟩
  apply Matrix.ext
  intro i j
  unfold u
  split
  next h => exact H ⟨(i,j),h⟩
  next h =>
    rcases lt_trichotomy i j with l|rfl|l
    · rw [if_neg l.ne]
      apply hv.2 i j l
      simp [schubertPairs,l] at h
      exact lt_of_le_of_ne h (w.symm.injective.ne l.ne)
    · simp [hv.1.2]
    rw [if_neg l.ne',hv.1.1 _ _ l]

lemma many {i j : Fin n} (h : i < j) :
    ∃ f : ℕ → G n, (∀ k, InBruhatCell (swap i j) (f k)) ∧
      ∀ k l, k ≠ l → ∀ b : G n, IsUpperTri b.val → f k ≠ f l * b := by
  let s := swap i j
  let t (k : ℕ) := T i j h.ne (k : Quat)
  have H (k) : IsSchubertUnipotent s (t k).val := by
    refine ⟨⟨tu h _,?_⟩,?_⟩
    · intro l
      simp [t,T,show ¬(i = l ∧ j = l) by omega]
    intro a b l q
    have e : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl,rfl⟩
      change swap i j i < swap i j j at q
      rw [swap_apply_left,swap_apply_right] at q
      exact h.not_ge q.le
    simp [t,T,l.ne,e]
  refine ⟨fun k => t k * permUnit s,fun k => ⟨t k,1,tu h _,oneU,by simp [s]⟩,?_⟩
  intro k l ne b hb E
  have q := uniqueU (H l) (H k) hb (congrArg Units.val E.symm)
  have r := congrArg (fun m : M n => m i j) q
  simp [t,T,h.ne] at r
  exact ne (by simpa using congrArg (fun x : Quat => x.re) r.symm)

def insertPerm (p : Fin (n+1) × W n) : W (n+1) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr p.2).trans (finSuccEquiv' p.1).symm)

lemma iz (i : Fin (n+1)) (v : W n) : insertPerm (i,v) 0 = i := by
  simp [insertPerm]

lemma isuc (i : Fin (n+1)) (v : W n) (j : Fin n) :
    insertPerm (i,v) j.succ = i.succAbove (v j) := by
  simp [insertPerm]

def insertEquiv (n : ℕ) : (Fin (n+1) × W n) ≃ W (n+1) :=
  Equiv.ofBijective insertPerm (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro ⟨i,v⟩ ⟨j,w⟩ h
      have e := congrArg (fun f : W (n+1) => f 0) h
      simp only [iz] at e
      subst j
      have : v = w := by
        ext k : 1
        have q := congrArg (fun f : W (n+1) => f k.succ) h
        simp only [isuc] at q
        exact (Fin.strictMono_succAbove i).injective q
      rw [this]
    simp [W,Fintype.card_perm,Nat.factorial_succ])

lemma lenSum (w : W n) : coxeterLen w =
    ∑ i, ∑ j, if i < j ∧ w j < w i then 1 else 0 := by
  unfold coxeterLen
  rw [← Fintype.sum_prod_type']
  simp [Finset.sum_boole]

lemma lenInsert (i : Fin (n+1)) (v : W n) :
    coxeterLen (insertPerm (i,v)) = i.val + coxeterLen v := by
  rw [lenSum, Fin.sum_univ_succ, lenSum]
  congr 1
  · have H := Equiv.sum_comp (insertPerm (i,v)) (fun j => if j < i then (1:ℕ) else 0)
    rw [iz, ← show (∑ j : Fin (n+1), if j < i then (1:ℕ) else 0) = i.val by
      rw [Finset.sum_boole, show Finset.univ.filter (fun j => j < i) = Finset.Iio i by ext; simp]; simp, ← H]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun j => if insertPerm (i,v) j < i then (1:ℕ) else 0)]
    simp [iz]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succ]
  simp [isuc,(Fin.strictMono_succAbove i).lt_iff_lt]

lemma poly (n : ℕ) :
    (∑ w : W n, (Polynomial.X : Polynomial ℤ) ^ (4 * coxeterLen w)) =
        ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), (Polynomial.X : Polynomial ℤ) ^ (4 * j) := by
  induction n with
  | zero => simp [W,coxeterLen]
  | succ n ih =>
    rw [Finset.prod_range_succ,← ih,← (insertEquiv n).sum_comp,Fintype.sum_prod_type,mul_comm,
      ← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change Polynomial.X ^ (4 * coxeterLen (insertPerm (i,v))) = _
    rw [lenInsert,Nat.mul_add,pow_add]

end
end FlagProof

open FlagProof

theorem OMA.solution : type_of% @OMA.S_mo_332974.main := by
  refine ⟨?_,?_,?_,poly⟩
  · intro n
    refine ⟨?_,fun w => ⟨count w,fun _ h => canonical h,coords w⟩⟩
    intro g
    obtain ⟨w,u,b,h,hb,E⟩ := normal g
    have H : InBruhatCell w g := ⟨u,b,h.1.1,hb,E⟩
    exact ⟨w,H,fun _ q => uniqueW q H⟩
  · intro n i hi w
    let j : Fin n := ⟨i.val + 1,hi⟩
    have h : j.val = i.val + 1 := rfl
    have ij : i < j := by omega
    let s := swap i j
    constructor
    · intro l
      constructor
      · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
        exact wrap ha hd (upCase h (prodU hb hc) w (.inl l))
      rintro _ ⟨a,b,ha,hb,rfl⟩
      refine ⟨a*permUnit s,permUnit w*b,⟨a,1,ha,oneU,by rw [mul_one]; rfl⟩,
        ⟨1,b,oneU,hb,by simp⟩,?_⟩
      rw [pp]
      simp only [mul_assoc]
      rfl
    intro l
    refine ⟨?_,⟨permUnit s,permUnit w,plain s,plain w,?_⟩,?_⟩
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
      by_cases z : (b*c).val i j = 0
      · exact Or.inl (wrap ha hd (upCase h (prodU hb hc) w (.inr z)))
      exact Or.inr (wrap ha hd (downCase h (prodU hb hc) w l z))
    · rw [← pp]
      exact plain (s*w)
    refine ⟨permUnit s*T i j ij.ne 1,permUnit w,
      ⟨1,_,oneU,tu ij 1,by rw [one_mul]; rfl⟩,plain w,
      downCase h (tu ij 1) w l ?_⟩
    simp [T,ij.ne]
  intro n hn
  exact many (i := (⟨0,by omega⟩ : Fin n)) (j := ⟨1,by omega⟩) (by exact Nat.zero_lt_one)
