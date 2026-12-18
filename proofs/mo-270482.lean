import OMAStatements.S_mo_270482
import Mathlib

namespace OMA.Aux270482

open OMA.S_mo_270482
open Finset

variable {w : ℕ}

def cells {n w : ℕ} (h : Fin n → ℕ) : Set ((Fin n × Fin w)) := {x | x.2.val < h x.1}

def legal {n k w : ℕ} (h : Fin n → ℕ) (p : Fin k → (Fin n × Fin w)) : Prop :=
  Set.range p=cells h ∧ ∀ i j, i < j → ¬p j≤p i
abbrev Paths {n w : ℕ} (k : ℕ) (h : Fin n → ℕ) := {p : Fin k → (Fin n × Fin w) // legal (w:=w) h p}

lemma path_inj {n k : ℕ} {h : Fin n → ℕ} {p : Fin k → (Fin n × Fin w)} (hp : legal h p) : Function.Injective p := by
  intro i j he
  rcases lt_trichotomy i j with hl|hl|hl
  · exact False.elim (hp.2 i j hl he.ge)
  · exact hl
  · exact False.elim (hp.2 j i hl he.le)

def corner {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : Prop :=
  0 < h i ∧ ∀ j, i < j → h j < h i

def decRow {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update h i (h i-1)

def tip {n : ℕ} (h : Fin n → ℕ) (hb : ∀ i, h i≤w) (i : Fin n) (hp : 0 < h i) : (Fin n × Fin w) :=
  (i,⟨h i-1,by have := hb i; omega⟩)

lemma tip_mem {n : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) (i : Fin n) (hc : corner h i) :
    tip h hb i hc.1∈cells h := by change h i-1 < h i; have := hc.1; omega

lemma other_cells {n : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) (i : Fin n) (hc : corner h i) (x : (Fin n × Fin w)) :
    x∈cells (decRow h i) ↔ x∈cells h ∧ x≠tip h hb i hc.1 := by
  obtain ⟨a,b⟩ := x
  by_cases hx : a=i
  · subst a
    simp [cells,decRow,tip,Fin.ext_iff]; omega
  · simp [cells,decRow,Function.update_of_ne hx,hx,tip]

lemma max_tip {n : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) (i : Fin n) (hc : corner h i)
    {x : (Fin n × Fin w)} (hx : x∈cells h) (hle : tip h hb i hc.1≤x) : x=tip h hb i hc.1 := by
  rcases x with ⟨a,b⟩
  have h1 : i≤a := hle.1
  have h2 : h i-1≤b.val := hle.2
  change b.val < h a at hx
  have he : i=a := by
    by_contra hne
    have := hc.2 a (lt_of_le_of_ne h1 hne)
    omega
  apply Prod.ext he.symm
  apply Fin.ext
  change b.val=h i-1
  subst a;omega

lemma last_tip {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) (p : Paths (w:=w) (k+1) h) :
    ∃ hc : corner h (p.val (Fin.last k)).1, p.val (Fin.last k)=tip h hb _ hc.1 := by
  let u := p.val (Fin.last k)
  have hu : u∈cells h := p.property.1 ▸ Set.mem_range_self _
  have hv : u.2.val < h u.1 := hu
  have huMax : ∀ x∈cells h, u≤x → x=u := by
    intro x hx hle
    rw [← p.property.1] at hx
    obtain ⟨j,rfl⟩ := hx
    rcases (Fin.le_last j).lt_or_eq with hj|hj
    · exact False.elim (p.property.2 _ _ hj hle)
    · rw [hj]
  have ht : u.2.val=h u.1-1 := by
    let v : (Fin n × Fin w) := (u.1,⟨h u.1-1,by have := hb u.1;omega⟩)
    have he := huMax v (by change h u.1-1 < h u.1;omega) ⟨le_rfl,by change u.2.val≤h u.1-1;omega⟩
    exact (congrArg (fun x : (Fin n × Fin w) => x.2.val) he).symm
  have hc : corner h u.1 := by
    refine ⟨by omega,fun j hj => ?_⟩
    by_contra! hle
    have he := huMax (j,u.2) (show u.2.val < h j by omega) ⟨hj.le,le_rfl⟩
    exact hj.ne (congrArg Prod.fst he).symm
  exact ⟨hc,Prod.ext rfl (Fin.ext ht)⟩

lemma crop_ok {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) (p : Paths (w:=w) (k+1) h)
    (i : Fin n) (hc : corner h i) (he : p.val (Fin.last k)=tip h hb i hc.1) :
    legal (decRow h i) (fun j : Fin k => p.val j.castSucc) := by
  refine ⟨?_,fun a b hlt => p.property.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)⟩
  ext x
  rw [other_cells hb i hc]
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨p.property.1 ▸ Set.mem_range_self _,?_⟩
    rw [← he]
    exact (path_inj p.property).ne (Fin.castSucc_lt_last j).ne
  · rintro ⟨hx,hne⟩
    rw [← p.property.1] at hx
    obtain ⟨j,rfl⟩ := hx
    induction j using Fin.lastCases with
    | last => exact False.elim (hne he)
    | cast j => exact ⟨j,rfl⟩

lemma grow_ok {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) (i : Fin n) (hc : corner h i)
    (p : Paths (w:=w) k (decRow h i)) : legal h (Fin.snoc p.val (tip h hb i hc.1)) := by
  let u := tip h hb i hc.1
  have hmem (j : Fin k) : p.val j∈cells (decRow h i) := p.property.1 ▸ Set.mem_range_self _
  refine ⟨?_,?_⟩
  · ext x
    constructor
    · rintro ⟨j,rfl⟩
      induction j using Fin.lastCases with
      | last => simpa using tip_mem hb i hc
      | cast j => simpa using ((other_cells hb i hc _).mp (hmem j)).1
    · intro hx
      by_cases he : x=u
      · exact ⟨Fin.last k,by simpa [u] using he.symm⟩
      · have hh := (other_cells hb i hc x).mpr ⟨hx,he⟩
        rw [← p.property.1] at hh
        obtain ⟨j,rfl⟩ := hh
        exact ⟨j.castSucc,by simp⟩
  · intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact False.elim (lt_irrefl _ hab)
      | cast j =>
        simp only [Fin.snoc_last,Fin.snoc_castSucc]
        have hh := (other_cells hb i hc _).mp (hmem j)
        exact fun hlo => hh.2 (max_tip hb i hc hh.1 hlo)
    | cast j =>
      induction a using Fin.lastCases with
      | last => exact False.elim ((Fin.le_last _).not_gt hab)
      | cast l => simpa using p.property.2 l j (Fin.castSucc_lt_castSucc_iff.mp hab)

noncomputable def crop {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) (p : Paths (w:=w) (k+1) h) :
    (i : {j // corner h j}) × Paths (w:=w) k (decRow h i.val) :=
  ⟨⟨_,(last_tip hb p).choose⟩,⟨_,crop_ok hb p _ (last_tip hb p).choose (last_tip hb p).choose_spec⟩⟩

noncomputable def grow {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w)
    (p : (i : {j // corner h j}) × Paths (w:=w) k (decRow h i.val)) : Paths (w:=w) (k+1) h :=
  ⟨_,grow_ok hb p.1.val p.1.property p.2⟩

lemma pathHEq {n k : ℕ} {h g : Fin n → ℕ} (he : h=g) {a : Paths (w:=w) k h} {b : Paths (w:=w) k g} (hh : a.val=b.val) : HEq a b := by
  subst g;exact heq_of_eq (Subtype.ext hh)

noncomputable def recurrenceEquiv {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) :
    Paths (w:=w) (k+1) h ≃ ((i : {j // corner h j}) × Paths (w:=w) k (decRow h i.val)) where
  toFun := crop hb
  invFun := grow hb
  left_inv p := by
    apply Subtype.ext;funext j
    induction j using Fin.lastCases with
    | last => simpa [grow,crop] using (last_tip hb p).choose_spec.symm
    | cast j => simp [grow,crop]
  right_inv := by
    rintro ⟨⟨i,hi⟩,p⟩
    apply Sigma.ext
    · apply Subtype.ext
      simp [crop,grow,tip]
    · apply pathHEq
      · simp [crop,grow,tip]
      · funext j; simp [crop,grow]

def kernel (x y : ℕ) : ℚ := if y≤x then (Nat.factorial (x-y) : ℚ)⁻¹ else 0

lemma kernel_succ (x y : ℕ) : ((x+1:ℕ)- (y:ℚ))*kernel (x+1) y = kernel x y := by
  by_cases h : y≤x
  · rw [kernel,if_pos (by omega),kernel,if_pos h,show x+1-y=(x-y)+1 by omega,Nat.factorial_succ]
    have he : ((x+1:ℕ):ℚ)-(y:ℚ) = (↑(x-y):ℚ)+1 := by rw [Nat.cast_sub h];push_cast;ring
    rw [he]
    push_cast
    field_simp
  · by_cases he : y=x+1
    · subst y;simp [kernel]
    · simp [kernel,if_neg h,if_neg (show ¬y≤x+1 by omega)]

def posn {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ := h i + i.rev.val

def mat {n : ℕ} (h : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun r i => kernel (posn h i) r.rev.val

def altered {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  fun r j => (if j=i then (posn h j:ℚ)-(r.rev.val:ℚ) else 1) * mat h r j

lemma det_rec {n : ℕ} (h : Fin n → ℕ) :
    ∑ i, (altered h i).det = (∑ i, (h i:ℚ))*(mat h).det := by
  classical
  simp only [Matrix.det_apply',altered,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hid : (∑ i, ((posn h i:ℚ)-((s i).rev.val:ℚ)))=∑ i, (h i:ℚ) := by
    simp only [posn,Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [Equiv.sum_comp s (fun i : Fin n => (i.rev.val:ℚ))]
    ring
  rw [← hid,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma det_good {n : ℕ} (h : Fin n → ℕ) (i : Fin n) (hc : corner h i) :
    altered h i = mat (decRow h i) := by
  ext r j
  by_cases he : j=i
  · subst j
    simp only [altered,if_pos rfl,mat,posn,decRow,Function.update_self]
    have hpos := hc.1
    have he : h i+i.rev.val=(h i-1+i.rev.val)+1 := by omega
    rw [he]
    exact kernel_succ _ _
  · simp [altered,mat,posn,decRow,he]

lemma det_bad {n : ℕ} (h : Fin n → ℕ) (hm : Antitone h) (i : Fin n) (hc : ¬corner h i) :
    (altered h i).det=0 := by
  by_cases hj : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,hj⟩
    have hij : i < j := by change i.val < i.val+1; omega
    have he : h j=h i := by
      apply le_antisymm (hm hij.le)
      by_contra! hlt
      apply hc
      refine ⟨by omega,fun t ht => (hm ?_).trans_lt hlt⟩
      change i.val+1≤t.val
      exact ht
    have hx : posn h i = posn h j+1 := by
      simp only [posn,he]
      change h i+(n-(i.val+1))=h i+(n-(i.val+1+1))+1
      omega
    apply Matrix.det_zero_of_column_eq hij.ne
    intro r
    simp only [altered,if_pos rfl,if_neg hij.ne.symm,one_mul,mat,hx]
    exact kernel_succ _ _
  · have he : h i=0 := by
      by_contra! hne
      apply hc
      refine ⟨by omega,fun j ht => False.elim ?_⟩
      have := j.isLt
      change i.val < j.val at ht
      omega
    have hx : posn h i=0 := by simp [posn,he,Fin.rev];omega
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro r
    change (if i=i then (posn h i:ℚ)-r.rev.val else 1)*kernel (posn h i) r.rev.val=0
    rw [if_pos rfl,hx,kernel]
    split <;> rename_i hz
    · have hr : r.rev.val=0 := by omega
      rw [hr];norm_num
    · simp

lemma dec_anti {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) {i : Fin n} (hc : corner h i) :
    Antitone (decRow h i) := by
  intro a b hab
  by_cases ha : a=i
  · subst a
    by_cases hb : b=i
    · subst b;rfl
    · have := hc.2 b (lt_of_le_of_ne hab (Ne.symm hb))
      simp [decRow,hb];omega
  · by_cases hb : b=i
    · subst b; have := hm hab; simp [decRow,ha];omega
    · simpa [decRow,ha,hb] using hm hab

lemma dec_sum {n : ℕ} {h : Fin n → ℕ} {i : Fin n} (hc : corner h i) :
    (∑ j, decRow h i j)+1 = ∑ j, h j := by
  classical
  rw [← Finset.sum_erase_add univ (decRow h i) (Finset.mem_univ i),
    ← Finset.sum_erase_add univ h (Finset.mem_univ i)]
  have he : (∑ j ∈ univ.erase i, decRow h i j)=∑ j ∈ univ.erase i, h j := by
    exact sum_congr rfl (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
  rw [he]; simp [decRow]; have := hc.1; omega

lemma det_empty (n : ℕ) : (mat (fun _ : Fin n => 0)).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [mat,posn,kernel]
  · intro i j hij
    change kernel (0+j.rev.val) i.rev.val=0
    change i < j at hij
    have ht : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
    rw [zero_add,kernel,if_neg (not_le.mpr ht)]

lemma count_paths {n k : ℕ} {h : Fin n → ℕ} (hm : Antitone h) (hb : ∀ i, h i≤w) (hs : ∑ i, h i=k) :
    (Nat.card (Paths (w:=w) k h):ℚ)=k.factorial*(mat h).det := by
  classical
  induction k generalizing h with
  | zero =>
    have h0 : h=fun _ => 0 := funext fun i => Finset.sum_eq_zero_iff.mp hs i (mem_univ i)
    subst h
    have hc : Nat.card (Paths (w:=w) 0 (fun _ : Fin n => 0))=1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨inferInstance,⟨⟨Fin.elim0,?_,fun i => i.elim0⟩⟩⟩
      ext x
      simp [cells]
    rw [hc,det_empty];norm_num
  | succ k ih =>
    have he := Nat.card_congr (recurrenceEquiv (k:=k) hb)
    rw [Nat.card_sigma] at he
    rw [he,Nat.cast_sum]
    calc
      _ = ∑ i : {i // corner h i}, (k.factorial:ℚ)*(mat (decRow h i.val)).det := by
        apply sum_congr rfl
        intro i hi
        apply ih (dec_anti hm i.property)
        · intro j
          by_cases he : j=i.val <;> simp [decRow,he,hb]
          exact (hb _).trans (Nat.le_succ _)
        · have := dec_sum i.property;omega
      _ = k.factorial * ∑ i : Fin n, (altered h i).det := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [← det_good h _ (Subtype.property _)]
        have hh := Fintype.sum_subtype_add_sum_subtype (corner h) (fun i => (altered h i).det)
        simpa only [show (∑ i : {i // ¬corner h i}, (altered h i.val).det)=0 from
          Finset.sum_eq_zero (fun i _ => det_bad h hm i.val i.property),add_zero] using hh
      _ = _ := by
        rw [det_rec,← Nat.cast_sum,hs,Nat.factorial_succ];push_cast;ring

lemma kernel_fac (x y : ℕ) (hy : y≤x) : (x.factorial:ℚ)*kernel x y = (x.descFactorial y:ℚ) := by
  rw [kernel,if_pos hy]
  have hf := Nat.factorial_mul_descFactorial hy
  have hh : ((x-y).factorial:ℚ) * (x.descFactorial y:ℚ) = x.factorial := by exact_mod_cast hf
  field_simp
  linarith


structure SS {n : ℕ} (h : Fin n → ℕ) where
  val : Fin n → ℕ → ℕ
  bound : ∀ i j, val i j≤n
  inside : ∀ i j, val i j < n ↔ j < h i
  row : ∀ i, Monotone (val i)
  col : ∀ i l, i < l → ∀ j, j < h l → val i j < val l j

lemma SS_ext {n : ℕ} {h : Fin n → ℕ} {a b : SS h} (hh : a.val=b.val) : a=b := by
  cases a;cases b;cases hh;rfl

def oldlim {n : ℕ} {h : Fin (n+1) → ℕ} (t : SS h) (i : Fin (n+1)) : ℕ :=
  Nat.find (p:=fun j => n≤t.val i j) (show ∃ j, n≤t.val i j from
    ⟨h i,by have hh := (t.inside i (h i)).not.mpr (lt_irrefl _);omega⟩)

lemma old_iff {n : ℕ} {h : Fin (n+1) → ℕ} (t : SS h) (i : Fin (n+1)) (j : ℕ) :
    j < oldlim t i ↔ t.val i j < n := by
  constructor
  · intro hj;exact lt_of_not_ge (Nat.find_min (p:=fun j => n≤t.val i j) _ hj)
  · intro ht
    by_contra! hle
    exact ht.not_ge ((Nat.find_spec (show ∃ j, n≤t.val i j from
      ⟨h i,by have hh := (t.inside i (h i)).not.mpr (lt_irrefl _);omega⟩)).trans (t.row i hle))

abbrev Strip {n : ℕ} (h : Fin (n+1) → ℕ) := (i : Fin n) → ↥(Finset.Icc (h i.succ) (h i.castSucc))

lemma old_strip {n : ℕ} {h : Fin (n+1) → ℕ} (t : SS h) (i : Fin n) :
    oldlim t i.castSucc ∈ Icc (h i.succ) (h i.castSucc) := by
  rw [mem_Icc]
  constructor
  · by_contra! ht
    have hh := t.col i.castSucc i.succ (Fin.castSucc_lt_succ (i:=i)) _ ht
    have hl := (t.inside i.succ _).mpr ht
    have hh' := (old_iff t i.castSucc (oldlim t i.castSucc)).not.mp (lt_irrefl _)
    omega
  · by_contra! ht
    have hh := (old_iff _ _ _).mp ht
    have hx := (t.inside i.castSucc (h i.castSucc)).not.mpr (lt_irrefl _)
    omega

def stripped {n : ℕ} {h : Fin (n+1) → ℕ} (t : SS h) : Strip h :=
  fun i => ⟨_,old_strip t i⟩

def shrinkSS {n : ℕ} {h : Fin (n+1) → ℕ} (t : SS h) : SS (fun i => (stripped t i).val) where
  val i j := min n (t.val i.castSucc j)
  bound _ _ := min_le_left .. 
  inside i j := by change min n (t.val i.castSucc j) < n ↔ j < oldlim t i.castSucc; rw [old_iff];simp
  row i := monotone_const.min (t.row i.castSucc)
  col i l hil j hj := by
    have hlt := (old_iff t l.castSucc j).mp hj
    have hm := t.col i.castSucc l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hil) j ((t.inside ..).mp (show t.val l.castSucc j < n+1 by omega))
    simpa [min_eq_right hlt.le,min_eq_right (hm.trans hlt).le] using hm

def extRow {n : ℕ} {h : Fin (n+1) → ℕ} {g : Strip h} (t : SS (fun i => (g i).val))
    (i : Fin (n+1)) : ℕ → ℕ := Fin.lastCases (fun _ => n) t.val i

lemma ext_le {n : ℕ} {h : Fin (n+1) → ℕ} {g : Strip h} (t : SS (fun i => (g i).val))
    (i : Fin (n+1)) (j : ℕ) : extRow t i j≤n := by
  induction i using Fin.lastCases <;> simp [extRow,t.bound]
lemma ext_mono {n : ℕ} {h : Fin (n+1) → ℕ} {g : Strip h} (t : SS (fun i => (g i).val))
    (i : Fin (n+1)) : Monotone (extRow t i) := by
  induction i using Fin.lastCases <;> simpa [extRow] using (by first | exact monotone_const | exact t.row _ : Monotone _)

def expandSS {n : ℕ} {h : Fin (n+1) → ℕ} (hm : Antitone h) (g : Strip h)
    (t : SS (fun i => (g i).val)) : SS h where
  val i j := if j < h i then extRow t i j else n+1
  bound i j := by split <;> first | exact (ext_le ..).trans (Nat.le_succ _) | rfl
  inside i j := by split <;> rename_i hh <;> simp [hh,ext_le]
  row i a b hab := by
    dsimp only
    split_ifs with ha hb hb <;> first | exact ext_mono t i hab | exact (ext_le ..).trans (Nat.le_succ _) | omega
  col i l hil j hj := by
    rw [if_pos hj,if_pos (hj.trans_le (hm hil.le))]
    induction i using Fin.lastCases with
    | last => exact False.elim ((Fin.le_last l).not_gt hil)
    | cast i =>
      have hle : i.succ≤l := hil
      have hg : j < (g i).val := (hj.trans_le (hm hle)).trans_le (mem_Icc.mp (g i).property).1
      have hs := (t.inside _ _).mpr hg
      induction l using Fin.lastCases with
      | last => simpa [extRow] using hs
      | cast l =>
        by_cases hv : j < (g l).val
        · simpa [extRow] using t.col i l (Fin.castSucc_lt_castSucc_iff.mp hil) j hv
        · have hh := (t.inside l j).not.mpr hv
          simp [extRow]
          omega

lemma old_expand {n : ℕ} {h : Fin (n+1) → ℕ} (hm : Antitone h) (g : Strip h)
    (t : SS (fun i => (g i).val)) (i : Fin n) : oldlim (expandSS hm g t) i.castSucc=(g i).val := by
  apply eq_of_forall_lt_iff
  intro j
  rw [old_iff]
  by_cases hx : j < h i.castSucc
  · simp [expandSS,hx,extRow,t.inside]
  · have hn : ¬j < (g i).val := fun hh => hx (hh.trans_le (mem_Icc.mp (g i).property).2)
    simp [expandSS,hx,hn]

lemma ss_heq {n : ℕ} {h g : Fin n → ℕ} {t : SS h} {u : SS g} (he : h=g) (hv : t.val=u.val) : HEq t u := by
  subst g;exact heq_of_eq (SS_ext hv)

lemma row_lower {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) (t : SS h) (i : Fin n) (j : ℕ) (hj : j < h i) :
    i.val≤t.val i j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hh := t.col i.castSucc i.succ (Fin.castSucc_lt_succ (i:=i)) j hj
      exact (Nat.succ_le_succ (ih (hj.trans_le (hm (Fin.castSucc_lt_succ (i:=i)).le)))).trans hh

noncomputable def stripEquiv {n : ℕ} {h : Fin (n+1) → ℕ} (hm : Antitone h) :
    SS h ≃ ((g : Strip h) × SS (fun i => (g i).val)) where
  toFun t := ⟨stripped t,shrinkSS t⟩
  invFun p := expandSS hm p.1 p.2
  left_inv t := by
    apply SS_ext
    funext i j
    by_cases hj : j < h i
    · simp only [expandSS,if_pos hj]
      induction i using Fin.lastCases with
      | last =>
        have h1 := row_lower hm t (Fin.last n) j hj
        have h2 := (t.inside ..).mpr hj
        simp only [extRow,Fin.lastCases_last]
        simpa using le_antisymm h1 (Nat.le_of_lt_succ h2)
      | cast i =>
        simp only [extRow,Fin.lastCases_castSucc,shrinkSS]
        exact min_eq_right (Nat.le_of_lt_succ ((t.inside ..).mpr hj))
    · have := (t.inside i j).not.mpr hj
      simp only [expandSS,if_neg hj]
      have := t.bound i j; omega
  right_inv := by
    rintro ⟨g,t⟩
    have he : stripped (expandSS hm g t)=g := funext fun i => Subtype.ext (old_expand hm g t i)
    apply Sigma.ext he
    apply ss_heq (congrArg (fun (z : Strip h) i => (z i).val) he)
    funext i j
    change min n (if j < h i.castSucc then extRow t i.castSucc j else n+1)=t.val i j
    by_cases hj : j < h i.castSucc
    · simp [hj,extRow,min_eq_right (t.bound i j)]
    · have hh := (t.inside i j).not.mpr (fun hx => hj (hx.trans_le (mem_Icc.mp (g i).property).2))
      simp [hj];have := t.bound i j;omega

def pas {n : ℕ} (h : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => ((posn h i).choose j.rev.val:ℕ)

lemma hockey (a b d k : ℕ) (hab : a≤b) :
    (∑ i ∈ Icc a b, (((i+d).choose k):ℚ)) =
      (((b+d+1).choose (k+1)):ℚ)-(((a+d).choose (k+1)):ℚ) := by
  induction b,hab using Nat.le_induction with
  | base => simp [Nat.choose_succ_succ]
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih,show b+1+d=b+d+1 by omega,Nat.choose_succ_succ (b+d+1) k]
    push_cast;ring

lemma diff_det {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hc : ∀ i, A i (Fin.last n)=1) :
    (Matrix.of fun i j : Fin n => A i.castSucc j.castSucc-A i.succ j.castSucc).det = A.det := by
  let L : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := fun i j =>
    (if i=j then 1 else 0)-(if j.val=i.val+1 then 1 else 0)
  have hd : L.det=1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [L]
    · intro i j hj
      change j < i at hj
      have hne : j.val≠i.val+1 := by change j.val < i.val at hj;omega
      simp [L,hj.ne.symm,hne]
  have hrow (i : Fin n) (j : Fin (n+1)) : (L*A) i.castSucc j=A i.castSucc j-A i.succ j := by
    rw [Matrix.mul_apply]
    simp only [L,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Fin.val_castSucc]
    have he (x : Fin (n+1)) : x.val=i.val+1 ↔ x=i.succ := (Fin.ext_iff (a:=x) (b:=i.succ)).symm
    simp [he]
  have hlast (j : Fin (n+1)) : (L*A) (Fin.last n) j=A (Fin.last n) j := by
    rw [Matrix.mul_apply]
    simp only [L,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
    have he (x : Fin (n+1)) : x.val≠n+1 := Nat.ne_of_lt x.isLt
    simp [he]
  have htop (i : Fin n) : (L*A) i.castSucc (Fin.last n)=0 := by rw [hrow,hc,hc,sub_self]
  have he := Matrix.det_succ_column (L*A) (Fin.last n)
  rw [Fin.sum_univ_castSucc] at he
  simp only [htop,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,hlast,hc,mul_one,
    pow_add,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,Fin.succAbove_last] at he
  have hsub : (L*A).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      Matrix.of fun i j : Fin n => A i.castSucc j.castSucc-A i.succ j.castSucc := by
    ext i j
    simpa [Matrix.submatrix] using hrow i j.castSucc
  simp only [Fin.succAbove_last] at hsub
  rw [hsub,Matrix.det_mul,hd,one_mul] at he
  exact he.symm

lemma pas_rec {n : ℕ} {h : Fin (n+1) → ℕ} (hm : Antitone h) :
    (∑ g : Strip h, (pas (fun i => (g i).val)).det)=(pas h).det := by
  classical
  let v (i : Fin n) (z : ↥(Icc (h i.succ) (h i.castSucc))) (j : Fin n) : ℚ :=
    ((z.val+i.rev.val).choose j.rev.val:ℕ)
  have hv (i j : Fin n) :
      (∑ z : ↥(Icc (h i.succ) (h i.castSucc)), v i z j) =
        pas h i.castSucc j.castSucc-pas h i.succ j.castSucc := by
    dsimp only [v]
    rw [Finset.sum_coe_sort (f:=fun z : ℕ => (((z+i.rev.val).choose j.rev.val):ℚ))]
    have hv₁ : i.castSucc.rev.val=i.rev.val+1 := by simp [Fin.rev] <;> omega
    have hv₂ : i.succ.rev.val=i.rev.val := by simp [Fin.rev] <;> omega
    have hv₃ : j.castSucc.rev.val=j.rev.val+1 := by simp [Fin.rev] <;> omega
    simpa only [v,pas,posn,hv₁,hv₂,hv₃,← Nat.add_assoc] using
      hockey (h i.succ) (h i.castSucc) i.rev.val j.rev.val (hm Fin.castSucc_lt_succ.le)
  have he := (Matrix.detRowAlternating (n:=Fin n) (R:=ℚ)).toMultilinearMap.map_sum v
  have hmat : (fun i => ∑ z, v i z) =
      Matrix.of (fun (i j : Fin n) => pas h i.castSucc j.castSucc-pas h i.succ j.castSucc) := by
    funext i j;simpa only [Finset.sum_apply,Matrix.of_apply] using hv i j
  change (Matrix.of (fun i => ∑ z, v i z)).det = _ at he
  rw [hmat] at he
  exact he.symm.trans (diff_det (pas h) (by simp [pas,Fin.rev]))

lemma strip_anti {n : ℕ} {h : Fin (n+1) → ℕ} (hm : Antitone h) (g : Strip h) :
    Antitone (fun i => (g i).val) := by
  intro i j hij
  rcases hij.lt_or_eq with hh|rfl
  · exact (mem_Icc.mp (g j).property).2 |>.trans ((hm (show i.succ≤j.castSucc from hh)).trans (mem_Icc.mp (g i).property).1)
  · rfl

lemma ss_finite {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) : Finite (SS h) := by
  induction n with
  | zero =>
    haveI : Subsingleton (SS h) := ⟨fun a b => SS_ext (funext fun i => i.elim0)⟩
    infer_instance
  | succ n ih =>
    haveI (g : Strip h) : Finite (SS (fun i => (g i).val)) := ih (strip_anti hm g)
    exact Finite.of_injective _ (stripEquiv hm).injective

lemma ss_number {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) : (Nat.card (SS h):ℚ)=(pas h).det := by
  classical
  induction n with
  | zero =>
    have hc : Nat.card (SS h)=1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => SS_ext (funext fun i => i.elim0)⟩,⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩⟩
    simp only [hc,Nat.cast_one,Matrix.det_isEmpty]
  | succ n ih =>
    haveI (g : Strip h) : Finite (SS (fun i => (g i).val)) := ss_finite (strip_anti hm g)
    rw [Nat.card_congr (stripEquiv hm),Nat.card_sigma,Nat.cast_sum,← pas_rec hm]
    exact sum_congr rfl fun g _ => ih (strip_anti hm g)

def height (D : YoungDiagram) (m : ℕ) (i : Fin m) : ℕ := D.rowLen i.val
lemma height_anti (D : YoungDiagram) (m : ℕ) : Antitone (height D m) :=
  fun _ _ hh => D.rowLen_anti _ _ hh

lemma bound_rect {D : YoungDiagram} {m n : ℕ} (hd : D.cells⊆rectangle m n) {i j : ℕ}
    (h : (i,j)∈D) : i < m ∧ j < n := by
  simpa [rectangle] using hd h

lemma height_bound {D : YoungDiagram} {m n : ℕ} (hd : D.cells⊆rectangle m n) (i : Fin m) :
    height D m i≤n := by
  by_contra! hh
  have h := bound_rect hd (YoungDiagram.mem_iff_lt_rowLen.mpr hh)
  exact lt_irrefl _ h.2

lemma rev_rect {D : YoungDiagram} {m n : ℕ} (hd : D.cells⊆rectangle m n) :
    D.transpose.cells⊆rectangle n m := by
  rintro ⟨i,j⟩ hij
  have h := bound_rect hd (YoungDiagram.mem_transpose.mp hij)
  simpa [rectangle] using And.intro h.2 h.1

def ssOfOrig {D : YoungDiagram} {m : ℕ} (t : BoundedTableau D m) : SS (height D m) where
  val i j := if j < D.rowLen i.val then t.val i.val j else m
  bound i j := by split <;> rename_i hh;exact (t.property _ (YoungDiagram.mem_iff_lt_rowLen.mpr hh)).le;rfl
  inside i j := by
    change (if j < D.rowLen i.val then _ else _) < m ↔ j < D.rowLen i.val
    split <;> rename_i hh
    · exact iff_of_true (t.property _ (YoungDiagram.mem_iff_lt_rowLen.mpr hh)) hh
    · simp [hh]
  row i a b hab := by
    dsimp only
    by_cases hb : b < D.rowLen i.val
    · simp only [if_pos hb,if_pos (hab.trans_lt hb)]
      rcases hab.lt_or_eq with hh|rfl
      · exact t.val.row_weak hh (YoungDiagram.mem_iff_lt_rowLen.mpr hb)
      · rfl
    · rw [if_neg hb]
      split <;> rename_i ha
      · exact (t.property _ (YoungDiagram.mem_iff_lt_rowLen.mpr ha)).le
      · rfl
  col i l hil j hj := by
    change j < D.rowLen l.val at hj
    rw [if_pos hj,if_pos (hj.trans_le (D.rowLen_anti _ _ hil.le))]
    exact t.val.col_strict hil (YoungDiagram.mem_iff_lt_rowLen.mpr hj)

def originalSS {D : YoungDiagram} {m n : ℕ} (hd : D.cells⊆rectangle m n)
    (t : SS (height D m)) : BoundedTableau D m := by
  let f (i j : ℕ) := if hi : i < m then if j < D.rowLen i then t.val ⟨i,hi⟩ j else 0 else 0
  have hmem (i j : ℕ) (hh : (i,j)∈D) : f i j=t.val ⟨i,(bound_rect hd hh).1⟩ j := by
    simp [f,(bound_rect hd hh).1,YoungDiagram.mem_iff_lt_rowLen.mp hh]
  refine ⟨⟨f,?_,?_,?_⟩,?_⟩
  · intro i a b hab hb
    have ha := YoungDiagram.mem_iff_lt_rowLen.mpr (hab.trans (YoungDiagram.mem_iff_lt_rowLen.mp hb))
    rw [hmem _ _ ha,hmem _ _ hb]
    exact t.row _ hab.le
  · intro a b j hab hb
    have ha := YoungDiagram.mem_iff_lt_colLen.mpr (hab.trans (YoungDiagram.mem_iff_lt_colLen.mp hb))
    rw [hmem _ _ ha,hmem _ _ hb]
    exact t.col _ _ hab j (YoungDiagram.mem_iff_lt_rowLen.mp hb)
  · intro i j hh;simp [f,mt YoungDiagram.mem_iff_lt_rowLen.mpr hh]
  · rintro ⟨i,j⟩ hij
    change f i j < m
    rw [hmem _ _ hij]
    exact (t.inside ..).mpr (YoungDiagram.mem_iff_lt_rowLen.mp hij)

noncomputable def origEquiv {D : YoungDiagram} {m n : ℕ} (hd : D.cells⊆rectangle m n) :
    BoundedTableau D m ≃ SS (height D m) where
  toFun := ssOfOrig
  invFun := originalSS hd
  left_inv t := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases hh : (i,j)∈D
    · simp [← SemistandardYoungTableau.to_fun_eq_coe,originalSS,ssOfOrig,(bound_rect hd hh).1,YoungDiagram.mem_iff_lt_rowLen.mp hh]
    · rw [SemistandardYoungTableau.zeros (originalSS hd (ssOfOrig t)).val hh,t.val.zeros hh]
  right_inv t := by
    apply SS_ext
    funext i j
    by_cases hh : j < D.rowLen i.val
    · simp [← SemistandardYoungTableau.to_fun_eq_coe,originalSS,ssOfOrig,hh,i.isLt]
    · have ht := (t.inside i j).not.mpr hh
      have hb := t.bound i j
      simp [ssOfOrig,hh];omega

abbrev Ordered (α : Type*) [PartialOrder α] (k : ℕ) := {e : α ≃ Fin k // StrictMono e}
abbrev CBox {n w : ℕ} (h : Fin n → ℕ) := ↥(cells (w:=w) h)

noncomputable def pathBox {n w k : ℕ} {h : Fin n → ℕ} (p : Paths (w:=w) k h) :
    Fin k ≃ CBox (w:=w) h :=
  Equiv.ofBijective (fun i => ⟨p.val i,p.property.1 ▸ Set.mem_range_self _⟩)
    ⟨fun _ _ he => path_inj p.property (congrArg Subtype.val he),
      fun x => by
        obtain ⟨i,hi⟩ := (Set.ext_iff.mp p.property.1 x.val).mpr x.property
        exact ⟨i,Subtype.ext hi⟩⟩

lemma pathBox_mono {n w k : ℕ} {h : Fin n → ℕ} (p : Paths (w:=w) k h) : StrictMono (pathBox p).symm := by
  intro x y hxy
  refine lt_of_le_of_ne ?_ ((pathBox p).symm.injective.ne hxy.ne)
  by_contra! hh
  apply p.property.2 _ _ hh
  change (pathBox p ((pathBox p).symm x)).val≤(pathBox p ((pathBox p).symm y)).val
  simpa using hxy.le

noncomputable def orderedEquiv {n w k : ℕ} (h : Fin n → ℕ) :
    Ordered (CBox (w:=w) h) k ≃ Paths (w:=w) k h where
  toFun t := ⟨fun i => (t.val.symm i).val,by
    refine ⟨?_,?_⟩
    · ext x
      exact ⟨fun ⟨i,he⟩ => he ▸ (t.val.symm i).property,fun hx => ⟨t.val ⟨x,hx⟩,by simp⟩⟩
    · intro i j hij hle
      have hh := t.property.monotone (show t.val.symm j≤t.val.symm i from hle)
      exact hij.not_ge (by simpa using hh)⟩
  invFun p := ⟨(pathBox p).symm,pathBox_mono p⟩
  left_inv t := by
    apply Subtype.ext
    apply Equiv.symm_bijective.injective
    apply Equiv.ext;intro i;apply Subtype.ext;rfl
  right_inv p := by apply Subtype.ext;rfl

def stdOrd {F : Finset (ℕ × ℕ)} (hc : ∀ a b : ↥F, a.val≤b.val → (a.val.1,b.val.2)∈F) :
    StandardTableau F ≃ Ordered (↥F) F.card where
  toFun t := ⟨t.val,by
    intro a b h
    let u : ↥F := ⟨(a.val.1,b.val.2),hc a b h.le⟩
    have h1 := h.le.1
    have h2 := h.le.2
    have ha : t.val a≤t.val u := by
      rcases h2.lt_or_eq with he|he
      · exact (t.property.1 a u rfl he).le
      · have hh : a=u := Subtype.ext (Prod.ext rfl he);rw [hh]
    have hb : t.val u≤t.val b := by
      rcases h1.lt_or_eq with he|he
      · exact (t.property.2 u b rfl he).le
      · have hh : u=b := Subtype.ext (Prod.ext he rfl);rw [hh]
    exact lt_of_le_of_ne (ha.trans hb) (t.val.injective.ne h.ne)⟩
  invFun t := ⟨t.val,fun a b hh he => t.property (show a.val < b.val from Prod.lt_of_le_of_lt hh.le he),
    fun a b hh he => t.property (show a.val < b.val from Prod.lt_of_lt_of_le he hh.le)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ordCongr {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃ β)
    (hh : ∀ x y, x < y ↔ e x < e y) (k : ℕ) : Ordered α k ≃ Ordered β k where
  toFun t := ⟨e.symm.trans t.val,fun {x y} h => t.property ((hh _ _).mpr (by simpa using h))⟩
  invFun t := ⟨e.trans t.val,fun {x y} h => t.property ((hh _ _).mp h)⟩
  left_inv t := by apply Subtype.ext;ext i : 1;simp
  right_inv t := by apply Subtype.ext;ext i : 1;simp

def ordFlip {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃ β)
    (hh : ∀ x y, x < y ↔ e y < e x) (k : ℕ) : Ordered α k ≃ Ordered β k where
  toFun t := ⟨(e.symm.trans t.val).trans Fin.revPerm,fun {x y} h => Fin.rev_lt_rev.mpr (t.property ((hh _ _).mpr (by simpa using h)))⟩
  invFun t := ⟨(e.trans t.val).trans Fin.revPerm,fun {x y} h => Fin.rev_lt_rev.mpr (t.property ((hh _ _).mp h))⟩
  left_inv t := by apply Subtype.ext;apply Equiv.ext;intro x;change ((t.val (e.symm (e x))).rev).rev= _;simp only [e.symm_apply_apply,Fin.rev_rev]
  right_inv t := by apply Subtype.ext;apply Equiv.ext;intro x;change ((t.val (e (e.symm x))).rev).rev= _;simp only [e.apply_symm_apply,Fin.rev_rev]

def boxSigma {n w : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤w) :
    CBox (w:=w) h ≃ ((i : Fin n) × Fin (h i)) where
  toFun x := ⟨x.val.1,⟨x.val.2.val,x.property⟩⟩
  invFun x := ⟨(x.1,⟨x.2.val,x.2.isLt.trans_le (hb _)⟩),x.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def corners {F : Finset (ℕ × ℕ)} (lo : ∀ a b : ↥F, a.val≤b.val → (a.val.1,b.val.2)∈F) :=
  stdOrd lo

lemma std_count {m n : ℕ} {F : Finset (ℕ × ℕ)} {h : Fin m → ℕ} (hm : Antitone h) (hb : ∀ i, h i≤n)
    (lo : ∀ a b : ↥F, a.val≤b.val → (a.val.1,b.val.2)∈F)
    (e : CBox (w:=n) h ≃ F)
    (he : (∀ x y, x < y ↔ e x < e y) ∨ (∀ x y, x < y ↔ e y < e x)) :
    (Nat.card (StandardTableau F):ℚ)=F.card.factorial*(mat h).det := by
  classical
  have hs : ∑ i, h i=F.card := by
    have hh := Nat.card_congr ((boxSigma hb).symm.trans e)
    simpa [Nat.card_sigma] using hh
  have path := count_paths hm hb hs
  have hc : Nat.card (StandardTableau F)=Nat.card (Paths (w:=n) F.card h) := by
    rcases he with h1|h1
    · exact Nat.card_congr (((stdOrd lo).trans (ordCongr e h1 _).symm).trans (orderedEquiv h))
    · exact Nat.card_congr (((stdOrd lo).trans (ordFlip e h1 _).symm).trans (orderedEquiv h))
  rwa [hc]

def gridPoint {m n : ℕ} (x : Fin m × Fin n) : ℕ × ℕ := (x.1.val,x.2.val)
def reversePoint {m n : ℕ} (x : Fin m × Fin n) : Fin m × Fin n := (x.1.rev,x.2.rev)

lemma grid_lt {m n : ℕ} (x y : Fin m × Fin n) : gridPoint x < gridPoint y ↔ x < y := by
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
  rfl

lemma rev_lt {m n : ℕ} (x y : Fin m × Fin n) : reversePoint x < reversePoint y ↔ y < x := by
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
  simp only [reversePoint,Prod.le_def,Fin.rev_le_rev]

def namedBox {m n : ℕ} (F : Finset (ℕ × ℕ)) := {x : Fin m × Fin n // gridPoint x∈F}

def gridName {m n : ℕ} {F : Finset (ℕ × ℕ)} (hb : F⊆rectangle m n) :
    namedBox (m:=m) (n:=n) F ≃ F where
  toFun x := ⟨gridPoint x.val,x.property⟩
  invFun x := by
    have hx : x.val.1 < m ∧ x.val.2 < n := by simpa [rectangle] using hb x.property
    exact ⟨(⟨x.val.1,hx.1⟩,⟨x.val.2,hx.2⟩),x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def directBox {m n : ℕ} {F : Finset (ℕ × ℕ)} {h : Fin m → ℕ} (hb : F⊆rectangle m n)
    (hf : ∀ x : Fin m × Fin n, gridPoint x∈F ↔ x.2.val < h x.1) : CBox (w:=n) h ≃ F :=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun x => (hf x).symm)).trans (gridName hb)

lemma direct_order {m n : ℕ} {F : Finset (ℕ × ℕ)} {h : Fin m → ℕ} (hb : F⊆rectangle m n)
    (hf : ∀ x : Fin m × Fin n, gridPoint x∈F ↔ x.2.val < h x.1) (x y : CBox (w:=n) h) :
    x < y ↔ directBox hb hf x < directBox hb hf y := (grid_lt _ _).symm

def compHeight {m : ℕ} (h : Fin m → ℕ) (n : ℕ) (i : Fin m) : ℕ := n-h i.rev
lemma comp_anti {m : ℕ} {h : Fin m → ℕ} (hm : Antitone h) (n : ℕ) : Antitone (compHeight h n) :=
  fun _ _ hij => Nat.sub_le_sub_left (hm (Fin.rev_le_rev.mpr hij)) n

def revBox {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n) :
    CBox (w:=n) (compHeight (height D m) n) ≃ ↥(rectangle m n \ D.cells) :=
  (Equiv.subtypeEquiv (q:=fun z => gridPoint z∈rectangle m n \ D.cells) (Equiv.prodCongr Fin.revPerm Fin.revPerm) (fun x => by
    change x.2.val < n-height D m x.1.rev ↔ gridPoint (reversePoint x)∈rectangle m n \ D.cells
    have hh := height_bound hd x.1.rev
    simp only [Finset.mem_sdiff,rectangle,mem_product,mem_range,gridPoint,reversePoint,YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen,Fin.is_lt,true_and,height] at *
    have hrc : (x.1.rev.val,x.2.rev.val) ∈ (range m).product (range n) := Finset.mem_product.mpr ⟨mem_range.mpr x.1.rev.isLt,mem_range.mpr x.2.rev.isLt⟩
    rw [and_iff_right hrc]
    change _ ↔ ¬ n-(x.2.val+1) < D.rowLen x.1.rev.val
    have := x.2.isLt
    omega)).trans (gridName Finset.sdiff_subset)

lemma reversed_order {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n)
    (x y : CBox (w:=n) (compHeight (height D m) n)) : x < y ↔ revBox hd y < revBox hd x :=
  (rev_lt y.val x.val).symm.trans (grid_lt _ _).symm

lemma straight_std {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n) :
    (Nat.card (StandardTableau D.cells):ℚ)=D.cells.card.factorial*(mat (height D m)).det := by
  have hf (x : Fin m × Fin n) : gridPoint x∈D.cells ↔ x.2.val < height D m x.1 := YoungDiagram.mem_iff_lt_rowLen
  apply std_count (height_anti ..) (height_bound hd) _ (directBox hd hf) (Or.inl (direct_order hd hf))
  intro a b hab
  exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp b.property).trans_le (D.rowLen_anti _ _ hab.1))

lemma rect_std (m n : ℕ) :
    (Nat.card (StandardTableau (rectangle m n)):ℚ)=(rectangle m n).card.factorial*(mat (fun _ : Fin m => n)).det := by
  have hf (x : Fin m × Fin n) : gridPoint x∈rectangle m n ↔ x.2.val < n := by simp [gridPoint,rectangle]
  apply std_count (fun _ _ _ => le_rfl) (fun _ => le_rfl) _ (directBox (Subset.rfl) hf) (Or.inl (direct_order _ hf))
  intro a b hab
  exact mem_product.mpr ⟨(mem_product.mp a.property).1,(mem_product.mp b.property).2⟩

lemma skew_std {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n) :
    (Nat.card (StandardTableau (rectangle m n \ D.cells)):ℚ)=
    (rectangle m n \ D.cells).card.factorial*(mat (compHeight (height D m) n)).det := by
  apply std_count (comp_anti (height_anti ..) _) (fun _ => Nat.sub_le ..) _ (revBox hd) (Or.inr (reversed_order hd))
  intro a b hab
  have ha := mem_sdiff.mp a.property
  have hb := mem_sdiff.mp b.property
  refine mem_sdiff.mpr ⟨mem_product.mpr ⟨(mem_product.mp ha.1).1,(mem_product.mp hb.1).2⟩,fun hh => ha.2 ?_⟩
  exact YoungDiagram.mem_iff_lt_rowLen.mpr (hab.2.trans_lt (YoungDiagram.mem_iff_lt_rowLen.mp hh))

lemma id_det (n : ℕ) : (Matrix.vandermonde (fun i : Fin n => (i.val:ℚ))).det =
    ∏ k ∈ range n, (k.factorial:ℚ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial,Finset.prod_range_succ']
    norm_cast
    simp

def facR (n : ℕ) : ℚ := ∏ k ∈ range n, (k.factorial:ℚ)
def den {n : ℕ} (h : Fin n → ℕ) : ℚ := ∏ i, ((posn h i).factorial:ℚ)
def nodes {n : ℕ} (h : Fin n → ℕ) : Finset ℕ := univ.image (posn h)
def gap (a b : ℕ) : ℚ := if a < b then (b:ℚ)-a else 1
def betweenProd (s t : Finset ℕ) : ℚ := ∏ a ∈ s, ∏ b ∈ t, gap a b
def vand (s : Finset ℕ) : ℚ := betweenProd s s

lemma gap_pos (a b : ℕ) : 0 < gap a b := by unfold gap; split <;> first | exact sub_pos.mpr (by exact_mod_cast ‹a < b›) | norm_num
lemma bp_pos (s t : Finset ℕ) : 0 < betweenProd s t := by
  exact prod_pos (fun a _ => prod_pos (fun b _ => gap_pos a b))
lemma facR_pos (n : ℕ) : 0 < facR n := by unfold facR; positivity
lemma den_pos {n : ℕ} (h : Fin n → ℕ) : 0 < den h := by unfold den;positivity
lemma vand_pos (s : Finset ℕ) : 0 < vand s := bp_pos s s

lemma pos_anti {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) : StrictAnti (posn h) := by
  intro i j hij
  have h1 := hm hij.le
  have h2 : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
  unfold posn;omega

lemma vdet {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) :
    (Matrix.vandermonde fun i : Fin n => (posn h i.rev:ℚ)).det=vand (nodes h) := by
  let f := fun i : Fin n => posn h i.rev
  have hf : StrictMono f := (pos_anti hm).comp Fin.rev_strictAnti
  have hn : nodes h=univ.image f := by
    ext x;simp only [nodes,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨i.rev,by simpa [f] using hi⟩,fun ⟨i,hi⟩ => ⟨i.rev,hi⟩⟩
  rw [Matrix.det_vandermonde,hn]
  unfold vand betweenProd
  rw [prod_image (fun _ _ _ _ he => hf.injective he)]
  apply prod_congr rfl
  intro i hi
  rw [prod_image (fun _ _ _ _ he => hf.injective he)]
  change (∏ j ∈ Ioi i, ((f j:ℚ)-f i)) = ∏ j : Fin n, gap (f i) (f j)
  rw [show Ioi i = univ.filter (fun j : Fin n => i < j) from by ext;simp,prod_filter]
  simp [gap,hf.lt_iff_lt]

lemma scale_mat {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) :
    (mat h).det*den h=vand (nodes h) := by
  let A := (mat h).transpose.submatrix Fin.revPerm Fin.revPerm
  let f := fun i : Fin n => posn h i.rev
  have ha : A.det=(mat h).det := by simp [A]
  have he (i j : Fin n) : A i j=kernel (f i) j.val := by
    change kernel (f i) j.rev.rev.val= _; rw [Fin.rev_rev]
  have hk (x y : ℕ) : (x.factorial:ℚ)*kernel x y = (x.descFactorial y:ℚ) := by
    by_cases hh : y≤x
    · exact kernel_fac x y hh
    · simp [kernel,hh,Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hh)]
  have Hd := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (f i:ℚ)) (fun i : Fin n => descPochhammer ℚ i.val)
    (fun i => descPochhammer_natDegree ℚ i.val) (fun i => monic_descPochhammer ℚ i.val)
  have Hmat : Matrix.of (fun i j : Fin n => (((f i).factorial:ℚ)*A i j)) =
      Matrix.of (fun i j : Fin n => (descPochhammer ℚ j.val).eval (f i:ℚ)) := by
    ext i j
    simp only [Matrix.of_apply,he,descPochhammer_eval_eq_descFactorial,hk]
  rw [← Hmat,Matrix.det_mul_column,ha] at Hd
  have hd : (∏ i, ((f i).factorial:ℚ))=den h := Equiv.prod_comp Fin.revPerm (fun i : Fin n => ((posn h i).factorial:ℚ))
  rw [hd,vdet hm] at Hd
  linarith only [Hd,mul_comm (mat h).det (den h)]

lemma scale_pas {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) :
    (pas h).det*facR n=vand (nodes h) := by
  let A := (pas h).submatrix Fin.revPerm Fin.revPerm
  let f := fun i : Fin n => posn h i.rev
  have ha : A.det=(pas h).det := by simp [A]
  have he (i j : Fin n) : A i j=((f i).choose j.val:ℚ) := by
    change ((f i).choose j.rev.rev.val:ℚ)= _;rw [Fin.rev_rev]
  have Hd := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (f i:ℚ)) (fun i : Fin n => descPochhammer ℚ i.val)
    (fun i => descPochhammer_natDegree ℚ i.val) (fun i => monic_descPochhammer ℚ i.val)
  have Hmat : Matrix.of (fun i j : Fin n => ((j.val.factorial:ℚ)*A i j)) =
      Matrix.of (fun i j : Fin n => (descPochhammer ℚ j.val).eval (f i:ℚ)) := by
    ext i j
    simp only [Matrix.of_apply,he,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [← Hmat,Matrix.det_mul_row,ha,Fin.prod_univ_eq_prod_range (fun i => (i.factorial:ℚ))] at Hd
  change _=facR n*(pas h).det at Hd
  rw [vdet hm] at Hd
  linarith only [Hd,mul_comm (pas h).det (facR n)]

lemma rect_det (m n : ℕ) : (mat (fun _ : Fin m => n)).det * (∏ i ∈ range m, ((n+i).factorial:ℚ))=facR m := by
  have he := scale_mat (h:=fun _ : Fin m => n) (fun _ _ _ => le_rfl)
  have hd : den (fun _ : Fin m => n)=∏ i ∈ range m, ((n+i).factorial:ℚ) := by
    unfold den posn
    exact (Equiv.prod_comp Fin.revPerm (fun i : Fin m => ((n+i.val).factorial:ℚ)) ).trans (Fin.prod_univ_eq_prod_range (fun i : ℕ => ((n+i).factorial:ℚ)) m)
  rw [hd,← vdet (h:=fun _ : Fin m => n) (fun _ _ _ => le_rfl)] at he
  have hv : (fun i : Fin m => (posn (fun _ : Fin m => n) i.rev:ℚ)) = fun i => (i.val:ℚ)+n := by
    funext i
    simp only [posn,Fin.rev_rev,Nat.cast_add,add_comm]
  rw [hv,Matrix.det_vandermonde_add] at he
  exact he.trans (id_det m)

lemma bp_union_left {s t : Finset ℕ} (hd : Disjoint s t) (u : Finset ℕ) :
    betweenProd (s∪t) u=betweenProd s u*betweenProd t u := prod_union hd

lemma bp_union_right (u : Finset ℕ) {s t : Finset ℕ} (hd : Disjoint s t) :
    betweenProd u (s∪t)=betweenProd u s*betweenProd u t := by
  simp [betweenProd,prod_union hd,prod_mul_distrib]

lemma lower_gap (a : ℕ) : (∏ b ∈ range a, gap b a)=(a.factorial:ℚ) := by
  calc
    _ = ∏ b ∈ range a, ((a-1-b+1:ℕ):ℚ) := by
      apply prod_congr rfl
      intro b hb
      have h := mem_range.mp hb
      rw [gap,if_pos h,← Nat.cast_sub h.le]
      congr 1; omega
    _ = ∏ b ∈ range a, ((b+1:ℕ):ℚ) := prod_range_reflect (fun b => ((b+1:ℕ):ℚ)) a
    _ = _ := by exact_mod_cast (Nat.factorial_eq_prod_range_add_one a).symm

lemma gap_cols (a N : ℕ) (h : a < N) : (∏ b ∈ range N, gap b a)=(a.factorial:ℚ) := by
  rw [← lower_gap]
  symm
  apply prod_subset (range_mono h.le)
  intro b hb hne
  simp [gap,mt mem_range.mpr hne]

lemma gap_rows (a N : ℕ) (h : a < N) : (∏ b ∈ range N, gap a b)=((N-1-a).factorial:ℚ) := by
  let k := N-1-a
  have he : N=(a+1)+k := by dsimp [k];omega
  conv_lhs => rw [he,prod_range_add]
  have h1 : (∏ b ∈ range (a+1), gap a b)=1 := by
    apply prod_eq_one
    intro b hb;exact if_neg (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hb)))
  rw [h1,one_mul]
  calc
    _ = ∏ b ∈ range k, ((b+1:ℕ):ℚ) := by
      apply prod_congr rfl
      intro b hb
      rw [gap,if_pos (by omega)];push_cast;ring
    _ = _ := by exact_mod_cast (Nat.factorial_eq_prod_range_add_one k).symm

lemma vand_range (N : ℕ) : vand (range N)=facR N := by
  unfold vand betweenProd facR
  rw [Finset.prod_comm]
  exact prod_congr rfl fun a ha => gap_cols a N (mem_range.mp ha)

lemma complement_vand {s t : Finset ℕ} {N : ℕ} (hd : Disjoint s t) (he : s∪t=range N) :
    vand t*(∏ a ∈ s, ((a.factorial:ℚ)*((N-1-a).factorial:ℚ)))=vand s*facR N := by
  have hh (a) (ha : a∈s) : a < N := mem_range.mp (he ▸ mem_union_left t ha)
  have hD : (∏ a ∈ s, ((a.factorial:ℚ)*((N-1-a).factorial:ℚ))) =
      betweenProd (range N) s*betweenProd s (range N) := by
    unfold betweenProd
    rw [Finset.prod_comm (s:=range N) (t:=s),← prod_mul_distrib]
    apply prod_congr rfl
    intro a ha
    rw [gap_cols a N (hh _ ha),gap_rows a N (hh _ ha)]
  rw [hD,← vand_range,← he]
  unfold vand
  simp only [bp_union_left hd,bp_union_right _ hd]
  ring

lemma nodes_card {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) : (nodes h).card=n := by
  simp [nodes,card_image_of_injective _ (pos_anti hm).injective]

lemma nodes_lt {n m : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i ≤ m) {x : ℕ} (hx : x∈nodes h) : x < n+m := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have h1 := hb i
  have h2 := i.rev.isLt
  unfold posn;omega

lemma mirror_nodes {m n : ℕ} {h : Fin m → ℕ} (hb : ∀ i, h i≤n) (i : Fin m) :
    posn h i.rev+posn (compHeight h n) i+1=m+n := by
  have hh := hb i.rev
  have hi := i.isLt
  simp only [posn,compHeight,Fin.rev_rev]
  change h i.rev+i.val+(n-h i.rev+(m-(i.val+1)))+1=m+n
  omega

lemma mirror_den {m n : ℕ} {h : Fin m → ℕ} (hm : Antitone h) (hb : ∀ i, h i≤n) :
    (∏ a ∈ nodes (compHeight h n), (a.factorial:ℚ)*((m+n-1-a).factorial:ℚ)) =
      den (compHeight h n)*den h := by
  unfold nodes
  rw [Finset.prod_image (fun _ _ _ _ he => (pos_anti (comp_anti hm n)).injective he),prod_mul_distrib]
  congr 1
  calc
    _ = ∏ i : Fin m, ((posn h i.rev).factorial:ℚ) := by
      apply prod_congr rfl
      intro i hi
      have he := mirror_nodes hb i
      rw [show m+n-1-posn (compHeight h n) i=posn h i.rev by omega]
    _ = _ := Equiv.prod_comp Fin.revPerm (fun i : Fin m => ((posn h i).factorial:ℚ))

lemma node_partition {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n) :
    let s := nodes (compHeight (height D m) n)
    let t := nodes (height D.transpose n)
    Disjoint s t ∧ s∪t=range (m+n) := by
  dsimp only
  have dis : Disjoint (nodes (compHeight (height D m) n)) (nodes (height D.transpose n)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    change D.transpose.rowLen j.val+j.rev.val = n-D.rowLen i.rev.val+i.rev.val at he
    rw [YoungDiagram.rowLen_transpose] at he
    have hb : D.rowLen i.rev.val≤n := height_bound hd i.rev
    have hj := j.isLt
    change D.colLen j.val+(n-(j.val+1)) = _ at he
    have h1 := (YoungDiagram.mem_iff_lt_rowLen (μ:=D) (i:=i.rev.val) (j:=j.val)).symm.trans YoungDiagram.mem_iff_lt_colLen
    omega
  refine ⟨dis,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_range.mpr (nodes_lt (fun i => Nat.sub_le n ((height D m) i.rev)) hx)
    · rw [Nat.add_comm]
      exact mem_range.mpr (nodes_lt (height_bound (rev_rect hd)) hx)
  · rw [Finset.card_union_of_disjoint dis,nodes_card (comp_anti (height_anti ..) n),nodes_card (height_anti ..),card_range]

lemma wb {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n) :
    (Nat.card (BoundedTableau D m):ℚ)=(pas (height D m)).det := by
  rw [Nat.card_congr (origEquiv hd),ss_number (height_anti ..)]

lemma det_identity {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n) :
    (pas (height D m)).det*(pas (height D.transpose n)).det*(mat (fun _ : Fin m => n)).det =
    (mat (height D m)).det*(mat (compHeight (height D m) n)).det := by
  let h := height D m
  let c := compHeight h n
  let t := height D.transpose n
  let dr : ℚ := ∏ i ∈ range m, ((n+i).factorial:ℚ)
  have hm : Antitone h := height_anti D m
  have cm : Antitone c := comp_anti hm n
  have tm : Antitone t := height_anti _ _
  have ph : (pas h).det*facR m=(mat h).det*den h := (scale_pas hm).trans (scale_mat hm).symm
  have pd : 0<dr := by unfold dr;positivity
  have hr : (mat (fun _ : Fin m => n)).det*dr=facR m := rect_det m n
  have fac : facR (m+n)=facR n*dr := by
    rw [Nat.add_comm,facR,prod_range_add];rfl
  have hp := node_partition hd
  have hh : vand (nodes t)*(den c*den h)=vand (nodes c)*(facR n*dr) := by
    have hh := complement_vand hp.1 hp.2
    rw [mirror_den hm (height_bound hd),fac] at hh
    exact hh
  have ht : (pas t).det*den h=(mat c).det*dr := by
    apply mul_right_cancel₀ (mul_pos (den_pos c) (facR_pos n)).ne'
    calc
      _ = ((pas t).det*facR n)*(den c*den h) := by ring
      _ = ((mat c).det*den c)*(facR n*dr) := by rw [scale_pas tm,scale_mat cm];exact hh
      _ = _ := by ring
  change (pas h).det*(pas t).det*(mat (fun _ : Fin m => n)).det=(mat h).det*(mat c).det
  apply mul_right_cancel₀ (mul_pos (den_pos h) pd).ne'
  calc
    _ = ((pas h).det*((mat (fun _ : Fin m => n)).det*dr))*((pas t).det*den h) := by ring
    _ = ((mat h).det*den h)*((mat c).det*dr) := by rw [hr,ph,ht]
    _ = _ := by ring

lemma finite_bounded {m n : ℕ} {D : YoungDiagram} (hd : D.cells⊆rectangle m n) : Finite (BoundedTableau D m) := by
  haveI := ss_finite (height_anti D m)
  exact Finite.of_injective _ (origEquiv hd).injective

end OMA.Aux270482

open OMA.Aux270482 OMA.S_mo_270482 Finset
theorem OMA.solution : type_of% @OMA.S_mo_270482.main := by
  classical
  intro m n hm hn D hd
  haveI := finite_bounded hd
  haveI := finite_bounded (rev_rect hd)
  letI := Fintype.ofFinite (BoundedTableau D m)
  letI := Fintype.ofFinite (BoundedTableau D.transpose n)
  letI (F : Finset (ℕ × ℕ)) : Fintype (StandardTableau F) := by unfold StandardTableau;infer_instance
  apply (Fintype.card_eq.mp)
  simp only [← Nat.card_eq_fintype_card,Nat.card_prod]
  have hh := det_identity hd
  have hk := Nat.choose_mul_factorial_mul_factorial (card_le_card hd)
  have hs : (((rectangle m n).card.choose D.cells.card:ℕ):ℚ)*D.cells.card.factorial*(rectangle m n \ D.cells).card.factorial =
    (rectangle m n).card.factorial := by rw [card_sdiff_of_subset hd];exact_mod_cast hk
  have he : (Nat.card (BoundedTableau D m):ℚ)*((Nat.card (BoundedTableau D.transpose n):ℚ)*(Nat.card (StandardTableau (rectangle m n)):ℚ)) =
    (((rectangle m n).card.choose D.cells.card:ℕ):ℚ)*((Nat.card (StandardTableau D.cells):ℚ)*(Nat.card (StandardTableau (rectangle m n \ D.cells)):ℚ)) := by
    rw [wb hd,wb (rev_rect hd),rect_std,straight_std hd,skew_std hd]
    linear_combination (rectangle m n).card.factorial * hh - (mat (height D m)).det*(mat (compHeight (height D m) n)).det*hs
  rw [show Nat.card ↥((rectangle m n).powersetCard D.card)=(rectangle m n).card.choose D.cells.card by rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard]]
  exact (show
    Nat.card (BoundedTableau D m)*(Nat.card (BoundedTableau D.transpose n)*Nat.card (StandardTableau (rectangle m n))) =
    (rectangle m n).card.choose D.cells.card*(Nat.card (StandardTableau D.cells)*Nat.card (StandardTableau (rectangle m n \ D.cells))) by exact_mod_cast he)

