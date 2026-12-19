import OMAStatements.S_mo_225740
import Mathlib
open OMA.S_mo_225740 Module Finset
namespace FlagProof
noncomputable section
open scoped Classical
variable {F : Type*} [Field F] {n : ℕ}
abbrev Fl (F : Type*) [Field F] (n : ℕ) := CompleteFlag F n
abbrev Ix (n : ℕ) := Fin (n - 1)
abbrev Sp (F : Type*) [Field F] (n : ℕ) := Submodule F (Fin n → F)
def idx (i : Ix n) : Fin (n+1) := ⟨i.val+1, by omega⟩
def lo (i : Ix n) : Fin (n+1) := ⟨i.val, by omega⟩
def hi (i : Ix n) : Fin (n+1) := ⟨i.val+2, by omega⟩

lemma extF {V W : Fl F n} (h : ∀ k, V.subspace k = W.subspace k) : V = W := by
  cases V; cases W; congr 1; exact funext h

instance [Fintype F] : Finite (Fl F n) :=
  Finite.of_injective
    (fun U : Fl F n => fun k => (U.subspace k : Set (Fin n → F)))
    (fun _ _ h => extF fun k => SetLike.coe_injective (congrFun h k))

def R (i : Ix n) (V W : Fl F n) := ∀ k, k ≠ idx i → V.subspace k = W.subspace k

variable {i j : Ix n} {V W U : Fl F n}

lemma R.sym (h : R i V W) : R i W V := fun k e => (h k e).symm
lemma R.tr (h : R i V W) (g : R i W U) : R i V U := fun k e => (h k e).trans (g k e)
lemma rr : R i V V := fun _ _ => rfl
lemma R.eq (h : R i V W) (e : V.subspace (idx i) = W.subspace (idx i)) : V = W :=
  extF fun k => by by_cases a : k = idx i; · rwa [a]
                   exact h k a

lemma edit (V : Fl F n) (i : Ix n) (P : Sp F n)
    (a : V.subspace (lo i) ≤ P) (b : P ≤ V.subspace (hi i))
    (d : finrank F P = i.val+1) : ∃ W, R i V W ∧ W.subspace (idx i) = P := by
  let W : Fl F n := {
    subspace := fun k => if k = idx i then P else V.subspace k
    mono := by
      intro k l h
      dsimp
      split_ifs with e f f
      · exact le_rfl
      · exact b.trans (V.mono (by simp only [Fin.ext_iff, Fin.le_def, idx, hi, lo] at *; omega))
      · exact (V.mono (by simp only [Fin.ext_iff, Fin.le_def, idx, hi, lo] at *; omega)).trans a
      · exact V.mono h
    finrank_eq := by
      intro k
      by_cases e : k = idx i
      · subst k; rw [if_pos rfl]; exact d
      · rw [if_neg e,V.finrank_eq] }
  exact ⟨W, fun k h => (if_neg h).symm, if_pos rfl⟩

lemma diamond {A B L H : Sp F n} {r : ℕ}
    (la : L ≤ A) (lb : L ≤ B) (ah : A ≤ H) (bh : B ≤ H)
    (dl : finrank F L = r) (da : finrank F A = r+1)
    (db : finrank F B = r+1) (dh : finrank F H = r+2) (ne : A ≠ B) :
    A ⊓ B = L ∧ A ⊔ B = H := by
  have t := Submodule.finrank_lt_finrank_of_lt
    (show A < A ⊔ B from lt_of_le_of_ne le_sup_left fun e =>
      ne (Submodule.eq_of_le_of_finrank_eq (e.symm ▸ (le_sup_right : B ≤ A ⊔ B)) (db.trans da.symm)).symm)
  have u := Submodule.finrank_mono (sup_le ah bh)
  have v := Submodule.finrank_sup_add_finrank_inf_eq A B
  exact ⟨(Submodule.eq_of_le_of_finrank_eq (le_inf la lb) (by omega)).symm,
    Submodule.eq_of_le_of_finrank_eq (sup_le ah bh) (by omega)⟩

lemma lower (h : R i V W) : V.subspace (lo i) ≤ W.subspace (idx i) := by
  rw [h (lo i) (by simp [Fin.ext_iff, idx, lo])]
  exact W.mono (by simp [Fin.le_def, idx, lo])

lemma upper (h : R i V W) : W.subspace (idx i) ≤ V.subspace (hi i) := by
  rw [h (hi i) (by simp [Fin.ext_iff, idx, hi])]
  exact W.mono (by simp [Fin.le_def, idx, hi])

lemma meet (h : R i V W) (e : V ≠ W) :
    V.subspace (idx i) ⊓ W.subspace (idx i) = V.subspace (lo i) :=
  (diamond (lower rr) (lower h) (upper rr) (upper h)
    (V.finrank_eq _) (V.finrank_eq _) (W.finrank_eq _) (V.finrank_eq _) (mt h.eq e)).1

variable [Fintype F]
local instance ft : Fintype (Fl F n) := Fintype.ofFinite _
def panel (i : Ix n) (V : Fl F n) := univ.filter (R i V)
@[simp] lemma memP : W ∈ panel i V ↔ R i V W := by simp [panel]
lemma memA : W ∈ adjFinset i V ↔ R i V W ∧ V ≠ W := by
  simp only [adjFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, AdjFlag]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨fun k a => h k (fun b => a (Fin.ext b)), fun b => e (b ▸ rfl)⟩
  · rintro ⟨h,e⟩
    exact ⟨fun k a => h k (fun b => a (congrArg Fin.val b)), mt h.eq e⟩

def vec (A : Sp F n) := (A : Set (Fin n → F)).toFinite.toFinset
@[simp] lemma mv {A : Sp F n} {x} : x ∈ vec A ↔ x ∈ A := Set.Finite.mem_toFinset _
lemma cv (A : Sp F n) : (vec A).card = Fintype.card F ^ finrank F A := by
  let _ : Fintype A := Fintype.ofFinite _
  rw [← Module.card_eq_pow_finrank]
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => mv)

lemma count (V : Fl F n) (i : Ix n) : (adjFinset i V).card = Fintype.card F := by
  let L := V.subspace (lo i)
  let A := V.subspace (idx i)
  let H := V.subspace (hi i)
  let S := vec H \ vec A
  let q := Fintype.card F
  let r := i.val
  have one (x) (hx : x ∈ S) :
      ∃! W, W ∈ adjFinset i V ∧ x ∈ W.subspace (idx i) := by
    simp only [S,mem_sdiff,mv] at hx
    have nl : x ∉ L := fun e => hx.2 (lower rr e)
    let B := L ⊔ Submodule.span F {x}
    have db : finrank F B = i.val+1 := by
      rw [Submodule.finrank_sup_span_singleton nl,V.finrank_eq]; rfl
    have xb : x ∈ B := (le_sup_right : Submodule.span F {x} ≤ B) (Submodule.subset_span (by simp))
    obtain ⟨W,h,e⟩ := edit V i B le_sup_left
      (sup_le (V.mono (by simp [Fin.le_def,lo,hi])) (Submodule.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| hx.1)) db
    refine ⟨W, ⟨memA.mpr ⟨h, ?_⟩, e.symm ▸ xb⟩, ?_⟩
    · rintro rfl; apply hx.2; unfold A; rw [e]; exact xb
    · rintro U ⟨u,xu⟩
      have g := (memA.mp u).1
      apply (g.sym.tr h).eq
      rw [e]
      exact (Submodule.eq_of_le_of_finrank_eq
        (sup_le (lower g) (Submodule.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| xu))
        (db.trans (U.finrank_eq (idx i)).symm)).symm
  have row (W) (hw : W ∈ adjFinset i V) :
      ∑ x ∈ S, (if x ∈ W.subspace (idx i) then 1 else 0 : ℕ) = q^(r+1) - q^r := by
    obtain ⟨h,e⟩ := memA.mp hw
    have eq : S.filter (fun x => x ∈ W.subspace (idx i)) = vec (W.subspace (idx i)) \ vec L := by
      ext x
      simp only [S,mem_filter,mem_sdiff,mv]
      exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨b,fun l => a (lower rr l)⟩,
        fun ⟨b,l⟩ => ⟨⟨upper h b,fun a => l (show x ∈ L by unfold L; rw [← meet h e]; exact
          (show x ∈ V.subspace (idx i) ⊓ W.subspace (idx i) from ⟨a,b⟩))⟩,b⟩⟩
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset
      (show vec L ⊆ vec (W.subspace (idx i)) from fun x hx => mv.mpr (lower h (mv.mp hx))),
      cv,cv,W.finrank_eq,V.finrank_eq]
    rfl
  have col (x) (hx : x ∈ S) :
      ∑ W ∈ adjFinset i V, (if x ∈ W.subspace (idx i) then 1 else 0 : ℕ) = 1 := by
    obtain ⟨W,⟨w,b⟩,u⟩ := one x hx
    rw [sum_eq_single_of_mem W w,if_pos b]
    exact fun U m e => if_neg fun a => e (u U ⟨m,a⟩)
  have z := sum_congr rfl row
  rw [sum_comm,sum_congr rfl col,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at z
  have sc : S.card = q^(r+2) - q^(r+1) := by
    rw [card_sdiff_of_subset (show vec A ⊆ vec H from fun x hx => mv.mpr (upper rr (mv.mp hx))),
      cv,cv,V.finrank_eq,V.finrank_eq]
    rfl
  rw [sc,show q^(r+2) - q^(r+1) = q * (q^(r+1) - q^r) by
    rw [Nat.mul_sub]; congr 1 <;> ring] at z
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt
    (pow_lt_pow_right₀ (show 1 < q from Fintype.one_lt_card) (by omega))) z.symm

abbrev EndF (F : Type*) [Field F] (n : ℕ) := Module.End ℤ (Fl F n → ℤ)
def D (W : Fl F n) (U : Fl F n) : ℤ := if U = W then 1 else 0
lemma basis (A B : EndF F n) (h : ∀ W V, A (D W) V = B (D W) V) : A = B := by
  apply LinearMap.ext
  intro f
  have e : f = ∑ W, f W • D W := by
    funext V
    simp [Finset.sum_apply,D]
  rw [e,map_sum,map_sum]
  exact sum_congr rfl fun W _ => by rw [map_smul,map_smul,show A (D W) = B (D W) from funext (h W)]

def P (i : Ix n) : EndF F n := heckeOp i + 1
lemma pa (f : Fl F n → ℤ) (V : Fl F n) : P i f V = ∑ W ∈ panel i V, f W := by
  have e : panel i V = insert V (adjFinset i V) := by
    ext W
    rw [memP,mem_insert,memA]
    by_cases h : V = W
    · subst W; simp [rr]
    · simp [h,Ne.symm h]
  rw [e,sum_insert (by simp [memA]),add_comm]
  rfl
lemma pc (V : Fl F n) (i : Ix n) : ((panel i V).card : ℤ) = Fintype.card F + (1 : ℤ) := by
  have e := pa (i := i) (fun _ => 1) V
  change (∑ _ ∈ adjFinset i V, (1 : ℤ)) + 1 = _ at e
  simpa [count] using e.symm

lemma square (i : Ix n) : (P i : EndF F n) * P i = (Fintype.card F + (1 : ℤ)) • P i := by
  apply LinearMap.ext
  intro f
  funext V
  change P i (P i f) V = (Fintype.card F + (1 : ℤ)) * P i f V
  rw [pa]
  have e (W) (h : W ∈ panel i V) : P i f W = P i f V := by
    have g := memP.mp h
    rw [pa,pa,show panel i W = panel i V by
      ext U; rw [memP,memP]; exact ⟨g.tr,g.sym.tr⟩]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,pc]

def Both (i j : Ix n) (V W : Fl F n) :=
  ∀ k, k ≠ idx i → k ≠ idx j → V.subspace k = W.subspace k
def Fits (i j : Ix n) (V W : Fl F n) :=
  (j.val = i.val+1 → V.subspace (idx i) ≤ W.subspace (idx j)) ∧
  (i.val = j.val+1 → W.subspace (idx j) ≤ V.subspace (idx i))

lemma diff (h : i ≠ j) : idx i ≠ idx j := by simpa [idx,Fin.ext_iff] using h

lemma two (h : i ≠ j) (V W : Fl F n) :
    P j (P i (D W)) V = if Both i j V W ∧ Fits i j V W then 1 else 0 := by
  have pd (U : Fl F n) : P i (D W) U = if R i U W then 1 else 0 := by
    rw [pa]; simp [D]
  rw [pa]
  split_ifs with a
  · obtain ⟨b,c,d⟩ := a
    have l : V.subspace (lo j) ≤ W.subspace (idx j) := by
      by_cases e : j.val = i.val+1
      · rw [show lo j = idx i from Fin.ext e]; exact c e
      · rw [b _ (by simpa [lo,idx,Fin.ext_iff]) (by simp [lo,idx,Fin.ext_iff])]
        exact lower rr
    have u : W.subspace (idx j) ≤ V.subspace (hi j) := by
      by_cases e : i.val = j.val+1
      · rw [show hi j = idx i by ext; simp [hi,idx,e]]; exact d e
      · rw [b (hi j) (by simp [hi,idx,Fin.ext_iff]; omega) (by simp [hi,idx,Fin.ext_iff])]
        exact upper rr
    obtain ⟨U,g,t⟩ := edit V j _ l u (W.finrank_eq (idx j))
    have m : R i U W := by
      intro k ne
      by_cases r : k = idx j
      · subst k; exact t
      · exact (g k r).symm.trans (b k ne r)
    rw [sum_eq_single_of_mem U (memP.mpr g),pd,if_pos m]
    intro X x ne
    rw [pd,if_neg]
    exact fun y => ne (((memP.mp x).sym.tr g).eq ((y _ (diff h).symm).trans t.symm))
  · apply sum_eq_zero
    intro U u
    rw [pd,if_neg]
    intro g
    have f := memP.mp u
    apply a
    refine ⟨fun k x y => (f k y).trans (g k x), ?_, ?_⟩
    all_goals
      intro e
      rw [f _ (diff h), ← g _ (diff h).symm]
      apply U.mono
      simp [Fin.le_def,idx,e]

lemma three (h : i ≠ j) (V W : Fl F n)
    (all : ∀ U, R i V U → V.subspace (idx j) = W.subspace (idx j) → Fits i j U W)
    (uniq : Both i j V W → V.subspace (idx j) ≠ W.subspace (idx j) →
      ∃! U, R i V U ∧ Fits i j U W) :
    P i (P j (P i (D W))) V =
      (if Both i j V W then 1 else 0) + (Fintype.card F : ℤ) * P i (D W) V := by
  have pd : P i (D W) V = if R i V W then 1 else 0 := by rw [pa]; simp [D]
  have be (U) (g : R i V U) : Both i j U W ↔ Both i j V W :=
    ⟨fun b k x y => (g k x).trans (b k x y),fun b k x y => (g k x).symm.trans (b k x y)⟩
  rw [pd,pa]
  by_cases b : Both i j V W
  · rw [if_pos b]
    by_cases e : V.subspace (idx j) = W.subspace (idx j)
    · have r : R i V W := by
        intro k x
        by_cases y : k = idx j
        · rwa [y]
        exact b k x y
      have m (U) (u : U ∈ panel i V) : P j (P i (D W)) U = 1 := by
        rw [two h, if_pos ⟨(be U (memP.mp u)).mpr b,all U (memP.mp u) e⟩]
      rw [if_pos r,sum_congr rfl m,sum_const,nsmul_eq_mul,pc]; ring
    · obtain ⟨U,⟨u,f⟩,t⟩ := uniq b e
      rw [if_neg (show ¬ R i V W from fun g => e (g _ (diff h).symm)),mul_zero,add_zero,
        sum_eq_single_of_mem U (memP.mpr u), two h, if_pos ⟨(be U u).mpr b,f⟩]
      intro X x ne
      rw [two h,if_neg]
      exact fun a => ne (t X ⟨memP.mp x,a.2⟩)
  · rw [if_neg b,if_neg (show ¬ R i V W from fun g => b fun k x _ => g k x),mul_zero,add_zero]
    apply sum_eq_zero
    intro U u
    rw [two h,if_neg]
    exact fun a => b ((be U (memP.mp u)).mp a.1)

lemma braidP (e : j.val = i.val+1) :
    (P i : EndF F n) * P j * P i - (Fintype.card F : ℤ) • P i =
      P j * P i * P j - (Fintype.card F : ℤ) • P j := by
  apply basis
  intro W V
  have h : i ≠ j := by intro z; subst j; omega
  have a : hi i = idx j := by ext; simp [hi,idx,e]
  have b : lo j = idx i := Fin.ext e
  have d : i.val ≠ j.val+1 := by omega
  have x := three h V W (fun U g t => ⟨fun _ => by rw [← t,← a]; exact upper g,
    fun z => (d z).elim⟩)
  have y := three h.symm V W (fun U g t => ⟨fun z => (d z).elim,
    fun _ => by rw [← t,← b]; exact lower g⟩)
  have dl (X : Fl F n) : finrank F (X.subspace (idx i)) = i.val+1 := X.finrank_eq _
  have du (X : Fl F n) : finrank F (X.subspace (idx j)) = i.val+2 := by rw [← a]; exact X.finrank_eq _
  have lh (X : Fl F n) : X.subspace (idx i) ≤ X.subspace (idx j) := by rw [← a]; exact upper rr
  have first : ∀ _ : Both i j V W, V.subspace (idx j) ≠ W.subspace (idx j) →
      ∃! U, R i V U ∧ Fits i j U W := by
    intro g ne
    have low := g (lo i) (by simp [lo,idx,Fin.ext_iff]) (by simp [lo,idx,Fin.ext_iff,e]; omega)
    have high := g (hi j) (by simp [hi,idx,Fin.ext_iff,e]) (by simp [hi,idx,Fin.ext_iff])
    let M := V.subspace (idx j) ⊓ W.subspace (idx j)
    have dm : finrank F M = i.val+1 := by
      have s := Submodule.finrank_sup_add_finrank_inf_eq (V.subspace (idx j)) (W.subspace (idx j))
      have t := Submodule.finrank_lt_finrank_of_lt (show M < V.subspace (idx j) from
        lt_of_le_of_ne inf_le_left fun z => ne (Submodule.eq_of_le_of_finrank_eq
          (z ▸ (inf_le_right : M ≤ W.subspace (idx j))) ((du V).trans (du W).symm)))
      have u := Submodule.finrank_mono (sup_le (upper (rr (V := V) (i := j)))
        (show W.subspace (idx j) ≤ V.subspace (hi j) by rw [high]; exact upper rr))
      have v : finrank F (V.subspace (hi j)) = j.val+2 := V.finrank_eq _
      rw [du,du] at s
      rw [du] at t
      unfold M at *
      omega
    obtain ⟨U,r,m⟩ := edit V i M (le_inf ((lower rr).trans (lh V))
      (by rw [low]; exact (lower rr).trans (lh W))) (by rw [a]; exact inf_le_left) dm
    refine ⟨U,⟨r,fun _ => by rw [m]; exact inf_le_right,fun z => (d z).elim⟩,?_⟩
    rintro X ⟨p,q⟩
    apply (p.sym.tr r).eq
    rw [m]
    exact Submodule.eq_of_le_of_finrank_eq (le_inf (by rw [← a]; exact upper p) (q.1 e)) ((dl X).trans dm.symm)
  have second : ∀ _ : Both j i V W, V.subspace (idx i) ≠ W.subspace (idx i) →
      ∃! U, R j V U ∧ Fits j i U W := by
    intro g ne
    have low := g (lo i) (by simp [lo,idx,Fin.ext_iff,e]; omega) (by simp [lo,idx,Fin.ext_iff])
    have high := g (hi j) (by simp [hi,idx,Fin.ext_iff]) (by simp [hi,idx,Fin.ext_iff,e])
    let M := V.subspace (idx i) ⊔ W.subspace (idx i)
    have dm : finrank F M = j.val+1 := by
      have s := Submodule.finrank_sup_add_finrank_inf_eq (V.subspace (idx i)) (W.subspace (idx i))
      have t := Submodule.finrank_lt_finrank_of_lt (show V.subspace (idx i) < M from
        lt_of_le_of_ne le_sup_left fun z => ne (Submodule.eq_of_le_of_finrank_eq
          (z.symm ▸ (le_sup_right : W.subspace (idx i) ≤ M)) ((dl W).trans (dl V).symm)).symm)
      have u := Submodule.finrank_mono (le_inf (lower (rr (V := V) (i := i)))
        (show V.subspace (lo i) ≤ W.subspace (idx i) by rw [low]; exact lower rr))
      have v : finrank F (V.subspace (lo i)) = i.val := V.finrank_eq _
      rw [dl,dl] at s
      rw [dl] at t
      unfold M at *
      omega
    obtain ⟨U,r,m⟩ := edit V j M (by rw [b]; exact le_sup_left)
      (sup_le ((lh V).trans (upper rr)) (by rw [high]; exact (lh W).trans (upper rr))) dm
    refine ⟨U,⟨r,fun z => (d z).elim,fun _ => by rw [m]; exact le_sup_right⟩,?_⟩
    rintro X ⟨p,q⟩
    apply (p.sym.tr r).eq
    rw [m]
    exact (Submodule.eq_of_le_of_finrank_eq (sup_le (by rw [← b]; exact lower p) (q.2 e))
      (dm.trans (X.finrank_eq (idx j)).symm)).symm
  change P i (P j (P i (D W))) V - _ * P i (D W) V = P j (P i (P j (D W))) V - _ * P j (D W) V
  rw [x first,y second,add_sub_cancel_right,add_sub_cancel_right]
  exact if_congr ⟨fun g k u v => g k v u,fun g k u v => g k v u⟩ rfl rfl

lemma quad (i : Ix n) :
    (heckeOp i : EndF F n) * heckeOp i =
    ((Fintype.card F : ℤ) - 1) • heckeOp i + (Fintype.card F : ℤ) • (1 : EndF F n) := by
  rw [show (heckeOp i : EndF F n) = P i - 1 by simp [P]]
  simp only [sub_mul,mul_sub,mul_one,one_mul,square,sub_smul,add_smul,one_smul,smul_sub]
  abel

lemma far (e : i.val+1 < j.val) :
    (heckeOp i : EndF F n) * heckeOp j = heckeOp j * heckeOp i := by
  have h : i ≠ j := by intro z; subst j; omega
  have t : (P i : EndF F n) * P j = P j * P i := by
    apply basis
    intro W V
    change P i (P j (D W)) V = P j (P i (D W)) V
    rw [two h.symm,two h]
    have a : Fits i j V W := ⟨by intro; omega,by intro; omega⟩
    have b : Fits j i V W := ⟨by intro; omega,by intro; omega⟩
    simp only [a,b,and_true]
    exact if_congr ⟨fun g k u v => g k v u,fun g k u v => g k v u⟩ rfl rfl
  rw [show (heckeOp i : EndF F n) = P i - 1 by simp [P],
    show (heckeOp j : EndF F n) = P j - 1 by simp [P]]
  simp only [sub_mul,mul_sub,mul_one,one_mul,t]
  abel

lemma braid (e : j.val = i.val+1) :
    (heckeOp i : EndF F n) * heckeOp j * heckeOp i = heckeOp j * heckeOp i * heckeOp j := by
  have t := sub_eq_sub_iff_add_eq_add.mp (braidP (F := F) e)
  rw [show (heckeOp i : EndF F n) = P i - 1 by simp [P],
    show (heckeOp j : EndF F n) = P j - 1 by simp [P]]
  simp only [sub_mul,mul_sub,mul_one,one_mul,square,add_smul,one_smul]
  rw [show (P i : EndF F n) * P j * P i = _ from eq_sub_of_add_eq t]
  abel

abbrev AutF (F : Type*) [Field F] (n : ℕ) := (Fin n → F) ≃ₗ[F] (Fin n → F)
lemma inv (g : AutF F n) (V : Fl F n) : flagAction g.symm (flagAction g V) = V := by
  apply extF
  intro k
  ext x; simp [flagAction,Submodule.map_equiv_eq_comap_symm]
lemma inj (g : AutF F n) : Function.Injective (flagAction g) := Function.LeftInverse.injective (inv g)
lemma act (g : AutF F n) (h : W ∈ adjFinset i V) :
    flagAction g W ∈ adjFinset i (flagAction g V) := by
  obtain ⟨a,b⟩ := memA.mp h
  exact memA.mpr ⟨fun k e => congrArg (Submodule.map g.toLinearMap) (a k e),fun e => b (inj g e)⟩
lemma equiv (g : AutF F n) (i : Ix n) :
    heckeOp i ∘ₗ flagPullback g = flagPullback g ∘ₗ heckeOp i := by
  apply LinearMap.ext
  intro f
  funext V
  change ∑ W ∈ adjFinset i V, f (flagAction g W) = ∑ W ∈ adjFinset i (flagAction g V), f W
  refine sum_bij (fun W _ => flagAction g W) (fun _ h => act g h)
    (fun _ _ _ _ e => inj g e) ?_ (fun _ _ => rfl)
  intro W w
  exact ⟨flagAction g.symm W, by simpa [inv] using act g.symm w, inv g.symm W⟩

abbrev z : Ix 2 := ⟨0,by decide⟩
abbrev line (V : Fl F 2) := V.subspace (idx z)
lemma rank (V : Fl F 2) : finrank F (line V) = 1 := V.finrank_eq (idx z)
lemma same (V W : Fl F 2) : R z V W := by
  have a (X : Fl F 2) : X.subspace 0 = ⊥ := Submodule.finrank_eq_zero.mp (X.finrank_eq 0)
  have b (X : Fl F 2) : X.subspace 2 = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [X.finrank_eq]; simp)
  intro k e
  fin_cases k
  · exact (a V).trans (a W).symm
  · exact (e rfl).elim
  · exact (b V).trans (b W).symm

lemma comp {V W : Fl F 2} (h : V ≠ W) : IsCompl (line V) (line W) := by
  have t := diamond (bot_le : (⊥ : Sp F 2) ≤ line V) (bot_le : (⊥ : Sp F 2) ≤ line W)
    le_top le_top (r := 0) (by simp) (rank V) (rank W) (by simp) (mt (same V W).eq h)
  exact ⟨disjoint_iff.mpr t.1,codisjoint_iff.mpr t.2⟩

lemma send (g : AutF F 2) (V X : Fl F 2)
    (h : ∀ x : line V, g x ∈ line X) : flagAction g V = X := by
  apply (same _ _).eq
  change line (flagAction g V) = line X
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((rank (flagAction g V)).trans (rank X).symm)
  change Submodule.map g.toLinearMap (line V) ≤ line X
  rintro _ ⟨x,hx,rfl⟩
  exact h ⟨x,hx⟩

lemma pair {V W X Y : Fl F 2} (h : V ≠ W) (k : X ≠ Y) :
    ∃ g : AutF F 2, flagAction g V = X ∧ flagAction g W = Y := by
  let a := LinearEquiv.ofFinrankEq _ _ (show finrank F (line V) = finrank F (line X) by rw [rank,rank])
  let b := LinearEquiv.ofFinrankEq _ _ (show finrank F (line W) = finrank F (line Y) by rw [rank,rank])
  let g := ((Submodule.prodEquivOfIsCompl _ _ (comp h)).symm.trans (a.prodCongr b)).trans
    (Submodule.prodEquivOfIsCompl _ _ (comp k))
  refine ⟨g, ?_, ?_⟩
  · apply send
    intro x
    have e : g x = (a x).val := by
      simp [g,Submodule.prodEquivOfIsCompl_symm_apply_left,Submodule.coe_prodEquivOfIsCompl']
    rw [e]; exact Subtype.property _
  · apply send
    intro x
    have e : g x = (b x).val := by
      simp [g,Submodule.prodEquivOfIsCompl_symm_apply_right,Submodule.coe_prodEquivOfIsCompl']
    rw [e]; exact Subtype.property _

lemma base (F : Type*) [Field F] : Nonempty (Fl F 2) := by
  let A := Submodule.span F ({1} : Set (Fin 2 → F))
  have a : finrank F A = 1 := finrank_span_singleton (by exact one_ne_zero)
  refine ⟨⟨fun k => if k = 0 then ⊥ else if k = 1 then A else ⊤,?_,?_⟩⟩
  · intro k l e
    fin_cases k <;> fin_cases l <;> simp_all
  · intro k
    fin_cases k <;> simp [a]

lemma other (V : Fl F 2) : ∃ W, V ≠ W := by
  obtain ⟨W,w⟩ := card_pos.mp (show 0 < (adjFinset z V).card by rw [count]; exact Fintype.card_pos)
  exact ⟨W,(memA.mp w).2⟩

lemma entry (a b : ℤ) (V W : Fl F 2) :
    (a • (1 : EndF F 2) + b • heckeOp (F := F) z : EndF F 2) (D W) V = if V = W then a else b := by
  change a * D W V + b * (∑ X ∈ adjFinset z V, D W X) = _
  by_cases e : V = W <;> simp [D,memA,e,show R (0 : Ix 2) V W from same V W]

lemma central (A : EndF F 2)
    (h : ∀ g : AutF F 2, A ∘ₗ flagPullback g = flagPullback g ∘ₗ A) :
    ∃! ab : ℤ × ℤ, A = ab.1 • (1 : EndF F 2) + ab.2 • heckeOp z := by
  obtain ⟨V⟩ := base F
  obtain ⟨W,w⟩ := other V
  have t (g : AutF F 2) (X Y : Fl F 2) :
      A (D (flagAction g Y)) (flagAction g X) = A (D Y) X := by
    have e : flagPullback g (D (flagAction g Y)) = D Y := by
      funext U
      change D _ (flagAction g U) = _
      simp [D,(inj g).eq_iff]
    change (flagPullback g ∘ₗ A) (D _) X = _
    rw [← h,LinearMap.comp_apply,e]
  refine ⟨(A (D V) V,A (D W) V),?_,?_⟩
  · apply basis
    intro Y X
    rw [entry]
    split_ifs with e
    · subst Y
      obtain ⟨Z,u⟩ := other X
      obtain ⟨g,p,_⟩ := pair w u
      rw [← p]; exact t g V V
    · obtain ⟨g,p,q⟩ := pair w e
      rw [← p,← q]; exact t g V W
  · intro ab r
    apply Prod.ext
    · change ab.1 = A (D V) V
      rw [r,entry,if_pos rfl]
    · change ab.2 = A (D W) V
      rw [r,entry,if_neg w]

open Equiv
lemma weylSq (n : ℕ) (i : Ix n) :
    weylGen n i * weylGen n i =
      ((1 : ℤ) - 1) • weylGen n i + (1 : ℤ) • (1 : MonoidAlgebra ℤ (Perm (Fin n))) := by
  simp [weylGen,← map_mul]; rfl

lemma weylFar (h : i.val + 1 < j.val) :
    weylGen n i * weylGen n j = weylGen n j * weylGen n i := by
  unfold weylGen
  rw [← map_mul,← map_mul]
  congr 1
  apply Perm.Disjoint.commute
  apply Perm.disjoint_swap_swap
  simp [Fin.ext_iff] <;> omega

lemma weylBraid (h : j.val = i.val + 1) :
    weylGen n i * weylGen n j * weylGen n i = weylGen n j * weylGen n i * weylGen n j := by
  let a : Fin n := ⟨i.val,by omega⟩
  let b : Fin n := ⟨i.val+1,by omega⟩
  let c : Fin n := ⟨j.val+1,by omega⟩
  have ab : a ≠ b := by simp [a,b,Fin.ext_iff]
  have bc : b ≠ c := by simp [b,c,Fin.ext_iff,h]
  have ac : a ≠ c := by simp [a,c,Fin.ext_iff,h]; omega
  unfold weylGen
  simp only [← map_mul, show (⟨j.val,by omega⟩ : Fin n) = b from Fin.ext h]
  congr 1
  change swap a b * swap b c * swap a b = swap b c * swap a b * swap b c
  calc
    _ = swap a c := by rw [swap_comm a b,swap_comm b c,swap_mul_swap_mul_swap bc.symm ac.symm]
    _ = _ := by rw [swap_mul_swap_mul_swap ab ac,swap_comm]

end
end FlagProof

open FlagProof

theorem OMA.solution : type_of% @OMA.S_mo_225740.main := by
  refine ⟨?_,?_,?_⟩
  · intro F _ _ n
    exact ⟨equiv,quad,fun _ _ h => far h,fun _ _ h => braid h⟩
  · intro F _ _ A h
    exact central A h
  · intro n
    exact ⟨weylSq n,fun _ _ h => weylFar h,fun _ _ h => weylBraid h⟩
