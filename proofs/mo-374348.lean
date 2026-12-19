import OMAStatements.S_mo_374348
import Mathlib
open OMA.S_mo_374348 MvPolynomial
namespace Aux374
noncomputable section
abbrev E := (Fin 3 → ℤ) × (Fin 2 → ℤ)
abbrev T : Finset (Fin 3) := {0,1,2}
abbrev U : Finset (Fin 2) := {0,1}
variable {k : Type*} [Field k] {a b : ℤ}
variable {I L : Finset (Fin 3)} {J K : Finset (Fin 2)}
abbrev S (k : Type*) [Field k] := AmbientSec k
def ev (x : S k a b I J) (e : E) : k :=
  (Finsupp.mapDomain Subtype.val x) e
lemma val (x : S k a b I J) (e : E) (h : IsValidExp a b I J e) :
    ev x e = x ⟨e,h⟩ :=
  Finsupp.mapDomain_apply Subtype.val_injective x ⟨e,h⟩
lemma valid {x : S k a b I J} {e : E} (h : ev x e ≠ 0) : IsValidExp a b I J e := by
  by_contra hn
  exact h (Finsupp.mapDomain_of_notMem_range x e (by rintro ⟨u,rfl⟩; exact hn u.property))
lemma extS {x y : S k a b I J} (h : ∀ e, ev x e = ev y e) : x = y := by
  ext e
  simpa only [val _ _ e.property] using h e.val
@[simp] lemma evR (i : I ⊆ L) (j : J ⊆ K) (x : S k a b I J) (e : E) :
    ev (ambientRes k a b i j x) e = ev x e := by
  unfold ev ambientRes
  rw [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

@[simp] lemma ev0   (e : E) :
    ev (0 : S k a b I J) e = 0 := by
  by_cases h : IsValidExp a b I J e
  · simp [val _ _ h]
  · have z (u : S k a b I J) : ev u e = 0 := not_ne_iff.mp fun hn => h (valid hn)
    simp [z]
@[simp] lemma ev1  (x y : S k a b I J) (e : E) :
    ev (x + y : S k a b I J) e = ev x e + ev y e := by
  by_cases h : IsValidExp a b I J e
  · simp [val _ _ h]
  · have z (u : S k a b I J) : ev u e = 0 := not_ne_iff.mp fun hn => h (valid hn)
    simp [z]
@[simp] lemma ev2  (x y : S k a b I J) (e : E) :
    ev (x - y : S k a b I J) e = ev x e - ev y e := by
  by_cases h : IsValidExp a b I J e
  · simp [val _ _ h]
  · have z (u : S k a b I J) : ev u e = 0 := not_ne_iff.mp fun hn => h (valid hn)
    simp [z]
@[simp] lemma ev3  (x : S k a b I J) (e : E) :
    ev (-x : S k a b I J) e = -ev x e := by
  by_cases h : IsValidExp a b I J e
  · simp [val _ _ h]
  · have z (u : S k a b I J) : ev u e = 0 := not_ne_iff.mp fun hn => h (valid hn)
    simp [z]
@[simp] lemma ev4 (c : k) (x : S k a b I J) (e : E) :
    ev (c • x : S k a b I J) e = c • ev x e := by
  by_cases h : IsValidExp a b I J e
  · simp [val _ _ h]
  · have z (u : S k a b I J) : ev u e = 0 := not_ne_iff.mp fun hn => h (valid hn)
    simp [z]
lemma cut (x : S k a b I J) (p : E → Prop) [DecidablePred p]
    (h : ∀ e, ev x e ≠ 0 → p e → IsValidExp a b L K e) :
    ∃ y : S k a b L K, ∀ e, ev y e = if p e then ev x e else 0 := by
  classical
  let f := (Finsupp.mapDomain Subtype.val x).filter p
  refine ⟨f.subtypeDomain _, fun e => ?_⟩
  by_cases he : IsValidExp a b L K e
  · rw [val _ _ he]
    exact Finsupp.filter_apply _ _ _
  · rw [show ev (f.subtypeDomain (IsValidExp a b L K)) e = 0 from
          not_ne_iff.mp (fun hn => he (valid hn))]
    split
    · exact (not_ne_iff.mp fun hn => he (h e hn ‹_›)).symm
    · rfl

abbrev A (k : Type*) [Field k] (a b : ℤ) := ∀ p : Fin 3 × Fin 2, S k a b {p.1} {p.2}
abbrev B (k : Type*) [Field k] (a b : ℤ) :=
  (∀ p : Fin 3 × Fin 2, S k a b (pair3 p.1) {p.2}) × (∀ i : Fin 3, S k a b {i} U)
abbrev Cc (k : Type*) [Field k] (a b : ℤ) :=
  (∀ j : Fin 2, S k a b T {j}) × (∀ i : Fin 3, S k a b (pair3 i) U)
abbrev D (k : Type*) [Field k] (a b : ℤ) := S k a b T U
def H (x : ∀ i : Fin 3, S k a b {i} J) : ∀ i, S k a b (pair3 i) J
  | 0 => ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0) (Finset.Subset.refl _) (x 1) -
         ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0) (Finset.Subset.refl _) (x 0)
  | 1 => ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1) (Finset.Subset.refl _) (x 2) -
         ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1) (Finset.Subset.refl _) (x 0)
  | 2 => ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2) (Finset.Subset.refl _) (x 2) -
         ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2) (Finset.Subset.refl _) (x 1)
def G (x : ∀ i, S k a b (pair3 i) J) : S k a b T J :=
  ambientRes k a b (by decide : pair3 2 ⊆ T) (Finset.Subset.refl _) (x 2) -
  ambientRes k a b (by decide : pair3 1 ⊆ T) (Finset.Subset.refl _) (x 1) +
  ambientRes k a b (by decide : pair3 0 ⊆ T) (Finset.Subset.refl _) (x 0)
def V (x : ∀ j, S k a b I {j}) : S k a b I U :=
  ambientRes k a b (Finset.Subset.refl _) (by decide : ({1} : Finset (Fin 2)) ⊆ U) (x 1) -
  ambientRes k a b (Finset.Subset.refl _) (by decide : ({0} : Finset (Fin 2)) ⊆ U) (x 0)
def d (x : A k a b) : B k a b :=
  (fun p => H (fun i => x (i,p.2)) p.1, fun i => V fun j => x (i,j))
def f (x : B k a b) : Cc k a b :=
  (fun j => G fun i => x.1 (i,j), fun i => -V (fun j => x.1 (i,j)) + H x.2 i)
def g (x : Cc k a b) : D k a b := V x.1 + G x.2

lemma vs (hb : -1 ≤ b) (x : S k a b I U) : ∃ y, V y = x := by
  obtain ⟨u,hu⟩ := cut (L := I) (K := {1}) x (fun e => 0 ≤ e.2 0) (by
    intro e hn hp
    obtain ⟨r,s,t,_⟩ := valid hn
    exact ⟨r,s,t,by intro j hj; fin_cases j <;> simp_all⟩)
  obtain ⟨v,hv⟩ := cut (L := I) (K := {0}) x (fun e => e.2 0 < 0) (by
    intro e hn hp
    obtain ⟨r,s,t,_⟩ := valid hn
    exact ⟨r,s,t,by intro j hj; fin_cases j <;> simp at hj ⊢; omega⟩)
  refine ⟨(fun j => match j with | 0 => -v | 1 => u), extS fun e => ?_⟩
  simp [V,hu,hv]
  split_ifs <;> first | omega | simp

lemma fd (x : A k a b) : f (d x) = 0 := by
  apply Prod.ext
  · funext j; apply extS; intro e; simp [f,d,G,H]
  · funext i; apply extS; intro e; fin_cases i <;> simp [f,d,H,V] <;> abel
lemma gf (x : B k a b) : g (f x) = 0 := by
  apply extS; intro e; simp [g,f,G,V,H]; abel
lemma dsub (x y : A k a b) : d (x - y) = d x - d y := by
  apply Prod.ext
  · funext ⟨i,j⟩; fin_cases i <;> apply extS <;> intro e <;> simp [d,H] <;> abel
  · funext i; fin_cases i <;> apply extS <;> intro e <;> simp [d,V] <;> abel
lemma fsub (x y : B k a b) : f (x - y) = f x - f y := by
  apply Prod.ext
  · funext j; apply extS; intro e; simp [f,G]; abel
  · funext i; fin_cases i <;> apply extS <;> intro e <;> simp [f,V,H] <;> abel
lemma gsub (x y : Cc k a b) : g (x - y) = g x - g y := by
  apply extS; intro e; simp [g,V,G]; abel

lemma glue (x : ∀ j, S k a b I {j}) (h : V x = 0) :
    ∃ y : S k a b I ∅, ∀ j e, ev y e = ev (x j) e := by
  have he (e) : ev (x 1) e = ev (x 0) e := by
    simpa [V,sub_eq_zero] using congrArg (fun z => ev z e) h
  obtain ⟨y,hy⟩ := cut (L := I) (K := ∅) (x 0) (fun _ => True) (by
    intro e hn _
    have h₁ := valid (show ev (x 1) e ≠ 0 by rwa [he])
    obtain ⟨r,s,t,u⟩ := valid hn
    exact ⟨r,s,t,by
      intro j _
      fin_cases j
      · exact h₁.2.2.2 0 (by decide)
      · exact u 1 (by decide)⟩)
  exact ⟨y,by intro j e; fin_cases j <;> simp [hy,he]⟩

def up (x : S k a b I ∅) (j : Fin 2) : S k a b I {j} :=
  ambientRes k a b (Finset.Subset.refl _) (Finset.empty_subset _) x

lemma hex (x : ∀ i, S k a b (pair3 i) J) (h : G x = 0) :
    ∃ y, H y = x := by
  obtain ⟨u01,h01⟩ := cut (L := {0}) (K := J) (x 0)
      (fun e => e.1 0 < 0 ∧ 0 ≤ e.1 1) (by
    intro e hn hp
    obtain ⟨r,s,t,u⟩ := valid hn
    refine ⟨r,s,?_,u⟩
    intro m hm
    fin_cases m <;> simp at hm ⊢ <;> first | exact t _ (by decide) | exact hp.2)
  obtain ⟨u02,h02⟩ := cut (L := {0}) (K := J) (x 1)
      (fun e => e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2) (by
    intro e hn hp
    obtain ⟨r,s,t,u⟩ := valid hn
    refine ⟨r,s,?_,u⟩
    intro m hm
    fin_cases m <;> simp at hm ⊢ <;> first | exact t _ (by decide) | exact hp.2.2)
  obtain ⟨u10,h10⟩ := cut (L := {1}) (K := J) (x 0)
      (fun e => 0 ≤ e.1 0) (by
    intro e hn hp
    obtain ⟨r,s,t,u⟩ := valid hn
    refine ⟨r,s,?_,u⟩
    intro m hm
    fin_cases m <;> simp at hm ⊢ <;> first | exact t _ (by decide) | exact hp)
  obtain ⟨u12,h12⟩ := cut (L := {1}) (K := J) (x 2)
      (fun e => e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2) (by
    intro e hn hp
    obtain ⟨r,s,t,u⟩ := valid hn
    refine ⟨r,s,?_,u⟩
    intro m hm
    fin_cases m <;> simp at hm ⊢ <;> first | exact t _ (by decide) | exact hp.2.2)
  obtain ⟨u20,h20⟩ := cut (L := {2}) (K := J) (x 1)
      (fun e => 0 ≤ e.1 0) (by
    intro e hn hp
    obtain ⟨r,s,t,u⟩ := valid hn
    refine ⟨r,s,?_,u⟩
    intro m hm
    fin_cases m <;> simp at hm ⊢ <;> first | exact t _ (by decide) | exact hp)
  obtain ⟨u21,h21⟩ := cut (L := {2}) (K := J) (x 2)
      (fun e => e.1 0 < 0 ∧ 0 ≤ e.1 1) (by
    intro e hn hp
    obtain ⟨r,s,t,u⟩ := valid hn
    refine ⟨r,s,?_,u⟩
    intro m hm
    fin_cases m <;> simp at hm ⊢ <;> first | exact t _ (by decide) | exact hp.2)
  refine ⟨(fun i => match i with
    | 0 => -u01 - u02
    | 1 => u10 - u12
    | 2 => u20 + u21), ?_⟩
  funext i
  apply extS
  intro e
  have he := congrArg (fun z => ev z e) h
  simp [G] at he
  have z (m : Fin 3) (hm : ∀ n : Fin 3, e.1 n < 0) : ev (x m) e = 0 := by
    by_contra hn
    have t := (valid hn).2.2.1
    fin_cases m
    · exact (hm 2).not_ge (t 2 (by decide))
    · exact (hm 1).not_ge (t 1 (by decide))
    · exact (hm 0).not_ge (t 0 (by decide))
  fin_cases i <;> simp [H,h01,h02,h10,h12,h20,h21] <;>
    split_ifs <;> solve | omega | abel | linear_combination he | linear_combination -he |
      (have hn : ∀ n : Fin 3, e.1 n < 0 := by intro n; fin_cases n <;> simp <;> omega
       simp [fun m => z m hn])

lemma exB (hb : -1 ≤ b) (x : B k a b) (hx : f x = 0) : ∃ y, d y = x := by
  choose v hv using fun i => vs hb (x.2 i)
  let w : A k a b := fun p => v p.1 p.2
  let z := x - d w
  have hz : f z = 0 := by rw [show z = _ from rfl, fsub,hx,fd,sub_zero]
  have z2 : z.2 = 0 := funext fun i => sub_eq_zero.mpr (hv i).symm
  have hh (i) : V (fun j => z.1 (i,j)) = 0 := by
    have h := congrFun (congrArg Prod.snd hz) i
    change -V _ + H z.2 i = 0 at h
    rw [z2,show H (0 : ∀ i : Fin 3, S k a b {i} U) i = 0 by fin_cases i <;> simp [H]] at h
    simpa using h
  choose u hu using fun i => glue _ (hh i)
  have gu : G u = 0 := by
    apply extS; intro e
    have he := congrArg (fun t => ev t e) (congrFun (congrArg Prod.fst hz) 0)
    simpa [f,G,fun i => hu i 0] using he
  obtain ⟨y,hy⟩ := hex u gu
  refine ⟨((fun p => up (y p.1) p.2) : A k a b) + w, ?_⟩
  apply sub_eq_zero.mp
  rw [← sub_sub_sub_cancel_right _ _ (d w), ← dsub, add_sub_cancel_right, sub_eq_zero]
  change _ = z
  apply Prod.ext
  · funext ⟨i,j⟩; apply extS; intro e
    rw [← hu i j, ← hy]
    fin_cases i <;> simp [d,H,up]
  · rw [z2]; funext i; apply extS; intro e; simp [d,V,up]

def m : E := (fun _ => -1,fun _ => 0)
def res (x : Cc k a b) := ev (x.1 0) m
lemma rf (x : B k a b) : res (f x) = 0 := by
  have z (i : Fin 3) : ev (x.1 (i,0)) m = 0 := by
    by_contra hn
    have t := (valid hn).2.2.1
    fin_cases i
    · exact (by decide : ¬ 0 ≤ m.1 2) (t 2 (by decide))
    · exact (by decide : ¬ 0 ≤ m.1 1) (t 1 (by decide))
    · exact (by decide : ¬ 0 ≤ m.1 0) (t 0 (by decide))
  simp [res,f,G,z]
lemma exC (hb : -1 ≤ b) (ha : b < 0 ∨ 0 ≤ a ∨ (a = -3 ∧ b = 0))
    (x : Cc k a b) (hx : g x = 0) (hr : a = -3 → res x = 0) : ∃ y, f y = x := by
  choose v hv using fun i => vs hb (-x.2 i)
  let w : B k a b := (fun p => v p.1 p.2,0)
  let z := x - f w
  have hz : g z = 0 := by unfold z; rw [gsub,hx,gf,sub_zero]
  have z2 : z.2 = 0 := by
    funext i
    change x.2 i - (-V (v i) + H w.2 i) = 0
    rw [hv]; fin_cases i <;> simp [w,H]
  obtain ⟨u,hu⟩ := glue z.1 (by simpa [g,z2,G] using hz)
  have good (e) (hn : ev u e ≠ 0) : 0 ≤ e.1 0 ∨ 0 ≤ e.1 1 ∨ 0 ≤ e.1 2 := by
    obtain ⟨r,s,_,t⟩ := valid hn
    have t0 := t 0 (by simp)
    have t1 := t 1 (by simp)
    by_contra! h
    have he : e = m := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> simp [m] <;> omega
    apply hn
    rw [he,hu 0]
    change res (x - f w) = 0
    have hw := rf w
    unfold res at *
    simp [hr (by omega),hw]
  obtain ⟨u0,h0⟩ := cut (L := pair3 2) (K := ∅) u
      (fun e => 0 ≤ e.1 0) (by
    intro e hn hp
    obtain ⟨r,s,_,t⟩ := valid hn
    refine ⟨r,s,?_,t⟩
    intro i hi
    fin_cases i <;> simp [pair3] at hi ⊢; omega)
  obtain ⟨u1,h1⟩ := cut (L := pair3 1) (K := ∅) u
      (fun e => e.1 0 < 0 ∧ 0 ≤ e.1 1) (by
    intro e hn hp
    obtain ⟨r,s,_,t⟩ := valid hn
    refine ⟨r,s,?_,t⟩
    intro i hi
    fin_cases i <;> simp [pair3] at hi ⊢; omega)
  obtain ⟨u2,h2⟩ := cut (L := pair3 0) (K := ∅) u
      (fun e => e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2) (by
    intro e hn hp
    obtain ⟨r,s,_,t⟩ := valid hn
    refine ⟨r,s,?_,t⟩
    intro i hi
    fin_cases i <;> simp [pair3] at hi ⊢; omega)
  let y : ∀ i, S k a b (pair3 i) ∅ := fun i => match i with
    | 0 => u2 | 1 => -u1 | 2 => u0
  let l : B k a b := (fun p => up (y p.1) p.2,0)
  refine ⟨l + w, ?_⟩
  apply sub_eq_zero.mp
  rw [← sub_sub_sub_cancel_right _ _ (f w), ← fsub, add_sub_cancel_right, sub_eq_zero]
  change f l = z
  apply Prod.ext
  · funext j; apply extS; intro e
    rw [← hu j]
    simp [l,f,G,up,y,h0,h1,h2]
    by_cases hn : ev u e = 0
    · simp [hn]
    have := good e hn
    split_ifs <;> first | omega | simp
  · rw [z2]; funext i; apply extS; intro e; fin_cases i <;> simp [l,f,V,H,up]
lemma exD (hb : -1 ≤ b) (x : D k a b) : ∃ y, g y = x := by
  obtain ⟨y,hy⟩ := vs hb x
  exact ⟨(y,0),by simp [g,hy,G]⟩

lemma pinj (x : S k (a-4) (b-1) I J) (hx : ambientMulP k a b I J x = 0) : x = 0 := by
  by_contra hn
  let wt (e : E) := e.1 0 + e.2 0
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image x.support (fun v => wt v.val)
    (Finsupp.support_nonempty_iff.mpr hn)
  let e : E := u.val + (![4,0,0], ![1,0])
  have sh (d₁ d₂ r s t v) :
      ev (ambientShift k a b I J d₁ d₂ r s t v x) e = ev x (e - (d₁,d₂)) := by
    unfold ev ambientShift
    rw [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    let l : E → E := fun w => w + (d₁,d₂)
    change (Finsupp.mapDomain (l ∘ Subtype.val) x) e = _
    rw [Finsupp.mapDomain_comp]
    have hi : Function.Injective l := fun _ _ h => add_right_cancel h
    simpa [l] using Finsupp.mapDomain_apply hi (Finsupp.mapDomain Subtype.val x) (e - (d₁,d₂))
  have z (v : E) (hv : wt u.val < wt (e - v)) : ev x (e - v) = 0 := by
    by_contra h
    have hh := valid h
    rw [val _ _ hh] at h
    exact hv.not_ge (hm ⟨_,hh⟩ (Finsupp.mem_support_iff.mpr h))
  have h := congrArg (fun w => ev w e) hx
  simp only [ambientMulP,LinearMap.add_apply,LinearMap.smul_apply,ev1,ev4,ev0,sh] at h
  rw [z (![0,4,0], ![1,0]) (by simp [wt,e,Matrix.vecHead])] at h
  rw [z (![0,0,4], ![1,0]) (by simp [wt,e,Matrix.vecHead])] at h
  rw [z (![4,0,0], ![0,1]) (by simp [wt,e,Matrix.vecHead])] at h
  rw [z (![0,4,0], ![0,1]) (by simp [wt,e,Matrix.vecHead]; omega)] at h
  rw [z (![0,0,4], ![0,1]) (by simp [wt,e,Matrix.vecHead]; omega)] at h
  exact Finsupp.mem_support_iff.mp hu (by simpa [e,val _ _ u.property] using h)

lemma comm (i : I ⊆ L) (j : J ⊆ K) (x : S k (a-4) (b-1) I J) :
    ambientMulP k a b L K (ambientRes k _ _ i j x) =
    ambientRes k _ _ i j (ambientMulP k a b I J x) := by
  have hh (d₁ d₂ r s t v) :
      ambientShift k a b L K d₁ d₂ r s t v (ambientRes k _ _ i j x) =
      ambientRes k _ _ i j (ambientShift k a b I J d₁ d₂ r s t v x) := by
    simp only [ambientRes, ambientShift, Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  simp only [ambientMulP, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,hh]

lemma liftP (x : S k a b I J)
    (h : (Submodule.Quotient.mk x : SurfaceSec k a b I J) = 0) :
    ∃ y, ambientMulP k a b I J y = x := (Submodule.Quotient.mk_eq_zero _).mp h

def P0 (x : A k (a-4) (b-1)) : A k a b := fun p => ambientMulP k a b _ _ (x p)
def Q0 (x : A k a b) : CechGroup k a b 0 := fun p => Submodule.Quotient.mk (x p)
lemma sur0 (x : CechGroup k a b 0) : ∃ y, Q0 y = x := by
  choose y hy using fun p => Submodule.Quotient.mk_surjective _ (x p)
  exact ⟨y,funext hy⟩
lemma ker0 (x : A k a b) (h : Q0 x = 0) : ∃ y, P0 y = x := by
  choose y hy using fun p => liftP (x p) (congrFun h p)
  exact ⟨y,funext hy⟩
lemma qp0 (x : A k (a-4) (b-1)) : Q0 (P0 (a:=a) (b:=b) x) = 0 := by
  funext p; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
lemma qs0 (x y : A k a b) : Q0 (x-y) = Q0 x - Q0 y := rfl

def P1 (x : B k (a-4) (b-1)) : B k a b := (fun p => ambientMulP k a b _ _ (x.1 p), fun i => ambientMulP k a b _ _ (x.2 i))
def Q1 (x : B k a b) : CechGroup k a b 1 := (fun p => Submodule.Quotient.mk (x.1 p), fun i => Submodule.Quotient.mk (x.2 i))
lemma inj1 (x : B k (a-4) (b-1)) (h : P1 (a:=a) (b:=b) x = 0) : x = 0 := by
  exact Prod.ext (funext fun p => pinj _ (congrFun (congrArg Prod.fst h) p))
    (funext fun p => pinj _ (congrFun (congrArg Prod.snd h) p))
lemma sur1 (x : CechGroup k a b 1) : ∃ y, Q1 y = x := by
  choose y hy using fun p => Submodule.Quotient.mk_surjective _ (x.1 p)
  choose z hz using fun p => Submodule.Quotient.mk_surjective _ (x.2 p)
  exact ⟨(y,z),Prod.ext (funext hy) (funext hz)⟩
lemma ker1 (x : B k a b) (h : Q1 x = 0) : ∃ y, P1 y = x := by
  choose y hy using fun p => liftP (x.1 p) (congrFun (congrArg Prod.fst h) p)
  choose z hz using fun p => liftP (x.2 p) (congrFun (congrArg Prod.snd h) p)
  exact ⟨(y,z),Prod.ext (funext hy) (funext hz)⟩
lemma qp1 (x : B k (a-4) (b-1)) : Q1 (P1 (a:=a) (b:=b) x) = 0 := by
  apply Prod.ext <;> funext p <;> exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
lemma qs1 (x y : B k a b) : Q1 (x-y) = Q1 x - Q1 y := rfl

def P2 (x : Cc k (a-4) (b-1)) : Cc k a b := (fun p => ambientMulP k a b _ _ (x.1 p), fun i => ambientMulP k a b _ _ (x.2 i))
def Q2 (x : Cc k a b) : CechGroup k a b 2 := (fun p => Submodule.Quotient.mk (x.1 p), fun i => Submodule.Quotient.mk (x.2 i))
lemma inj2 (x : Cc k (a-4) (b-1)) (h : P2 (a:=a) (b:=b) x = 0) : x = 0 := by
  exact Prod.ext (funext fun p => pinj _ (congrFun (congrArg Prod.fst h) p))
    (funext fun p => pinj _ (congrFun (congrArg Prod.snd h) p))
lemma sur2 (x : CechGroup k a b 2) : ∃ y, Q2 y = x := by
  choose y hy using fun p => Submodule.Quotient.mk_surjective _ (x.1 p)
  choose z hz using fun p => Submodule.Quotient.mk_surjective _ (x.2 p)
  exact ⟨(y,z),Prod.ext (funext hy) (funext hz)⟩
lemma ker2 (x : Cc k a b) (h : Q2 x = 0) : ∃ y, P2 y = x := by
  choose y hy using fun p => liftP (x.1 p) (congrFun (congrArg Prod.fst h) p)
  choose z hz using fun p => liftP (x.2 p) (congrFun (congrArg Prod.snd h) p)
  exact ⟨(y,z),Prod.ext (funext hy) (funext hz)⟩
lemma qp2 (x : Cc k (a-4) (b-1)) : Q2 (P2 (a:=a) (b:=b) x) = 0 := by
  apply Prod.ext <;> funext p <;> exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
lemma qs2 (x y : Cc k a b) : Q2 (x-y) = Q2 x - Q2 y := rfl

def P3 (x : D k (a-4) (b-1)) : D k a b := ambientMulP k a b _ _ x
def Q3 (x : D k a b) : CechGroup k a b 3 := Submodule.Quotient.mk x
lemma inj3 (x : D k (a-4) (b-1)) (h : P3 (a:=a) (b:=b) x = 0) : x = 0 := by
  exact pinj _ h
lemma sur3 (x : CechGroup k a b 3) : ∃ y, Q3 y = x := by
  exact Submodule.Quotient.mk_surjective _ x
lemma ker3 (x : D k a b) (h : Q3 x = 0) : ∃ y, P3 y = x := by
  exact (Submodule.Quotient.mk_eq_zero _).mp h

lemma pd (x : A k (a-4) (b-1)) :
    P1 (a:=a) (b:=b) (d x) = d (P0 x) := by
  apply Prod.ext
  · funext ⟨i,j⟩; fin_cases i <;> simp [P1,d,H,P0,map_sub,comm]
  · funext i; simp [P1,d,V,P0,comm]
lemma qd (x : A k a b) :
    Q1 (d x) = cechDiff k a b 0 (Q0 x) := by
  apply Prod.ext
  · funext ⟨i,j⟩; fin_cases i <;> rfl
  · rfl

lemma pf (x : B k (a-4) (b-1)) :
    P2 (a:=a) (b:=b) (f x) = f (P1 x) := by
  apply Prod.ext
  · funext j; simp [P2,f,G,P1,comm]
  · funext i; fin_cases i <;> simp [P2,f,V,H,P1,comm]
lemma qf (x : B k a b) :
    Q2 (f x) = cechDiff k a b 1 (Q1 x) := by
  apply Prod.ext
  · rfl
  · funext i; fin_cases i <;> rfl

lemma pg (x : Cc k (a-4) (b-1)) :
    P3 (a:=a) (b:=b) (g x) = g (P2 x) := by
  simp [P3,g,V,G,P2,comm]
lemma qg (x : Cc k a b) :
    Q3 (g x) = cechDiff k a b 2 (Q2 x) := by
  rfl

lemma liftB (x : B k a b) (h : cechDiff k a b 1 (Q1 x) = 0) :
    ∃ z, P2 z = f x ∧ g z = 0 := by
  obtain ⟨z,hz⟩ := ker2 (f x) (by rwa [qf])
  exact ⟨z,hz,inj3 (a:=a) (b:=b) _ (by rw [pg,hz,gf])⟩
lemma descend (hb : -1 ≤ b) (x : B k a b) (z : Cc k (a-4) (b-1))
    (hz : P2 z = f x) (u : B k (a-4) (b-1)) (hu : f u = z) :
    Q1 x ∈ LinearMap.range (cechDiff k a b 0) := by
  obtain ⟨y,hy⟩ := exB hb (x - P1 u) (by rw [fsub,← pf,hu,hz,sub_self])
  exact ⟨Q0 y,by rw [← qd,hy,qs1,qp1,sub_zero]⟩
lemma vanish (q : ℕ) (h : ∀ x, cechDiff k 0 0 (q+1) x = 0 →
    x ∈ LinearMap.range (cechDiff k 0 0 q)) : Subsingleton (CechCohomology k 0 0 (q+1)) := by
  let W := (LinearMap.range (cechDiff k 0 0 q)).comap
    (LinearMap.ker (cechDiff k 0 0 (q+1))).subtype
  change Subsingleton (_ ⧸ W)
  suffices hh : ∀ x : _ ⧸ W, x = 0 from ⟨fun x y => (hh x).trans (hh y).symm⟩
  intro x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective W x
  exact (Submodule.Quotient.mk_eq_zero W).mpr (h y y.property)

lemma pos (k : Type*) [Field k] (q : ℕ) (hq : 0 < q) :
    Subsingleton (CechCohomology k 0 0 q) := by
  cases q with
  | zero => omega
  | succ q =>
    apply vanish
    intro x hx
    match q with
    | 0 =>
      obtain ⟨y,rfl⟩ := sur1 x
      obtain ⟨z,hz,hg⟩ := liftB y hx
      obtain ⟨u,hu⟩ := exC (by decide) (by decide) z hg (by intro h; omega)
      exact descend (by decide) y z hz u hu
    | 1 =>
      obtain ⟨y,rfl⟩ := sur2 x
      obtain ⟨z,hz⟩ := ker3 (g y) (by rwa [qg])
      obtain ⟨u,hu⟩ := exD (by decide) z
      obtain ⟨v,hv⟩ := exC (by decide) (by decide) (y - P2 u)
        (by rw [gsub,← pg,hu,hz,sub_self]) (by intro h; omega)
      exact ⟨Q1 v,by rw [← qf,hv,qs2,qp2,sub_zero]⟩
    | 2 =>
      obtain ⟨y,rfl⟩ := sur3 x
      obtain ⟨z,hz⟩ := exD (by decide) y
      exact ⟨Q2 z,by rw [← qg,hz]⟩
    | n+3 => exact ⟨0, Subsingleton.elim (α := PUnit) _ _⟩

lemma oneDim {M : Type*} [AddCommGroup M] [Module k M] (w : M)
    (hn : w ≠ 0) (h : ∀ x : M, ∃ c : k, c • w = x) : Nonempty (M ≃ₗ[k] k) := by
  let l : k →ₗ[k] M := (LinearMap.id : k →ₗ[k] k).smulRight w
  exact ⟨(LinearEquiv.ofBijective l ⟨fun x y he =>
    sub_eq_zero.mp ((smul_eq_zero.mp (show (x-y) • w = 0 by
      rw [sub_smul]; exact sub_eq_zero.mpr he)).resolve_right hn),h⟩).symm⟩

lemma delta (e : E) (he : IsValidExp a b I J e) :
    ∃ x : S k a b I J, ∀ t, ev x t = if e = t then 1 else 0 := by
  refine ⟨Finsupp.single ⟨e,he⟩ 1, fun t => ?_⟩
  simp [ev,Finsupp.mapDomain_single,Finsupp.single_apply]

lemma constA (x : A k a b) (hx : d x = 0) (p : Fin 3 × Fin 2) (e : E) :
    ev (x p) e = ev (x (0,0)) e := by
  obtain ⟨i,j⟩ := p
  have v := congrArg (fun t => ev t e) (congrFun (congrArg Prod.snd hx) i)
  have h (l) := congrArg (fun t => ev t e) (congrFun (congrArg Prod.fst hx) (l,0))
  simp [d,V,sub_eq_zero] at v
  have h0 := h 0
  have h1 := h 1
  simp [d,H,sub_eq_zero] at h0 h1
  fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk,v] <;> fin_cases i <;> first | rfl | assumption

lemma supportA (x : A k a b) (hx : d x = 0) (e : E) (hn : ev (x (0,0)) e ≠ 0) :
    0 ≤ b ∧ (a = 0 → b = 0 → e = 0) := by
  have h (i j) := valid (show ev (x (i,j)) e ≠ 0 by rwa [constA x hx])
  obtain ⟨r,s,t,u⟩ := h 0 0
  have t0 := (h 1 1).2.2.1 0 (by decide)
  have t1 := t 1 (by decide)
  have t2 := t 2 (by decide)
  have u0 := (h 1 1).2.2.2 0 (by decide)
  have u1 := u 1 (by decide)
  refine ⟨by omega, fun ha hb => ?_⟩
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp <;> omega

lemma dim0 (k : Type*) [Field k] : Nonempty (CechCohomology k 0 0 0 ≃ₗ[k] k) := by
  choose w hw using fun p : Fin 3 × Fin 2 => delta (k:=k) (a:=0) (b:=0)
    (I:={p.1}) (J:={p.2}) 0 (by simp [IsValidExp])
  have dw : d w = 0 := by
    apply Prod.ext
    · funext ⟨i,j⟩; apply extS; intro e; fin_cases i <;> simp [d,H,hw]
    · funext i; apply extS; intro e; simp [d,V,hw]
  change Nonempty (LinearMap.ker (cechDiff k 0 0 0) ≃ₗ[k] k)
  apply oneDim (k:=k) (⟨Q0 w,by rw [LinearMap.mem_ker,← qd,dw]; rfl⟩ :
    LinearMap.ker (cechDiff k 0 0 0))
  · intro hn
    obtain ⟨y,hy⟩ := ker0 w (congrArg Subtype.val hn)
    have dy := inj1 (a:=0) (b:=0) (d y) (by rw [pd,hy,dw])
    have yy : y = 0 := by
      funext p; apply extS; intro e; rw [Pi.zero_apply,ev0,constA y dy]
      exact not_ne_iff.mp fun h => (by decide : ¬ (0:ℤ) ≤ 0-1) (supportA y dy e h).1
    have h := congrArg (fun t => ev t 0) (congrFun hy (0,0))
    simp [yy,P0,hw] at h
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := sur0 x
    obtain ⟨z,hz⟩ := ker1 (d y) (by rw [qd]; exact hx)
    have fz := inj2 (a:=0) (b:=0) (f z) (by rw [pf,hz,fd])
    obtain ⟨u,hu⟩ := exB (by decide) z fz
    let l := y - P0 (a:=0) (b:=0) u
    have dl : d l = 0 := by unfold l; rw [dsub,← pd,hu,hz,sub_self]
    let c := ev (l (0,0)) 0
    have eq : c • w = l := by
      funext p; apply extS; intro e
      change ev (c • w p) e = _
      rw [ev4,hw,constA l dl]
      split
      · subst e; simp [c]
      · simp
        exact Eq.symm (not_ne_iff.mp fun hn => ‹0 ≠ e› (supportA l dl e hn |>.2 rfl rfl).symm)
    refine ⟨c,Subtype.ext ?_⟩
    change Q0 (c • w) = Q0 y
    rw [eq]; unfold l; rw [qs0,qp0,sub_zero]

lemma dim1 (k : Type*) [Field k] : Nonempty (CechCohomology k 1 1 1 ≃ₗ[k] k) := by
  choose v hv using fun j : Fin 2 => delta (k:=k) (a:=1-4) (b:=1-1)
    (I:=T) (J:={j}) m (by
      refine ⟨by decide,by decide,?_,fun _ _ => le_rfl⟩
      intro i hi; fin_cases i <;> simp [T] at hi)
  let z : Cc k (1-4) (1-1) := (v,0)
  have gz : g z = 0 := by apply extS; intro e; simp [g,z,V,G,hv]
  have rz : res z = 1 := by simp [res,z,hv]
  obtain ⟨w,hw⟩ := exC (a:=1) (b:=1) (by decide) (by decide) (P2 z)
    (by rw [← pg,gz]; simp [P3]) (by intro h; omega)
  let W := (LinearMap.range (cechDiff k 1 1 0)).comap
    (LinearMap.ker (cechDiff k 1 1 1)).subtype
  let l : LinearMap.ker (cechDiff k 1 1 1) :=
    ⟨Q1 w,by rw [LinearMap.mem_ker,← qf,hw,qp2]⟩
  change Nonempty ((_ ⧸ W) ≃ₗ[k] k)
  apply oneDim (k:=k) (Submodule.Quotient.mk l : _ ⧸ W)
  · intro hn
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero W).mp hn
    obtain ⟨y,rfl⟩ := sur0 x
    change cechDiff k 1 1 0 (Q0 y) = Q1 w at hx
    obtain ⟨u,hu⟩ := ker1 (w - d y) (by rw [qs1,qd,hx,sub_self])
    have eq := inj2 (a:=1) (b:=1) (f u - z) (by
      have hs : P2 (a:=1) (b:=1) (f u - z) = P2 (f u) - P2 z := by
        apply Prod.ext <;> funext i <;> simp [P2]
      rw [hs,pf,hu,fsub,fd,sub_zero,hw,sub_self])
    exact one_ne_zero (α:=k) (rz.symm.trans ((congrArg res (sub_eq_zero.mp eq).symm).trans (rf u)))
  · intro x
    obtain ⟨⟨t,ht⟩,rfl⟩ := Submodule.Quotient.mk_surjective W x
    obtain ⟨y,rfl⟩ := sur1 t
    obtain ⟨r,hr,hg⟩ := liftB y ht
    let c := res r
    have gc : g (r - c • z) = 0 := by
      have hs : g (c • z) = c • g z := by simp [g,V,G,smul_add,smul_sub]
      rw [gsub,hg,hs,gz,smul_zero,sub_zero]
    obtain ⟨u,hu⟩ := exC (by decide) (by decide) _ gc (by
      intro _
      unfold res at *
      simp [rz,c,res])
    have hp : P2 (r - c • z) = f (y - c • w) := by
      have hs : f (c • w) = c • f w := by
        apply Prod.ext
        · funext j; simp [f,G,smul_add,smul_sub]
        · funext i; fin_cases i <;> simp [f,H,V,smul_add,smul_sub]
      rw [fsub,hs,hw,← hr]
      apply Prod.ext <;> funext i <;> simp [P2]
    refine ⟨c,Eq.symm ?_⟩
    apply sub_eq_zero.mp
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    exact descend (by decide) (y - c • w) _ hp u hu

set_option maxHeartbeats 1600000 in
lemma smooth (k : Type*) [Field k] [CharZero k] (i : Fin 3) (j : Fin 2) :
    Ideal.span ({chartPoly k i j, pderiv 0 (chartPoly k i j), pderiv 1 (chartPoly k i j),
      pderiv 2 (chartPoly k i j)} : Set (MvPolynomial (Fin 3) k)) = ⊤ := by
  by_contra hn
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hn
  let R := MvPolynomial (Fin 3) k ⧸ M
  let _ : Field R := Ideal.Quotient.field M
  have _ : CharZero R := ⟨by
    intro m n h
    apply Nat.cast_injective (R:=k)
    apply (algebraMap k R).injective
    simpa using h⟩
  let q := Ideal.Quotient.mk M
  have h : q (chartPoly k i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  have d0 : q (pderiv 0 (chartPoly k i j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  have d1 : q (pderiv 1 (chartPoly k i j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  have d2 : q (pderiv 2 (chartPoly k i j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  have two (l : Fin 3) : pderiv l (2 : MvPolynomial (Fin 3) k) = 0 :=
    (pderiv l).map_natCast 2
  have three (l : Fin 3) : pderiv l (3 : MvPolynomial (Fin 3) k) = 0 :=
    (pderiv l).map_natCast 3
  clear hle hn
  fin_cases i <;> fin_cases j <;>
    simp +decide [chartPoly, Derivation.leibniz_pow, pderiv_X,smul_eq_mul,two,three,map_ofNat] at h d0 d1 d2 <;>
    grind only

lemma seg (k : Type*) [Field k] (i : Fin 3) (j : Fin 2) :
    Function.Surjective (segreChartHom k i j) := by
  let r : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3 × Fin 2) k :=
    aeval ![X (if i = 0 then 1 else 0,j), X (if i = 2 then 1 else 2,j),
      X (i,if j = 0 then 1 else 0)]
  have hr : (segreChartHom k i j).comp r =
      Ideal.Quotient.mkₐ k (Ideal.span {chartPoly k i j}) := by
    ext l
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp +decide [segreChartHom,r]
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨r y,DFunLike.congr_fun hr y⟩

end
end Aux374

theorem OMA.solution : type_of% @OMA.S_mo_374348.main := by
  intro k _ _
  exact ⟨Aux374.smooth k, Aux374.seg k, Aux374.dim0 k, Aux374.pos k, Aux374.dim1 k⟩
