import OMAReductions.R_oeis_a022558_R1_H2_R1_H3_R1
import Mathlib

/- Deflation for A022558. We use the increasing-run idea in @grigiq's reduction,
but derive Pascal's rule locally. Forbid adjacent lows successively in order of
value. At the next forbidden value r, the discarded class is canonically a copy
of the class with one fewer low, by deleting r immediately before r+1. -/
namespace LowRuns
open OMA.S_oeis_a022558

def skip (x i : ℕ) := if i < x then i else i+1
def dropAt (x i : ℕ) := if i ≤ x then i else i-1

variable {n l m w r x k : ℕ} {f g : ℕ → ℕ}

lemma skip_mono (x : ℕ) : StrictMono (skip x) := by
  intro a b h
  unfold skip
  split_ifs <;> omega

lemma drop_skip (x i : ℕ) : dropAt x (skip x i) = i := by
  unfold dropAt skip
  split_ifs <;> omega

lemma skip_drop {i : ℕ} (h : i ≠ x) : skip x (dropAt x i) = i := by
  unfold dropAt skip
  split_ifs <;> omega

def Avoid (n : ℕ) (f : ℕ → ℕ) (p : Fin k → ℕ) : Prop :=
  ¬ ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, a i < n) ∧
    ∀ i j, f (a i) < f (a j) ↔ p i < p j

def Separated (p : Fin k → ℕ) : Prop :=
  ∀ i j, i.val+1 = j.val → p i < p j → ∃ t, p i < p t ∧ p t < p j

structure Pair (f g : ℕ → ℕ) (x r : ℕ) : Prop where
  atX : f x = r
  newX : g x = r
  rest : ∀ i, g (skip x i) = skip r (f i)

lemma Pair.next (a : Pair f g x r) : g (x+1) = r+1 := by
  simpa [skip, a.atX] using a.rest x

lemma Pair.collapse (a : Pair f g x r) (i : ℕ) :
    f (dropAt x i) = dropAt r (g i) := by
  by_cases hi : i = x
  · subst i; simp [dropAt,a.atX,a.newX]
  · rw [← drop_skip r (f (dropAt x i)), ← a.rest, skip_drop hi]

lemma Pair.avoid (a : Pair f g x r) (hx : x < n)
    {p : Fin k → ℕ} (hp : Separated p) (hf : ∀ i j, i < n → j < n → f i = f j → i = j)
    : Avoid n f p ↔ Avoid (n+1) g p := by
  constructor
  · intro h
    rintro ⟨b,hm,hn,he⟩
    have ex (i j : Fin k) (hi : b i = x) (hj : b j = x+1) : False := by
      have hij := hm.lt_iff_lt.mp (show b i < b j by omega)
      have heq : i.val+1 = j.val := by
        by_contra hh
        let t : Fin k := ⟨i.val+1,by omega⟩
        have h1 := hm (show i < t by change i.val < i.val+1; omega)
        have h2 := hm (show t < j by change i.val+1 < j.val; omega)
        omega
      have hlt := (he i j).mp (by rw [hi,hj,a.newX,a.next];omega)
      obtain ⟨t,ht,ht'⟩ := hp i j heq hlt
      have h1 := (he i t).mpr ht
      have h2 := (he t j).mpr ht'
      rw [hi,a.newX] at h1
      rw [hj,a.next] at h2
      omega
    have sm : StrictMono (fun i => dropAt x (b i)) := by
      intro i j hij
      have hlt := hm hij
      have H : ¬ (b i = x ∧ b j = x+1) := fun e => ex i j e.1 e.2
      dsimp [dropAt]
      split_ifs <;> omega
    have sb : ∀ i, dropAt x (b i) < n := by
      intro i
      have := hn i
      unfold dropAt; split <;> omega
    apply h
    refine ⟨_,sm,sb,?_⟩
    intro i j
    rw [← he]
    by_cases eq : i = j
    · simp [eq]
    have neq : f (dropAt x (b i)) ≠ f (dropAt x (b j)) :=
      fun e => eq (sm.injective (hf _ _ (sb i) (sb j) e))
    rw [a.collapse,a.collapse] at neq ⊢
    unfold dropAt at *
    split_ifs at neq ⊢ <;> omega
  · intro h
    rintro ⟨b,hm,hn,he⟩
    apply h
    refine ⟨_,(skip_mono x).comp hm,?_,?_⟩
    · intro i
      have := hn i
      simp only [Function.comp_apply,skip]
      split <;> omega
    · intro i j
      simp only [Function.comp_apply,a.rest,(skip_mono r).lt_iff_lt,he]

structure Good (l m w r : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ i, i < l+1+m → f i < l+1+m
  inj : Function.Injective f
  onto : Function.Surjective f
  tail : ∀ i, l+1+m ≤ i → f i = i
  a4 : Avoid (l+1+m) f ![2,1,4,3]
  a6 : Avoid (l+1+m) f ![4,1,5,2,6,3]
  last : f (l+m) = l
  lows : ∀ i j, i < j → f i ≤ l → f j ≤ l → f i < f j
  first : l < f 0
  gap : ∀ i, f i < r → l < f (i+1)
  width : w ≤ l+1+m
  inc : ∀ i j, i < j → j < w → f i < f j

lemma Good.pos (a : Good l m w r f) {i} (hi : f i ≤ l) : 0 < i ∧ i ≤ l+m := by
  have h := a.first
  by_cases hz : i = 0
  · subst i;omega
  by_cases hl : l+1+m ≤ i
  · rw [a.tail _ hl] at hi;omega
  omega

lemma Good.stop (a : Good l m w r f) (hx : f x ≤ l) : w ≤ x := by
  have p := (a.pos hx).1
  by_contra! h
  have := a.inc 0 x p h
  have := a.first
  omega

lemma skip_ne (x i : ℕ) : skip x i ≠ x := by
  unfold skip;split <;> omega

lemma split_index (x i : ℕ) : i = x ∨ ∃ t, i = skip x t := by
  by_cases h : i = x
  · exact .inl h
  exact .inr ⟨_,(skip_drop h).symm⟩

lemma Pair.bij (a : Pair f g x r) : Function.Bijective f ↔ Function.Bijective g := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro i j e
      rcases split_index x i with hi0|⟨u,hi0⟩ <;> subst i <;>
        rcases split_index x j with hj0|⟨v,hj0⟩ <;> subst j
      · rfl
      · rw [a.newX,a.rest] at e
        exact (skip_ne _ _ e.symm).elim
      · rw [a.rest,a.newX] at e
        exact (skip_ne _ _ e).elim
      · rw [a.rest,a.rest] at e
        exact congrArg _ (hi ((skip_mono _).injective e))
    · intro v
      rcases split_index r v with rfl|⟨j,rfl⟩
      · exact ⟨x,a.newX⟩
      obtain ⟨i,rfl⟩ := hs j
      exact ⟨_,a.rest i⟩
  · rintro ⟨hi,hs⟩
    constructor
    · intro i j e
      apply (skip_mono x).injective
      apply hi
      rw [a.rest,a.rest,e]
    · intro v
      obtain ⟨i,hi⟩ := hs (skip r v)
      exact ⟨dropAt x i,by rw [a.collapse,hi,drop_skip]⟩

lemma Pair.gaps (a : Pair f g x r) (hr : r ≤ l) :
    (∀ i, f i < r → l < f (i+1)) ↔ (∀ i, g i < r → l+1 < g (i+1)) := by
  have eq (i) : (g (skip x i) < r → l+1 < g (skip x i+1)) ↔
      (f i < r → l < f (i+1)) := by
    rw [a.rest]
    by_cases h : i+1 = x
    · have h' : skip x i+1 = x := by unfold skip;split <;> omega
      rw [h',a.newX,h,a.atX]
      unfold skip;split <;> omega
    · have h' : skip x i+1 = skip x (i+1) := by unfold skip;split_ifs <;> omega
      rw [h',a.rest]
      unfold skip;split_ifs <;> omega
  constructor
  · intro h i
    rcases split_index x i with rfl|⟨t,rfl⟩
    · rw [a.newX];omega
    exact (eq t).mpr (h t)
  · exact fun h i => (eq i).mp (h _)

lemma Pair.ups (a : Pair f g x r) (hr : r ≤ l) (h : Good l m w r f) :
    Good (l+1) m w r g := by
  have hx : 0 < x ∧ x ≤ l+m := h.pos (a.atX.le.trans hr)
  have hw := h.stop (a.atX.le.trans hr)
  have hb := a.bij.mp ⟨h.inj,h.onto⟩
  have hn : l+1+1+m = l+1+m+1 := by omega
  refine ⟨?_,hb.1,hb.2,?_,?_,?_,?_,?_,?_,(a.gaps hr).mp h.gap,by have := h.width;omega,?_⟩
  · intro i hi
    rcases split_index x i with rfl|⟨t,rfl⟩
    · rw [a.newX];omega
    rw [a.rest]
    have hh := h.bound t (by unfold skip at hi;split at hi <;> omega)
    unfold skip;split <;> omega
  · intro i hi
    have e : i = skip x (i-1) := by unfold skip;split <;> omega
    conv => lhs;arg 1;rw [e]
    rw [a.rest,h.tail _ (by omega)]
    unfold skip;split <;> omega
  · rw [hn];exact (a.avoid (by omega) (by unfold Separated;decide) (fun _ _ _ _ => @h.inj _ _)).mp h.a4
  · rw [hn];exact (a.avoid (by omega) (by unfold Separated;decide) (fun _ _ _ _ => @h.inj _ _)).mp h.a6
  · have e : l+1+m = skip x (l+m) := by unfold skip; split <;> omega
    rw [e,a.rest,h.last]
    unfold skip;split <;> omega
  · intro i j hij hi hj
    rcases split_index x i with hi0|⟨u,hi0⟩ <;> subst i <;> rcases split_index x j with hj0|⟨v,hj0⟩ <;> subst j
    · omega
    · rw [a.newX,a.rest]
      rw [a.rest] at hj
      have hv : f v ≤ l := by unfold skip at hj;split at hj <;> omega
      have hu : x ≤ v := by unfold skip at hij;split at hij <;> omega
      have ht : r ≤ f v := by
        rcases hu.eq_or_lt with e|lt
        · rw [← e,a.atX]
        exact le_of_lt (a.atX ▸ h.lows _ _ lt (a.atX.le.trans hr) hv : r < f v)
      unfold skip;split <;> omega
    · rw [a.rest,a.newX]
      rw [a.rest] at hi
      have hu : f u ≤ l := by unfold skip at hi;split at hi <;> omega
      have ht := h.lows u x (by unfold skip at hij;split at hij <;> omega) hu (a.atX.le.trans hr)
      rw [a.atX] at ht
      unfold skip;split <;> omega
    · rw [a.rest] at hi hj
      rw [a.rest,a.rest]
      exact (skip_mono _) (h.lows _ _ ((skip_mono _).lt_iff_lt.mp hij)
        (by unfold skip at hi;split at hi <;> omega) (by unfold skip at hj;split at hj <;> omega))
  · have ht := a.rest 0
    rw [show skip x 0 = 0 by unfold skip;split <;> omega] at ht
    rw [ht];have := h.first;unfold skip;split <;> omega
  · intro i j hij hj
    have q := a.rest i
    have t := a.rest j
    rw [show skip x i = i by unfold skip;split <;> omega] at q
    rw [show skip x j = j by unfold skip;split <;> omega] at t
    rw [q,t]; exact (skip_mono _) (h.inc i j hij hj)

lemma Pair.down (a : Pair f g x r) (hr : r ≤ l) (h : Good (l+1) m w r g) :
    Good l m w r f := by
  have hx := h.pos (a.newX.le.trans (show r ≤ l+1 by omega))
  have hx' := h.pos (a.next.le.trans (show r+1 ≤ l+1 by omega))
  have hw := h.stop (a.newX.le.trans (show r ≤ l+1 by omega))
  have hb := a.bij.mpr ⟨h.inj,h.onto⟩
  have hn : l+1+1+m = l+1+m+1 := by omega
  refine ⟨?_,hb.1,hb.2,?_,?_,?_,?_,?_,?_,(a.gaps hr).mpr h.gap,by omega,?_⟩
  · intro i hi
    have hh := h.bound (skip x i) (by unfold skip;split <;>omega)
    rw [a.rest] at hh
    unfold skip at hh;split at hh <;> omega
  · intro i hi
    have hh := h.tail (skip x i) (by unfold skip;split <;>omega)
    rw [a.rest] at hh
    unfold skip at hh;split_ifs at hh <;> omega
  · apply (a.avoid (by omega) (by unfold Separated; decide) (fun _ _ _ _ => @hb.1 _ _)).mpr
    rw [← hn];exact h.a4
  · apply (a.avoid (by omega) (by unfold Separated; decide) (fun _ _ _ _ => @hb.1 _ _)).mpr
    rw [← hn];exact h.a6
  · have ht := a.rest (l+m)
    rw [show skip x (l+m) = l+1+m by unfold skip;split <;> omega,h.last] at ht
    unfold skip at ht;split at ht <;> omega
  · intro i j hij hi hj
    have H := h.lows _ _ (skip_mono x hij)
      (by rw [a.rest];unfold skip;split <;> omega) (by rw [a.rest];unfold skip;split <;> omega)
    rw [a.rest,a.rest] at H
    exact (skip_mono r).lt_iff_lt.mp H
  · have ht := a.rest 0
    rw [show skip x 0 = 0 by unfold skip;split <;> omega] at ht
    have H := h.first
    rw [ht] at H;unfold skip at H;split at H <;> omega
  · intro i j hij hj
    have H := h.inc _ _ (skip_mono x hij) (by unfold skip;split <;>omega)
    rw [a.rest,a.rest] at H
    exact (skip_mono r).lt_iff_lt.mp H

lemma Good.failure (h : Good (l+1) m w r g) (hr : r ≤ l) (hx : g x = r) :
    ¬ Good (l+1) m w (r+1) g ↔ g (x+1) = r+1 := by
  constructor
  · intro hn
    have he : g (x+1) ≤ l+1 := by
      by_contra! hg
      apply hn
      refine {h with gap := ?_}
      intro i hi
      rcases (show g i < r ∨ g i = r by omega) with hh|hh
      · exact h.gap i hh
      rw [h.inj (hh.trans hx.symm)];exact hg
    have hl := h.lows x (x+1) (by omega) (by omega) he
    obtain ⟨i,hi⟩ := h.onto (r+1)
    by_cases p : i < x
    · have := h.lows i x p (by omega) (by omega);omega
    by_cases q : x+1 < i
    · have := h.lows (x+1) i q he (by omega);omega
    rcases (show i=x ∨ i=x+1 by omega) with rfl|rfl <;> omega
  · intro he H
    have := H.gap x (by omega)
    omega

lemma Good.weaken (h : Good l m w (r+1) f) : Good l m w r f :=
  {h with gap := fun i hi => h.gap i (by omega)}

def Bad (l m w r : ℕ) (g : ℕ → ℕ) :=
  Good (l+1) m w r g ∧ ¬ Good (l+1) m w (r+1) g

lemma extend (h : Good l m w r f) (hr : r ≤ l) :
    ∃ g, Bad l m w r g ∧ ∃ x, Pair f g x r := by
  obtain ⟨x,hx⟩ := h.onto r
  let g i := if i = x then r else skip r (f (dropAt x i))
  have a : Pair f g x r := ⟨hx,by simp [g],by intro i;simp [g,skip_ne,drop_skip]⟩
  have hh := a.ups hr h
  exact ⟨g,⟨hh,(hh.failure hr a.newX).mpr a.next⟩,x,a⟩

lemma shrink (h : Bad l m w r g) (hr : r ≤ l) :
    ∃ f, Good l m w r f ∧ ∃ x, Pair f g x r := by
  obtain ⟨x,hx⟩ := h.1.onto r
  have hn := (h.1.failure hr hx).mp h.2
  let f i := dropAt r (g (skip x i))
  have a : Pair f g x r := by
    refine ⟨?_,hx,?_⟩
    · simp [f,skip,hn,dropAt]
    · intro i
      exact (skip_drop (show g (skip x i) ≠ r from fun e =>
        skip_ne _ _ (h.1.inj (e.trans hx.symm)))).symm
  exact ⟨f,a.down hr h.1,x,a⟩

noncomputable def bijection (l m w r : ℕ) (hr : r ≤ l) :
    {f // Good l m w r f} ≃ {g // Bad l m w r g} := by
  classical
  choose e he pe using fun f : {f // Good l m w r f} => extend f.property hr
  choose d hd pd using fun g : {g // Bad l m w r g} => shrink g.property hr
  refine ⟨fun f => ⟨e f,he f⟩,fun g => ⟨d g,hd g⟩,?_,?_⟩
  · intro f
    obtain ⟨x,hx⟩ := pe f
    obtain ⟨y,hy⟩ := pd ⟨e f,he f⟩
    have eq := (he f).1.inj (hx.newX.trans hy.newX.symm)
    subst y
    apply Subtype.ext
    funext i
    exact (skip_mono r).injective ((hy.rest i).symm.trans (hx.rest i))
  · intro g
    obtain ⟨x,hx⟩ := pd g
    obtain ⟨y,hy⟩ := pe ⟨d g,hd g⟩
    have eq := (hd g).inj (hx.atX.trans hy.atX.symm)
    subst y
    apply Subtype.ext
    funext i
    rcases split_index x i with rfl|⟨t,rfl⟩
    · exact hy.newX.trans hx.newX.symm
    · exact (hy.rest t).trans (hx.rest t).symm

def readP (p : Equiv.Perm (Fin n)) (i : ℕ) := if h : i < n then (p ⟨i,h⟩).val else i

lemma read_at (p : Equiv.Perm (Fin n)) (i : Fin n) : readP p i = (p i).val := by
  simp [readP]

lemma read_lt (p : Equiv.Perm (Fin n)) {i} (hi : i < n) : readP p i < n := by
  simp [readP,hi]

lemma read_inj (p : Equiv.Perm (Fin n)) : Function.Injective (readP p) := by
  intro i j he
  by_cases hi : i < n <;> by_cases hj : j < n
  · simp only [readP,dif_pos hi,dif_pos hj] at he
    exact congrArg Fin.val (p.injective (Fin.ext he))
  · rw [show readP p j = j by simp [readP,hj]] at he
    have := read_lt p hi
    omega
  · rw [show readP p i = i by simp [readP,hi]] at he
    have := read_lt p hj
    omega
  · simpa [readP,hi,hj] using he

lemma read_surj (p : Equiv.Perm (Fin n)) : Function.Surjective (readP p) := by
  intro i
  by_cases hi : i < n
  · exact ⟨(p.symm ⟨i,hi⟩).val,by rw [read_at,p.apply_symm_apply]⟩
  exact ⟨i,by simp [readP,hi]⟩

lemma read_avoid (p : Equiv.Perm (Fin n)) (b : Fin k → ℕ) :
    Avoid n (readP p) b ↔ AvoidsPattern p b := by
  constructor
  · intro h
    rintro ⟨a,ha⟩
    apply h
    refine ⟨fun i => (a i).val,fun i j e => a.strictMono e,fun i => (a i).isLt,?_⟩
    intro i j
    rw [read_at, read_at]
    exact ha i j
  · intro h
    rintro ⟨a,hm,hb,he⟩
    apply h
    let t : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (fun i => ⟨a i,hb i⟩)
      (fun _ _ hij => hm hij)
    refine ⟨t,?_⟩
    intro i j
    have hh := he i j
    simp only [readP,dif_pos (hb i),dif_pos (hb j)] at hh
    exact hh

noncomputable def model (l m w r : ℕ) :
    {p : Equiv.Perm (Fin (l+1+m)) // Good l m w r (readP p)} ≃ {f // Good l m w r f} := by
  let F : {p : Equiv.Perm (Fin (l+1+m)) // Good l m w r (readP p)} → {f // Good l m w r f} :=
    fun p => ⟨readP p.val,p.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro p q he
    apply Subtype.ext
    ext i
    have hh : readP p.val i = readP q.val i := congrFun (congrArg Subtype.val he) i
    simpa only [read_at] using hh
  · rintro ⟨f,h⟩
    let t (i : Fin (l+1+m)) : Fin (l+1+m) := ⟨f i,h.bound i i.isLt⟩
    have hi : Function.Injective t := fun _ _ e => Fin.ext (h.inj (congrArg Fin.val e))
    let p := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi)
    have eq : readP p = f := by
      funext i
      by_cases hn : i < l+1+m
      · rw [readP,dif_pos hn];rfl
      rw [readP,dif_neg hn,h.tail i (by omega)]
    exact ⟨⟨p,by rw [eq];exact h⟩,Subtype.ext eq⟩

instance finite_good : Finite {f // Good l m w r f} :=
  Finite.of_surjective _ (model l m w r).surjective

instance finite_bad : Finite {f // Bad l m w r f} :=
  Finite.of_injective (fun f : {f // Bad l m w r f} =>
    (⟨f.val,f.property.1⟩ : {f // Good (l+1) m w r f})) (fun _ _ e =>
      Subtype.ext (congrArg (fun g : {g // Good (l+1) m w r g} => g.val) e))

noncomputable def count (l m w r : ℕ) : ℤ := Nat.card {f // Good l m w r f}

lemma pascal (hr : r ≤ l) :
    count (l+1) m w r = count (l+1) m w (r+1) + count l m w r := by
  classical
  let T := {g // Good (l+1) m w r g}
  let P : T → Prop := fun g => Good (l+1) m w (r+1) g.val
  let e : {g // Good (l+1) m w (r+1) g} ≃ {g : T // P g} :=
    ⟨fun g => ⟨⟨g.val,g.property.weaken⟩,g.property⟩,fun g => ⟨g.val.val,g.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let d : {g // Bad l m w r g} ≃ {g : T // ¬ P g} :=
    ⟨fun g => ⟨⟨g.val,g.property.1⟩,g.property.2⟩,fun g => ⟨g.val.val,g.val.property,g.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have : Finite {g : T // P g} := Finite.of_surjective _ e.surjective
  have : Finite {g : T // ¬ P g} := Finite.of_surjective _ d.surjective
  unfold count
  rw [Nat.card_congr e,Nat.card_congr ((bijection l m w r hr).trans d),← Nat.cast_add,
    ← Nat.card_sum,Nat.card_congr (Equiv.sumCompl P)]

lemma expand (l m w r : ℕ) :
    count (r+l) m w r =
      ∑ k ∈ Finset.range (l+1), (l.choose k : ℤ) * count (r+k) m w (r+k) := by
  induction l generalizing r with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,pascal (by omega)]
    rw [show r+l+1 = (r+1)+l by omega,ih (r+1),ih r]
    rw [Finset.sum_range_succ' (n := l+1) (f := fun k =>
      ((l+1).choose k : ℤ) * count (r+k) m w (r+k))]
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib,
      Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero]
    rw [Finset.sum_range_succ' (n := l) (f := fun k =>
      (l.choose k : ℤ) * count (r+k) m w (r+k))]
    have H : ∀ k, r+1+k = r+(k+1) := by intro k;omega
    simp only [H,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero]
    rw [Finset.sum_range_succ (n := l) (f := fun k =>
      (l.choose (k+1) : ℤ) * count (r+(k+1)) m w (r+(k+1)))]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l),Nat.cast_zero,zero_mul]
    ring

variable {p : Equiv.Perm (Fin (l+1+m))}

lemma assemble
    (a : AvoidsPattern p ![2,1,4,3]) (b : AvoidsPattern p ![4,1,5,2,6,3])
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (ho : ∀ i j, i < j → (p i).val < l → (p j).val < l → p i < p j)
    (hf : l < readP p 0) (hg : ∀ i, readP p i < r → l < readP p (i+1))
    (hw : w ≤ l+1+m) (hi : ∀ i j, i < j → j.val < w → p i < p j) :
    Good l m w r (readP p) := by
  have hend : readP p (l+m) = l := by
    simpa [readP,show l+m < l+1+m by omega] using hl ⟨l+m,by omega⟩ rfl
  refine ⟨fun _ h => read_lt p h,read_inj p,read_surj p,
    fun _ h => by simp [readP,not_lt.mpr h],(read_avoid _ _).mpr a,(read_avoid _ _).mpr b,
    hend,?_,hf,hg,hw,?_⟩
  · intro i j hij h1 h2
    have hj : j < l+1+m := by
      by_contra hn
      simp only [readP,dif_neg hn] at h2
      omega
    have e : readP p i < l := by
      by_contra hh
      have := read_inj p (show readP p i = readP p (l+m) by omega)
      omega
    by_cases hj' : readP p j < l
    · have hi' : i < l+1+m := by omega
      simp only [readP,dif_pos hj,dif_pos hi'] at hj' e ⊢
      exact ho ⟨i,hi'⟩ ⟨j,hj⟩ hij e hj'
    omega
  · intro i j hij hj
    have hi' : i < l+1+m := by omega
    have hj' : j < l+1+m := by omega
    simp only [readP,dif_pos hi',dif_pos hj']
    exact hi ⟨i,hi'⟩ ⟨j,hj'⟩ hij hj

lemma first_u (hm : 1 ≤ m)
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (ho : ∀ i j, i < j → (p i).val < l → (p j).val < l → p i < p j)
    (hf : 0 < l → ∀ i, i.val = 0 → (p i).val ≠ 0) :
    l < readP p 0 := by
  let z : Fin (l+1+m) := ⟨0,by omega⟩
  have hz : (p z).val ≠ l := by
    intro e
    have hh := p.injective (Fin.ext (e.trans (hl ⟨l+m,by omega⟩ rfl).symm))
    have : (0 : ℕ) = l+m := congrArg Fin.val hh
    omega
  change l < readP p z.val
  rw [read_at]
  by_contra! hh
  have hl' : 0 < l := by omega
  have hn := hf hl' z rfl
  obtain ⟨i,hi⟩ := p.surjective z
  have hi' : (p i).val = 0 := congrArg Fin.val hi
  have he : i ≠ z := by intro e;subst i;omega
  have ht := ho z i (by change 0 < i.val;exact Nat.pos_of_ne_zero (fun e => he (Fin.ext e))) (by omega) (by omega)
  omega

lemma first_e (hm : 1 ≤ m)
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (hf : ∀ i, i.val = 0 → l ≤ (p i).val) :
    l < readP p 0 := by
  let z : Fin (l+1+m) := ⟨0,by omega⟩
  change l < readP p z.val
  rw [read_at]
  have h := hf z rfl
  by_contra! hh
  have he := p.injective (Fin.ext ((le_antisymm hh h).trans (hl ⟨l+m,by omega⟩ rfl).symm))
  have : (0 : ℕ) = l+m := congrArg Fin.val he
  omega

lemma gap_e
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (hg : ∀ i j, j.val = i.val+1 → (p i).val < l → l ≤ (p j).val)
    (he : ∀ i, i.val+2 = l+1+m → l ≤ (p i).val) :
    ∀ i, readP p i < l → l < readP p (i+1) := by
  intro i hi
  by_cases h : i < l+1+m
  · rw [readP,dif_pos h] at hi
    by_cases h' : i+1 < l+1+m
    · rw [readP,dif_pos h']
      have hj := hg ⟨i,h⟩ ⟨i+1,h'⟩ rfl hi
      by_contra! hn
      have hh := p.injective (Fin.ext ((le_antisymm hn hj).trans (hl ⟨l+m,by omega⟩ rfl).symm))
      have : i+1 = l+m := congrArg Fin.val hh
      exact (not_le.mpr hi) (he _ (by simp;omega))
    rw [readP,dif_neg h'];omega
  rw [readP,dif_neg h] at hi;omega

lemma Good.endP (h : Good l m w r (readP p)) (i : Fin (l+1+m)) (he : i.val = l+m) :
    (p i).val = l := by rw [← read_at,he,h.last]

lemma Good.orderP (h : Good l m w r (readP p)) (i j : Fin (l+1+m))
    (hij : i < j) (hi : (p i).val < l) (hj : (p j).val < l) : p i < p j := by
  rw [← read_at] at hi hj
  have := h.lows _ _ (show i.val < j.val from hij) hi.le hj.le
  rw [read_at,read_at] at this
  exact this

lemma Good.incP (h : Good l m w r (readP p)) (i j : Fin (l+1+m))
    (hij : i < j) (hj : j.val < w) : p i < p j := by
  have := h.inc _ _ (show i.val < j.val from hij) hj
  rw [read_at,read_at] at this
  exact this

end LowRuns

open LowRuns

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H1 := by
  intro u E hu hE l m w hm
  have cu : u l m w = count l m w 0 := by
    rw [hu,count,← Nat.card_congr (model l m w 0)]
    congr 2
    apply congrArg Subtype
    funext p
    apply propext
    constructor
    · rintro ⟨a,b,c,d,e,h,i⟩
      exact assemble a b c d (first_u hm c d e) (by intro j hj;omega) h i
    · intro h
      refine ⟨(read_avoid _ _).mp h.a4,(read_avoid _ _).mp h.a6,h.endP,h.orderP,?_,
        h.width,h.incP⟩
      intro _ i hi
      rw [← read_at,hi]
      have := h.first
      omega
  have ce (k) : E k m w = count k m w k := by
    rw [hE,count,← Nat.card_congr (model k m w k)]
    congr 2
    apply congrArg Subtype
    funext p
    apply propext
    constructor
    · rintro ⟨a,b,c,d,e,h,i,j,t⟩
      exact assemble a b c d (first_e hm c h) (gap_e c e i) j t
    · intro h
      refine ⟨(read_avoid _ _).mp h.a4,(read_avoid _ _).mp h.a6,h.endP,h.orderP,?_,?_,?_,
        h.width,h.incP⟩
      · intro i j hij hi
        rw [← read_at] at hi
        rw [← read_at,hij]
        exact (h.gap _ hi).le
      · intro i hi
        rw [← read_at,hi]
        exact h.first.le
      · intro i hi
        rw [← read_at]
        by_contra! he
        have ht := h.gap _ he
        rw [show i.val + 1 = k+m by omega,h.last] at ht
        omega
  simpa only [cu,ce,Nat.zero_add] using (expand l m w 0)
