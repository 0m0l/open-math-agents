import OMAReductions.R_mo_479618_R2
import Mathlib

/-!
Exact certificates for four-site drift in the randomized Pascal triangle.
Reversal identifies pairs of the 120 order cones. Packed integer tables
are compared with the original sums over all coin configurations.
Source https://mathoverflow.net/questions/479618
Credit @ECqwq
-/

namespace PascalCone

open Finset

abbrev Vec := Fin 5 → ℤ
abbrev Rays := Fin 5 → Vec
abbrev Point := Fin 5 → ℚ

def dot (v : Vec) (x : Point) : ℚ := ∑ j, (v j:ℚ)*x j
def dotInt (v w : Vec) : ℤ :=
  v 0*w 0 + v 1*w 1 + v 2*w 2 + v 3*w 3 + v 4*w 4

def Spans (r : Rays) (x : Point) : Prop :=
  ∃ t : Fin 5 → ℚ, (∀ i, 0 ≤ t i) ∧ ∀ j, x j=∑ i, t i*(r i j:ℚ)

theorem dot_expansion (r : Rays) (x : Point) (t : Fin 5 → ℚ)
    (h : ∀ j, x j=∑ i, t i*(r i j:ℚ)) (v : Vec) :
    dot v x=∑ i, t i*(dotInt v (r i):ℚ) := by
  have cast_dot (i : Fin 5) : (dotInt v (r i):ℚ)=∑ j, (v j:ℚ)*(r i j:ℚ) := by
    simp [dotInt,Fin.sum_univ_succ]
    ring
  simp only [dot,h,Finset.mul_sum,cast_dot]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

structure Term where
  weight : ℕ
  dir : Vec
  label : ℕ := 0

def eval (l : List Term) (x : Point) : ℚ :=
  l.foldr (fun f acc => (f.weight:ℚ)*|dot f.dir x|+acc) 0

def atRay (l : List Term) (r : Vec) : ℤ :=
  l.foldr (fun f acc => (f.weight:ℤ)*|dotInt f.dir r|+acc) 0

theorem upper_at_rays (r : Rays) (x : Point) (t : Fin 5 → ℚ)
    (ht : ∀ i, 0 ≤ t i) (h : ∀ j, x j=∑ i, t i*(r i j:ℚ)) (l : List Term) :
    eval l x ≤ ∑ i, t i*(atRay l (r i):ℚ) := by
  induction l with
  | nil => simp [eval,atRay]
  | cons f l ih =>
    simp only [eval,atRay,List.foldr_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      Int.cast_abs,mul_add,Finset.sum_add_distrib] at *
    apply add_le_add _ ih
    rw [dot_expansion r x t h f.dir]
    calc
      _ ≤ (f.weight:ℚ) * ∑ i, |t i*(dotInt f.dir (r i):ℚ)| := by
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        simp only [Finset.mul_sum,abs_mul,abs_of_nonneg (ht _)]
        apply Finset.sum_congr rfl
        intros
        ring

def plane (sigma : Term → ℤ) (l : List Term) (r : Vec) : ℤ :=
  l.foldr (fun f acc => sigma f*dotInt f.dir r+acc) 0

theorem plane_lower (r : Rays) (x : Point) (t : Fin 5 → ℚ)
    (h : ∀ j, x j=∑ i, t i*(r i j:ℚ)) (D : ℕ) (sigma : Term → ℤ) (l : List Term)
    (hs : ∀ f ∈ l, |sigma f| ≤ (D*f.weight:ℕ)) :
    (∑ i, t i*(plane sigma l (r i):ℚ)) ≤ (D:ℚ)*eval l x := by
  induction l with
  | nil => simp [plane,eval]
  | cons f l ih =>
    have sub := ih (fun f hf => hs _ (List.mem_cons_of_mem _ hf))
    have coeff : |(sigma f:ℚ)| ≤ (D:ℚ)*f.weight := by
      exact_mod_cast hs f List.mem_cons_self
    simp only [plane,eval,List.foldr_cons,Int.cast_add,Int.cast_mul,mul_add,
      Finset.sum_add_distrib] at *
    apply add_le_add _ sub
    calc
      _ = (sigma f:ℚ) * dot f.dir x := by
        rw [dot_expansion r x t h f.dir,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ |(sigma f:ℚ) * dot f.dir x| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; nlinarith only [mul_le_mul_of_nonneg_right coeff (abs_nonneg (dot f.dir x))]

theorem leaf_sound (r : Rays) (x : Point) (span : Spans r x)
    (pos neg : List Term) (D : ℕ) (hD : 0<D) (sigma : Term → ℤ)
    (hs : ∀ f ∈ pos, |sigma f| ≤ (D*f.weight:ℕ))
    (passes : ∀ i, (D:ℤ)*atRay neg (r i) ≤ plane sigma pos (r i)) :
    eval neg x ≤ eval pos x := by
  obtain ⟨t,ht,h⟩ := span
  have lower := plane_lower r x t h D sigma pos hs
  have upper := upper_at_rays r x t ht h neg
  apply (mul_le_mul_iff_right₀ (show (0:ℚ)<D by exact_mod_cast hD)).mp
  apply (mul_le_mul_of_nonneg_left upper (by positivity : (0:ℚ)≤D)).trans
  rw [Finset.mul_sum]
  apply LE.le.trans _ lower
  apply Finset.sum_le_sum
  intro i _
  have bound : (D:ℚ)*(atRay neg (r i):ℚ) ≤ (plane sigma pos (r i):ℚ) := by exact_mod_cast passes i
  calc
    _ = t i*((D:ℚ)*atRay neg (r i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (ht i)

private theorem split_one (r : Rays) (x : Point) (t : Fin 5 → ℚ)
    (ht : ∀ i, 0 ≤ t i) (hx : ∀ k, x k=∑ i, t i*(r i k:ℚ))
    (i j : Fin 5) (hne : i ≠ j) (a b g : ℕ) (ha : 0<a) (hg : 0<g)
    (mid : Vec) (edge : ∀ k, (g:ℤ)*mid k=(a:ℤ)*r i k+(b:ℤ)*r j k)
    (side : (b:ℚ)*t i ≤ (a:ℚ)*t j) : Spans (Function.update r i mid) x := by
  let d := t i/(a:ℚ)
  have pos : (0:ℚ)<a := by exact_mod_cast ha
  have da : d*(a:ℚ)=t i := div_mul_cancel₀ _ pos.ne'
  have dj : (b:ℚ)*d ≤ t j := by
    dsimp [d]
    rw [← mul_div_assoc,div_le_iff₀ pos]
    linarith only [side]
  let u (k : Fin 5) := if k=i then (g:ℚ)*d else if k=j then t j - (b:ℚ)*d else t k
  refine ⟨u,?_,?_⟩
  · intro k
    dsimp only [u]
    split
    · exact mul_nonneg (by positivity) (div_nonneg (ht i) pos.le)
    · split
      · exact sub_nonneg.mpr dj
      · exact ht k
  · intro k
    have hm : (g:ℚ)*mid k=(a:ℚ)*r i k+(b:ℚ)*r j k := by exact_mod_cast edge k
    let z := (b:ℚ)*d*(r j k:ℚ)
    have eq (l : Fin 5) : u l*((Function.update r i mid) l k:ℚ) =
        t l*(r l k:ℚ)+(if l=i then z else 0)-(if l=j then z else 0) := by
      by_cases li : l=i
      · subst l
        simp only [u,if_true,hne,if_false,sub_zero,Function.update_self]
        dsimp only [z]
        linear_combination d*hm + (r i k:ℚ)*da
      · simp only [u,li,if_false,Function.update_of_ne li,add_zero]
        split
        · rename_i eqj
          subst l
          dsimp only [z]
          ring
        · simp
    simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,add_sub_cancel_right]
    exact hx k

theorem split_covers (r : Rays) (x : Point) (span : Spans r x)
    (i j : Fin 5) (hne : i ≠ j) (a b g : ℕ) (ha : 0<a) (hb : 0<b) (hg : 0<g)
    (mid : Vec) (edge : ∀ k, (g:ℤ)*mid k=(a:ℤ)*r i k+(b:ℤ)*r j k) :
    Spans (Function.update r i mid) x ∨ Spans (Function.update r j mid) x := by
  obtain ⟨t,ht,hx⟩ := span
  rcases le_total ((b:ℚ)*t i) ((a:ℚ)*t j) with h|h
  · exact Or.inl (split_one r x t ht hx i j hne a b g ha hg mid edge h)
  · exact Or.inr (split_one r x t ht hx j i hne.symm b a g hb hg mid
      (fun k => (edge k).trans (add_comm _ _)) h)

end PascalCone

namespace PascalWindow

open Finset

noncomputable def avg {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ s : ι → Bool, (∏ i, if s i then p else 1-p)*f s

theorem total_weight (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ s : ι → Bool, ∏ i, (if s i then p else 1-p))=1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1-p)]
  simp

theorem avg_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p a : ℝ) :
    avg (ι:=ι) p (fun _ => a)=a := by
  rw [avg,← Finset.sum_mul,total_weight,one_mul]

theorem avg_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (p : ℝ)
    (f : κ → (ι → Bool) → ℝ) :
    avg p (fun s => ∑ j, f j s)=∑ j, avg p (f j) := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : ℝ) (e : α ≃ β) (f : (α → Bool) → ℝ) :
    avg p (fun s : β → Bool => f (fun i => s (e i)))=avg p f := by
  classical
  let E : (α → Bool) ≃ (β → Bool) := e.arrowCongr (Equiv.refl _)
  unfold avg
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  have ev (i : α) : E s (e i)=s i := by simp [E]
  change (∏ i, if E s i then p else 1-p)*f (fun i => E s (e i)) = _
  rw [show (fun i => E s (e i))=s from funext ev]
  congr 1
  rw [← e.prod_comp]
  simp only [ev]

theorem avg_sum_left {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : ℝ) (f : (α → Bool) → ℝ) :
    avg p (fun s : α ⊕ β → Bool => f (fun i => s (.inl i)))=avg p f := by
  classical
  unfold avg
  rw [← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fintype.prod_sum_type,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  change (∑ v : β → Bool, ((∏ i, if u i then p else 1-p) *
    (∏ j, if v j then p else 1-p))*f u) = _
  calc
    _ = ((∏ i, if u i then p else 1-p)*f u)*(∑ v : β → Bool, ∏ j, if v j then p else 1-p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros;ring
    _ = _ := by rw [total_weight,mul_one]

theorem avg_embed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : ℝ) (i : α ↪ β) (f : (α → Bool) → ℝ) :
    avg p (fun s : β → Bool => f (fun j => s (i j)))=avg p f := by
  classical
  let e₀ := Equiv.ofInjective i i.injective
  let U := ↥((Set.range i)ᶜ : Set β)
  let e := (Equiv.sumCongr e₀ (Equiv.refl U)).trans (Equiv.Set.sumCompl (Set.range i))
  have ev (a : α) : e (.inl a)=i a := rfl
  calc
    _ = avg p (fun s : α ⊕ U → Bool => f (fun j => s (.inl j))) := by
      simpa only [ev] using avg_equiv p e (fun s => f (fun j => s (.inl j)))
    _ = avg p f := avg_sum_left p f

end PascalWindow

namespace PascalWindow

open Finset OMA.S_mo_479618
open Fin.NatCast

def left4 (x : Fin 5 → ℕ) (i : Fin 4) := x i.castSucc
def right4 (x : Fin 5 → ℕ) (i : Fin 4) := x i.succ
def next4 (x : Fin 5 → ℕ) (b : Fin 4 → Bool) (i : Fin 4) :=
  combine (b i) (left4 x i) (right4 x i)

def LocalLaw (p lam : ℝ) (phi flux : (Fin 4 → ℕ) → ℝ) : Prop :=
  ∀ x : Fin 5 → ℕ, lam/2*(phi (left4 x)+phi (right4 x)) ≤
    avg p (fun b => phi (next4 x b)) + flux (left4 x)-flux (right4 x)

def window {m : ℕ} [NeZero m] (w : ℕ) (x : Fin m → ℕ) (j : Fin m) (i : Fin w) :=
  x (j+(i.val : Fin m))

noncomputable def potential {m : ℕ} [NeZero m] (f : (Fin 4 → ℕ) → ℝ) (x : Fin m → ℕ) :=
  ∑ j : Fin m, f (window 4 x j)

def cyclicNext {m : ℕ} [NeZero m] (x : Fin m → ℕ) (b : Fin m → Bool) (j : Fin m) :=
  combine (b j) (x (j-1)) (x j)

private theorem shift_sum {m : ℕ} [NeZero m] (f : Fin m → ℝ) (a : Fin m) :
    (∑ j, f (j+a))=∑ j, f j := Equiv.sum_comp (Equiv.addRight a) f

private theorem in_window {m : ℕ} [NeZero m] (hm : 4 ≤ m) (j : Fin m) :
    Function.Injective (fun i : Fin 4 => (j+1)+(i.val : Fin m)) := by
  intro a b hab
  have hc := congrArg Fin.val (add_left_cancel hab)
  apply Fin.ext
  change a.val % m = b.val % m at hc
  simpa only [Nat.mod_eq_of_lt (show a.val < m by omega),
    Nat.mod_eq_of_lt (show b.val < m by omega)] using hc

private theorem local_position {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (p : ℝ) (phi : (Fin 4 → ℕ) → ℝ) (x : Fin m → ℕ) (j : Fin m) :
    avg p (fun b => phi (window 4 (cyclicNext x b) (j+1))) =
      avg p (fun b => phi (next4 (window 5 x j) b)) := by
  let e : Fin 4 ↪ Fin m := ⟨_,in_window hm j⟩
  have eq (b : Fin m → Bool) :
      window 4 (cyclicNext x b) (j+1) =
        next4 (window 5 x j) (fun i => b (e i)) := by
    funext i
    simp only [window,cyclicNext,next4,left4,right4,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,
      Nat.cast_one]
    change combine (b (j+1+(i.val : Fin m))) _ _ = combine (b (j+1+(i.val : Fin m))) _ _
    congr 2 <;> abel
  simp_rw [eq]
  exact avg_embed p e (fun b => phi (next4 (window 5 x j) b))

theorem local_to_cycle {m : ℕ} [NeZero m] (hm : 4 ≤ m) {p lam : ℝ}
    {phi flux : (Fin 4 → ℕ) → ℝ} (law : LocalLaw p lam phi flux) (x : Fin m → ℕ) :
    lam*potential phi x ≤ avg p (fun b => potential phi (cyclicNext x b)) := by
  have r (j : Fin m) : right4 (window 5 x j)=window 4 x (j+1) := by
    funext i
    simp only [right4,window,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1;abel
  have l (j : Fin m) : left4 (window 5 x j)=window 4 x j := rfl
  have hj (j : Fin m) := law (window 5 x j)
  simp only [r,l,← local_position hm] at hj
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
  rw [← Finset.mul_sum] at all
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at all
  rw [shift_sum (fun j => phi (window 4 x j)) 1,
      shift_sum (fun j => flux (window 4 x j)) 1,add_sub_cancel_right,
      ← avg_sum] at all
  have step (b : Fin m → Bool) : (∑ j, phi (window 4 (cyclicNext x b) (j+1))) =
      potential phi (cyclicNext x b) := shift_sum (fun j => phi (window 4 (cyclicNext x b) j)) 1
  simp only [step] at all
  change lam*(∑ j, phi (window 4 x j)) ≤ _
  linarith only [all]

theorem potential_le {m : ℕ} [NeZero m] (f : (Fin 4 → ℕ) → ℝ) (c : Fin 4 → ℝ)
    (bound : ∀ z, f z ≤ ∑ i, c i*(z i:ℝ)) (x : Fin m → ℕ) :
    potential f x ≤ (∑ i, c i)*∑ j, (x j:ℝ) := by
  calc
    _ ≤ ∑ j, ∑ i, c i*(window 4 x j i:ℝ) := Finset.sum_le_sum (fun j _ => bound _)
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      exact congrArg (c i * ·) (shift_sum (fun j => (x j:ℝ)) _)

end PascalWindow

namespace PascalWindow

open Finset OMA.S_mo_479618
open Fin.NatCast
open MeasureTheory ProbabilityTheory

def padded (m : ℕ) (l : List ℕ) (j : Fin m) := l.getD j.val 0

def grow (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) := List.ofFn fun j : Fin (n+2) =>
  if j.val=0 ∨ j.val=n+1 then 1 else combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)

private theorem pad_step {n q : ℕ} (hn : n+1 ≤ q) (l : List ℕ) (len : l.length=n+1)
    (hl : l.getD 0 0=1) (hr : l.getD n 0=1) (s : Fin (q+1) → Bool) :
    padded (q+1) (grow n l (fun i => s (i.castLE (by omega)))) =
      cyclicNext (padded (q+1) l) s := by
  funext j
  rcases eq_or_ne j 0 with rfl | hne
  · have hlast : (0:Fin (q+1))-1=Fin.last q := by
      apply sub_eq_iff_eq_add.mpr
      exact (Fin.last_add_one q).symm
    simp only [padded,cyclicNext,hlast,Fin.val_last,Fin.val_zero]
    rw [List.getD_eq_default l 0 (by omega : l.length ≤ q),hl]
    change (grow n l _).getD 0 0=_
    simp [grow,List.getD_eq_getElem?_getD,combine,Nat.dist]
  · have hj : j.val ≠ 0 := by simpa using hne
    simp only [cyclicNext,padded,Fin.val_sub_one_of_ne_zero hne]
    by_cases h : j.val < n+2
    · rw [List.getD_eq_getElem _ _ (by simp only [grow,List.length_ofFn]; exact h)]
      simp only [grow,List.getElem_ofFn,Fin.castLE_mk]
      by_cases he : j.val=n+1
      · rw [if_pos (Or.inr he),he,Nat.add_one_sub_one,hr,
          List.getD_eq_default l 0 (by omega : l.length ≤ n+1)]
        cases s j <;> rfl
      · rw [if_neg (not_or_intro hj he)]
    · rw [List.getD_eq_default _ _ (by simp [grow]; omega),
          List.getD_eq_default l 0 (by omega : l.length ≤ j.val-1),
          List.getD_eq_default l 0 (by omega : l.length ≤ j.val)]
      cases s j <;> rfl

theorem pad_drift {n q : ℕ} (hq : 4 ≤ q+1) (hn : n+1 ≤ q)
    {p lam : ℝ} {phi flux : (Fin 4 → ℕ) → ℝ} (law : LocalLaw p lam phi flux)
    (l : List ℕ) (len : l.length=n+1) (hl : l.getD 0 0=1) (hr : l.getD n 0=1) :
    lam*potential phi (padded (q+1) l) ≤
      avg p (fun s => potential phi (padded (q+1) (grow n l s))) := by
  let e : Fin (n+2) ↪ Fin (q+1) := Fin.castLEEmb (by omega)
  rw [← avg_embed p e (fun s => potential phi (padded (q+1) (grow n l s)))]
  simpa only [e,Fin.castLEEmb_apply,pad_step hn l len hl hr] using
    local_to_cycle hq law (padded (q+1) l)

theorem padded_mass {m : ℕ} (l : List ℕ) (h : l.length ≤ m) :
    (∑ j : Fin m, (padded m l j : ℝ))=(l.sum : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show (∑ j : Fin (l.length+d), (padded _ l j : ℝ)) =
    ∑ j ∈ range (l.length+d), (l.getD j 0 : ℝ) from
      Fin.sum_univ_eq_sum_range (fun j => (l.getD j 0 : ℝ)) _,
    Finset.sum_range_add]
  simp only [List.getD_eq_default l 0 (Nat.le_add_right _ _),Nat.cast_zero,
    Finset.sum_const_zero,add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  have eq : List.ofFn (fun j : Fin l.length => l.getD j.val 0)=l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getD_eq_getElem l 0 hj]
  have hsum := congrArg (List.sum (α:=ℕ)) eq
  rw [Fin.sum_ofFn] at hsum
  exact_mod_cast hsum

theorem singleton_potential {q : ℕ} (hq : 4 ≤ q+1)
    (phi : (Fin 4 → ℕ) → ℝ) (c : Fin 4 → ℝ)
    (axis : ∀ z : Fin 4 → ℕ, (∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) →
      phi z=∑ i, c i*(z i:ℝ)) :
    potential phi (padded (q+1) [1])=∑ i, c i := by
  let x := padded (q+1) [1]
  have uniq (j : Fin (q+1)) (a b : Fin 4)
      (ha : window 4 x j a ≠ 0) (hb : window 4 x j b ≠ 0) : a=b := by
    have zero_of (i : Fin 4) (hi : window 4 x j i ≠ 0) : j+(i.val:Fin (q+1))=0 := by
      apply Fin.ext
      by_contra h
      have hn : (j+(i.val:Fin (q+1))).val ≠ 0 := h
      have big : [1].length ≤ (j+(i.val:Fin (q+1))).val :=
        Nat.pos_of_ne_zero hn
      exact hi (List.getD_eq_default [1] 0 big)
    have he := add_left_cancel ((zero_of a ha).trans (zero_of b hb).symm)
    have hv := congrArg Fin.val he
    change a.val % (q+1)=b.val % (q+1) at hv
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt (show a.val < q+1 by omega),
      Nat.mod_eq_of_lt (show b.val < q+1 by omega)] using hv
  change (∑ j, phi (window 4 x j))=_
  simp_rw [fun j => axis (window 4 x j) (uniq j)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  have sm := Equiv.sum_comp (Equiv.addRight (i.val:Fin (q+1))) (fun j => (x j:ℝ))
  change (∑ j, (window 4 x j i:ℝ))=(∑ j, (x j:ℝ)) at sm
  rw [sm,padded_mass [1] (by simp),List.sum_cons,List.sum_nil,add_zero,Nat.cast_one,mul_one]

theorem geometric_from_local {p lam : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hlam : 0 ≤ lam)
    {phi flux : (Fin 4 → ℕ) → ℝ} (law : LocalLaw p lam phi flux)
    (c : Fin 4 → ℝ) (hc : 0 < ∑ i, c i)
    (bound : ∀ z : Fin 4 → ℕ, phi z ≤ ∑ i, c i*(z i:ℝ))
    (axis : ∀ z : Fin 4 → ℕ, (∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) →
      phi z=∑ i, c i*(z i:ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω=true}=ENNReal.ofReal p) (N : ℕ) :
    lam^N ≤ ∫ ω, ((row (fun i => C i ω) N).sum:ℝ) ∂μ := by
  let q := N+3
  have hq : 4 ≤ q+1 := by dsimp [q]; omega
  let P (l : List ℕ) := potential phi (padded (q+1) l)
  let R (n : ℕ) (ω : Ω) := row (fun i => C i ω) n
  let V (n : ℕ) := ∫ ω, P (R n ω) ∂μ
  have intP (n : ℕ) : Integrable (fun ω => P (R n ω)) μ := DriftIntegral.integrable_row μ C hm n P
  have step (n : ℕ) (hn : n<N) : lam*V n ≤ V (n+1) := by
    let g (l l' : List ℕ) := P l' - lam*P l
    have hv := PascalDrift.transfer μ p hp hp' C hm hi h n g (by
      intro l len left right _
      have hd := pad_drift hq (show n+1 ≤ q by dsimp [q]; omega) law l len left right
      change 0 ≤ ∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p)*
        (P (grow n l s)-lam*P l)
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total_weight,one_mul]
      exact sub_nonneg.mpr hd)
    change 0 ≤ ∫ ω, P (R (n+1) ω)-lam*P (R n ω) ∂μ at hv
    rw [integral_sub (intP _) ((intP _).const_mul lam),integral_const_mul] at hv
    exact sub_nonneg.mp hv
  have base : V 0=∑ i, c i := by
    change (∫ _ : Ω, potential phi (padded (q+1) [1]) ∂μ)=_
    simp [singleton_potential hq phi c axis]
  have induction_bound (n : ℕ) (hn : n ≤ N) : (∑ i, c i)*lam^n ≤ V n := by
    induction n with
    | zero => simp [base]
    | succ n ih =>
      rw [pow_succ',← mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hlam).trans (step n (by omega))
  have comparison (ω : Ω) : P (R N ω) ≤ (∑ i, c i)*((R N ω).sum:ℝ) := by
    have a := potential_le phi c bound (padded (q+1) (R N ω))
    rw [padded_mass _ (by dsimp [R,q]; rw [DriftBoundary.row_length]; omega)] at a
    exact a
  have upper := integral_mono (intP N)
    ((DriftIntegral.integrable_row μ C hm N (fun l => (l.sum:ℝ))).const_mul (∑ i, c i)) comparison
  rw [integral_const_mul] at upper
  exact (mul_le_mul_iff_right₀ hc).mp ((induction_bound N le_rfl).trans upper)

end PascalWindow

namespace PascalWindow

open Finset

structure Feature where
  w : ℕ
  t : ℤ
  v : Fin 4 → ℤ

def form (v : Fin 4 → ℤ) (z : Fin 4 → ℕ) : ℤ := ∑ i, v i * (z i:ℤ)

def energy : List Feature → (Fin 4 → ℕ) → ℤ
  | [], _ => 0
  | f::fs, z => (f.w:ℤ)*|form f.v z| + energy fs z

def flow : List Feature → (Fin 4 → ℕ) → ℤ
  | [], _ => 0
  | f::fs, z => f.t*|form f.v z| + flow fs z

def budget : List Feature → Fin 4 → ℤ
  | [], _ => 0
  | f::fs, i => (f.w:ℤ)*|f.v i| + budget fs i

private theorem form_bound (v : Fin 4 → ℤ) (z : Fin 4 → ℕ) :
    |form v z| ≤ ∑ i, |v i| * (z i:ℤ) := by
  simpa only [form,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] using
    Finset.abs_sum_le_sum_abs (fun i => v i*(z i:ℤ)) univ

private theorem form_axis (v : Fin 4 → ℤ) (z : Fin 4 → ℕ)
    (axis : ∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) :
    |form v z| = ∑ i, |v i| * (z i:ℤ) := by
  by_cases exists_index : ∃ j, z j ≠ 0
  · obtain ⟨j,hj⟩ := exists_index
    have zero (i : Fin 4) (hi : i≠j) : z i=0 := by
      by_contra hn
      exact hi (axis i j hn hj)
    unfold form
    rw [sum_eq_single j (fun i _ hi => by simp [zero i hi]) (by simp),
      sum_eq_single j (fun i _ hi => by simp [zero i hi]) (by simp),abs_mul,
      abs_of_nonneg (Int.natCast_nonneg _)]
  · push_neg at exists_index
    simp [form,exists_index]

theorem energy_bound_int (fs : List Feature) (z : Fin 4 → ℕ) :
    energy fs z ≤ ∑ i, budget fs i * (z i:ℤ) := by
  induction fs with
  | nil => simp [energy,budget]
  | cons f fs ih =>
    simp only [energy,budget,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (form_bound f.v z) (Int.natCast_nonneg _)) ih

theorem energy_axis_int (fs : List Feature) (z : Fin 4 → ℕ)
    (axis : ∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) :
    energy fs z = ∑ i, budget fs i * (z i:ℤ) := by
  induction fs with
  | nil => simp [energy,budget]
  | cons f fs ih =>
    simp only [energy,budget,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
      ih,form_axis f.v z axis]

end PascalWindow

namespace PascalWindow

open Finset OMA.S_mo_479618

def heads (s : Fin 4 → Bool) := (univ.filter (fun i => s i=true)).card

def numerator (k h : ℕ) : ℕ := h.choose k * 41^(h-k) * 159^(4-h)
def denominator (k : ℕ) : ℕ := Nat.choose 4 k * 200^(4-k)

def CoefficientLaw (phi flux : (Fin 4 → ℕ) → ℤ) (k : ℕ) : Prop :=
  ∀ x : Fin 5 → ℕ,
    10001*(phi (left4 x)+phi (right4 x))*(denominator k:ℤ) ≤
    20000*((∑ s : Fin 4 → Bool, (numerator k (heads s):ℤ)*phi (next4 x s))+
      (flux (left4 x)-flux (right4 x))*(denominator k:ℤ))

private theorem bernstein_weight (a b : ℝ) (h : ℕ) (hh : h ≤ 4) :
    (41*a+b)^h*(159*a)^(4-h) =
    ∑ k : Fin 5, (a^(4-k.val)*b^k.val)*(numerator k.val h:ℝ) := by
  interval_cases h <;> norm_num [Fin.sum_univ_succ,numerator,Nat.choose] <;> ring

private theorem bernstein_one (a b : ℝ) :
    (200*a+b)^4=∑ k : Fin 5, (a^(4-k.val)*b^k.val)*(denominator k.val:ℝ) := by
  norm_num [Fin.sum_univ_succ,denominator,Nat.choose]
  ring

theorem combine_coefficients {phi flux : (Fin 4 → ℕ) → ℤ}
    (coeff : ∀ k : Fin 5, CoefficientLaw phi flux k.val)
    {p : ℝ} (hp : 41/200 ≤ p) (hp' : p ≤ 1) :
    LocalLaw p (10001/10000) (fun z => (phi z:ℝ)) (fun z => (flux z:ℝ)) := by
  let a := (1-p)/159
  let b := (200*p-41)/159
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : 200*a+b=1 := by dsimp [a,b]; ring
  let t (k : Fin 5) := a^(4-k.val)*b^k.val
  have total : (∑ k, t k*(denominator k.val:ℝ))=1 := by
    rw [← bernstein_one,hab,one_pow]
  have wt (s : Fin 4 → Bool) :
      (∏ i, if s i then p else 1-p) = ∑ k, t k*(numerator k.val (heads s):ℝ) := by
    rw [← bernstein_weight a b _ (show heads s ≤ 4 by
      simpa [heads] using (Finset.card_filter_le (s:=univ) (p:=fun i => s i=true)))]
    have w (i : Fin 4) : (if s i then p else 1-p) =
        (if s i then 41*a+b else 1)*(if s i then 1 else 159*a) := by
      cases s i <;> simp [a,b] <;> ring
    simp only [w,Finset.prod_mul_distrib,Finset.prod_ite,Finset.prod_const_one,
      Finset.prod_const,one_mul,mul_one]
    congr 2
    have ec := Finset.card_filter_add_card_filter_not (s:=univ) (p:=fun i => s i=true)
    change _ + _=4 at ec
    have nfalse : (univ.filter (fun i => ¬s i=true)).card = 4-heads s := by
      unfold heads
      omega
    rw [nfalse,mul_pow]
  intro x
  let u := (phi (left4 x):ℝ)+(phi (right4 x):ℝ)
  let v := (flux (left4 x):ℝ)-(flux (right4 x):ℝ)
  let z (s : Fin 4 → Bool) := (phi (next4 x s):ℝ)
  have single (k : Fin 5) :
      t k*(denominator k.val:ℝ)*(10001*u) ≤
      20000*((∑ s, (t k*(numerator k.val (heads s):ℝ))*z s) + t k*(denominator k.val:ℝ)*v) := by
    have hv : 10001*u*(denominator k.val:ℝ) ≤
        20000*((∑ s, (numerator k.val (heads s):ℝ)*z s)+v*(denominator k.val:ℝ)) := by
      dsimp only [u,v,z]
      exact_mod_cast (coeff k x)
    have ht : 0 ≤ t k := mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)
    simp_rw [mul_assoc (t k) _ (z _)]
    rw [← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hv ht]
  have all := Finset.sum_le_sum (s:=univ) (fun k _ => single k)
  rw [← Finset.sum_mul,total,one_mul,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_mul,total,one_mul,Finset.sum_comm] at all
  simp_rw [← Finset.sum_mul,← wt] at all
  change 10001 / 10000 / 2 * u ≤ (∑ s, (∏ i, if s i then p else 1-p)*z s) +
    (flux (left4 x):ℝ) - (flux (right4 x):ℝ)
  dsimp only [v] at all
  linarith only [all]

end PascalWindow

namespace PascalCertificate

open PascalWindow Finset

def features : List Feature :=
  [⟨129945,12173,![0,0,0,1]⟩,
   ⟨29916,130,![0,1,-2,-2]⟩,
   ⟨95795,0,![0,1,-2,1]⟩,
   ⟨67028,0,![0,1,-1,-1]⟩,
   ⟨29130,0,![0,1,-1,1]⟩,
   ⟨145230,0,![0,1,0,-1]⟩,
   ⟨31433,0,![0,1,1,-1]⟩,
   ⟨6350,0,![0,1,2,-2]⟩,
   ⟨144534,0,![0,1,2,-1]⟩,
   ⟨26838,0,![1,-2,-1,-1]⟩,
   ⟨144534,0,![1,-2,-1,0]⟩,
   ⟨17652,0,![1,-2,-1,2]⟩,
   ⟨41428,0,![1,-2,0,-2]⟩,
   ⟨27280,0,![1,-2,0,-1]⟩,
   ⟨16822,0,![1,-2,0,2]⟩,
   ⟨66269,0,![1,-2,1,-1]⟩,
   ⟨95795,0,![1,-2,1,0]⟩,
   ⟨44846,0,![1,-2,1,1]⟩,
   ⟨5488,0,![1,-2,2,-2]⟩,
   ⟨14270,0,![1,-2,2,2]⟩,
   ⟨31433,0,![1,-1,-1,0]⟩,
   ⟨78316,0,![1,-1,-1,1]⟩,
   ⟨127514,0,![1,-1,1,-1]⟩,
   ⟨29130,0,![1,-1,1,0]⟩,
   ⟨405,0,![1,-1,1,1]⟩,
   ⟨66269,0,![1,-1,2,-1]⟩,
   ⟨42453,0,![1,-1,2,1]⟩,
   ⟨145230,0,![1,0,-1,0]⟩,
   ⟨129945,-12173,![1,0,0,0]⟩,
   ⟨27280,0,![1,0,2,-1]⟩,
   ⟨18251,0,![1,1,-2,-2]⟩,
   ⟨44846,0,![1,1,-2,1]⟩,
   ⟨53236,0,![1,1,-2,2]⟩,
   ⟨67028,0,![1,1,-1,0]⟩,
   ⟨405,0,![1,1,-1,1]⟩,
   ⟨39153,0,![1,1,2,-2]⟩,
   ⟨26838,0,![1,1,2,-1]⟩,
   ⟨37284,0,![1,2,-2,2]⟩,
   ⟨42453,0,![1,2,-1,1]⟩,
   ⟨33887,0,![1,2,0,-2]⟩,
   ⟨39153,0,![2,-2,-1,-1]⟩,
   ⟨6350,0,![2,-2,-1,0]⟩,
   ⟨53236,0,![2,-2,1,1]⟩,
   ⟨5488,0,![2,-2,2,-1]⟩,
   ⟨37284,0,![2,-2,2,1]⟩,
   ⟨17652,0,![2,-1,-2,1]⟩,
   ⟨33887,0,![2,0,-2,-1]⟩,
   ⟨16822,0,![2,0,-2,1]⟩,
   ⟨41428,0,![2,0,2,-1]⟩,
   ⟨14270,0,![2,2,-2,1]⟩,
   ⟨18251,0,![2,2,-1,-1]⟩,
   ⟨29916,-130,![2,2,-1,0]⟩]

theorem initial_mass : (∑ i, budget features i) = 9999970 := by
  rw [Fin.sum_univ_four]
  decide

theorem sufficient (coeff : ∀ k : Fin 5, CoefficientLaw (energy features) (flow features) k.val) :
    OMA.R_mo_479618_R2.H3 := by
  intro Ω _ μ _ p C hp hp' hm hi h n
  let c (i : Fin 4) := (budget features i:ℝ)
  have hc : 0 < ∑ i, c i := by
    have hn : (0:ℤ) < ∑ i, budget features i := by rw [initial_mass]; decide
    dsimp [c]
    exact_mod_cast hn
  have lower := geometric_from_local (by linarith only [hp] : 0 ≤ p) hp' (by norm_num)
    (combine_coefficients coeff hp hp') c hc (fun z => by
      dsimp only [c]
      exact_mod_cast energy_bound_int features z) (fun z hz => by
      dsimp only [c]
      exact_mod_cast energy_axis_int features z hz) μ C hm hi h n
  linarith only [lower, show (0:ℝ) ≤ (10001/10000:ℝ)^n by positivity]

end PascalCertificate

namespace PascalForms

open Finset PascalWindow PascalCone OMA.S_mo_479618

def orderRays (rank : Fin 5 → Fin 5) : Rays :=
  fun i j => if rank j ≤ i then 1 else 0

theorem sorted_parent (x : Fin 5 → ℕ) : ∃ rank : Equiv.Perm (Fin 5),
    (∀ i j, rank i ≤ rank j → x j ≤ x i) ∧ Spans (orderRays rank) (fun i => (x i:ℚ)) := by
  let o := Tuple.sort (fun i => OrderDual.toDual (x i))
  let y (i : Fin 5) := (x (o i):ℚ)
  have desc (i j : Fin 5) (h : i ≤ j) : x (o j) ≤ x (o i) :=
    Tuple.monotone_sort (fun i => OrderDual.toDual (x i)) h
  refine ⟨o.symm,?_,?_⟩
  · intro i j h
    simpa using desc _ _ h
  · let t : Point := ![y 0-y 1,y 1-y 2,y 2-y 3,y 3-y 4,y 4]
    refine ⟨t,?_,?_⟩
    · intro i
      fin_cases i <;> simp [t,y] <;> exact_mod_cast desc _ _ (by decide)
    · intro j
      obtain ⟨i,rfl⟩ := o.surjective j
      change y i=∑ k, t k*((if o.symm (o i) ≤ k then 1 else 0 : ℤ):ℚ)
      rw [o.symm_apply_apply]
      fin_cases i <;> norm_num [Fin.sum_univ_succ,t,Fin.le_def,Fin.val_succ] <;> ring_nf <;> rfl

def parentV (j : Fin 5) : Vec := fun k => if k=j then 1 else 0

def childV (rank : Fin 5 → Fin 5) (s : Fin 4 → Bool) (i : Fin 4) : Vec :=
  if s i then parentV i.castSucc + parentV i.succ
  else if rank i.castSucc ≤ rank i.succ then parentV i.castSucc - parentV i.succ
  else parentV i.succ - parentV i.castSucc

theorem dot_parent (x : Point) (j : Fin 5) : dot (parentV j) x=x j := by
  simp [dot,parentV,ite_mul]

theorem dot_add (a b : Vec) (x : Point) : dot (a+b) x=dot a x+dot b x := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_sub (a b : Vec) (x : Point) : dot (a-b) x=dot a x-dot b x := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem child_linear (rank : Fin 5 → Fin 5) (x : Fin 5 → ℕ)
    (hx : ∀ i j, rank i ≤ rank j → x j ≤ x i) (s : Fin 4 → Bool) (i : Fin 4) :
    dot (childV rank s i) (fun j => (x j:ℚ))=(next4 x s i:ℚ) := by
  simp only [childV,next4,combine,left4,right4]
  cases s i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · split
    · rename_i h
      rw [dot_sub,dot_parent,dot_parent,Nat.dist_eq_sub_of_le_right (hx _ _ h),
        Nat.cast_sub (hx _ _ h)]
    · rename_i h
      have le := hx _ _ (le_of_not_ge h)
      rw [dot_sub,dot_parent,dot_parent,Nat.dist_eq_sub_of_le le,Nat.cast_sub le]
  · simp [dot_add,dot_parent]

def compose (v : Fin 4 → ℤ) (inputs : Fin 4 → Vec) : Vec :=
  fun k => ∑ i, v i * inputs i k

theorem compose_dot (v : Fin 4 → ℤ) (inputs : Fin 4 → Vec) (x : Point) :
    dot (compose v inputs) x=∑ i, (v i:ℚ)*dot (inputs i) x := by
  simp only [dot,compose,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem form_linear (v : Fin 4 → ℤ) (inputs : Fin 4 → Vec) (x : Point) (z : Fin 4 → ℕ)
    (hz : ∀ i, dot (inputs i) x=(z i:ℚ)) :
    dot (compose v inputs) x=(form v z:ℚ) := by
  simp [compose_dot,hz,form]

end PascalForms

namespace PascalCone

open Finset

structure Signed where
  weight : ℤ
  dir : Vec

def single (f : Signed) (x : Point) : ℚ := (f.weight:ℚ)*|dot f.dir x|
def signedEval (l : List Signed) (x : Point) : ℚ := (l.map (single · x)).sum

theorem signed_cons (f : Signed) (l : List Signed) (x : Point) :
    signedEval (f::l) x=single f x+signedEval l x := rfl

def commonScale (v : Vec) : ℤ :=
  let a := [v 0,v 1,v 2,v 3,v 4]
  let g := a.foldl (fun g z => Nat.gcd g z.natAbs) 0
  let first := (a.find? (fun z => z != 0)).getD 0
  if first<0 then -(g:ℤ) else g

def normalized (f : Signed) : Signed :=
  let c := commonScale f.dir
  let d := fun i => f.dir i / c
  if ∀ i, c*d i=f.dir i then ⟨f.weight*|c|,d⟩ else f

theorem normalized_sound (f : Signed) (x : Point) : single (normalized f) x=single f x := by
  unfold normalized
  dsimp only
  split
  · rename_i h
    generalize hc : commonScale f.dir=c at *
    let d : Vec := fun i => f.dir i/c
    have hd : dot f.dir x=(c:ℚ)*dot d x := by
      simp only [dot,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have val : (c:ℚ)*(d i:ℚ)=(f.dir i:ℚ) := by exact_mod_cast h i
      rw [← mul_assoc,val]
    change ((f.weight * |c|:ℤ):ℚ)*|dot d x|=(f.weight:ℚ)*|dot f.dir x|
    rw [hd,abs_mul,Int.cast_mul,Int.cast_abs,mul_assoc]
  · rfl

def directionKey (v : Vec) : ℤ :=
  (((v 0*9+v 1)*9+v 2)*9+v 3)*9+v 4

def joinHead (f : Signed) : List Signed → List Signed
  | [] => [f]
  | g::tail =>
    if f.dir=g.dir then ⟨f.weight+g.weight,g.dir⟩::tail
    else f::g::tail

theorem join_sound (f : Signed) (l : List Signed) (x : Point) :
    signedEval (joinHead f l) x=single f x + signedEval l x := by
  cases l with
  | nil => rfl
  | cons g tail =>
    simp only [joinHead]
    split
    · rename_i eq
      simp only [signed_cons,single,eq,Int.cast_add,add_mul,add_assoc]
    · rfl

def prepare : List Signed → List Signed
  | [] => []
  | f::l => if f.weight=0 then prepare l else normalized f::prepare l

theorem prepare_sound (l : List Signed) (x : Point) : signedEval (prepare l) x=signedEval l x := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [prepare,signed_cons]
    split
    · rename_i h
      simp [single,h,ih]
    · rw [signed_cons,normalized_sound,ih]

def mergeRuns : ℕ → List Signed → List Signed → List Signed
  | 0, l, r => l++r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, f::l, g::r =>
    if directionKey f.dir ≤ directionKey g.dir then f::mergeRuns n l (g::r)
    else g::mergeRuns n (f::l) r

theorem merge_perm (n : ℕ) (l r : List Signed) : (mergeRuns n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => simp [mergeRuns]
    | cons f l =>
      cases r with
      | nil => simp [mergeRuns]
      | cons g r =>
        simp only [mergeRuns]
        split
        · exact (ih l (g::r)).cons f
        · exact ((ih (f::l) r).cons g).trans (List.perm_middle.symm)

def pairRuns : List (List Signed) → List (List Signed)
  | a::b::s => mergeRuns (a.length+b.length) a b :: pairRuns s
  | rest => rest

theorem pair_perm : ∀ s : List (List Signed), (pairRuns s).flatten.Perm s.flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a::b::s => by
    simpa only [pairRuns,List.flatten_cons,List.append_assoc] using
      (merge_perm (a.length+b.length) a b).append (pair_perm s)

def passes : ℕ → List (List Signed) → List (List Signed)
  | 0, s => s
  | n+1, s => passes n (pairRuns s)

theorem passes_perm (n : ℕ) (s : List (List Signed)) : (passes n s).flatten.Perm s.flatten := by
  induction n generalizing s with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (ih (pairRuns s)).trans (pair_perm s)

def collect (l : List Signed) : List Signed :=
  (passes 11 ((prepare l).map (fun f => [f]))).flatten.foldr joinHead []

theorem collect_sound (l : List Signed) (x : Point) : signedEval (collect l) x=signedEval l x := by
  have fold (s : List Signed) : signedEval (s.foldr joinHead []) x=signedEval s x := by
    induction s with
    | nil => rfl
    | cons f s ih => rw [List.foldr_cons,join_sound,ih,signed_cons]
  rw [collect,fold,← prepare_sound l x]
  have p := passes_perm 11 ((prepare l).map (fun f => [f]))
  simpa [signedEval,Function.comp_def] using (p.map (single · x)).sum_eq

def sides : List Signed → ℕ → ℕ → List Term × List Term
  | [], _, _ => ([],[])
  | f::l, i, j =>
    if 0<f.weight then
      let tail := sides l (i+1) j
      (⟨f.weight.toNat,f.dir,i⟩::tail.1,tail.2)
    else if f.weight<0 then
      let tail := sides l i (j+1)
      (tail.1,⟨(-f.weight).toNat,f.dir,j⟩::tail.2)
    else sides l i j

theorem sides_sound (l : List Signed) (x : Point) (i j : ℕ) :
    signedEval l x=eval (sides l i j).1 x-eval (sides l i j).2 x := by
  induction l generalizing i j with
  | nil => simp [signedEval,sides,eval]
  | cons f l ih =>
    simp only [signed_cons,sides]
    split
    · rename_i h
      rw [ih (i+1) j]
      change (f.weight:ℚ)*|dot f.dir x|+(_-_) =
        (f.weight.toNat:ℚ)*|dot f.dir x|+_-_
      have cast : (f.weight.toNat:ℚ)=f.weight := by exact_mod_cast Int.toNat_of_nonneg h.le
      simp only [cast,eval]
      ring
    · split
      · rename_i h
        rw [ih i (j+1)]
        change (f.weight:ℚ)*|dot f.dir x|+(_-_) =
          _-(((-f.weight).toNat:ℚ)*|dot f.dir x|+_)
        have cast : ((-f.weight).toNat:ℚ)=(-f.weight:ℤ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -f.weight)
        simp only [cast,Int.cast_neg,eval]
        ring
      · have zero : f.weight=0 := by omega
        simp [single,zero,ih i j]

end PascalCone

namespace PascalForms

open Finset PascalWindow PascalCone

def coins (m : Fin 16) (i : Fin 4) := m.val.testBit i.val

private theorem coin_bij : Function.Bijective coins := by decide

theorem coin_sum (f : (Fin 4 → Bool) → ℚ) :
    (∑ m : Fin 16, f (coins m))=∑ s, f s :=
  Equiv.sum_comp (Equiv.ofBijective coins coin_bij) f

def family (fs : List Feature) (a b : ℤ) (u : Fin 4 → Vec) : List Signed :=
  fs.map fun f => ⟨a*(f.w:ℤ)+b*f.t,compose f.v u⟩

theorem family_sound (fs : List Feature) (a b : ℤ) (u : Fin 4 → Vec) (x : Point)
    (z : Fin 4 → ℕ) (hz : ∀ i, dot (u i) x=(z i:ℚ)) :
    signedEval (family fs a b u) x=(a:ℚ)*energy fs z+(b:ℚ)*flow fs z := by
  induction fs with
  | nil => simp [signedEval,family,energy,flow]
  | cons f fs ih =>
    change single _ x+signedEval (family fs a b u) x=_
    rw [ih]
    simp only [single,form_linear f.v u x z hz,energy,flow,Int.cast_add,
      Int.cast_mul,Int.cast_abs,Int.cast_natCast]
    ring

theorem signed_append (a b : List Signed) (x : Point) :
    signedEval (a++b) x = signedEval a x+signedEval b x := by
  simp [signedEval]

theorem signed_flatten (l : List (List Signed)) (x : Point) :
    signedEval l.flatten x=(l.map (fun c => signedEval c x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatten_cons,List.map_cons,List.sum_cons,signed_append,ih]

def raw (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) : List Signed :=
  let d : ℤ := denominator k
  family fs (-10001*d) (20000*d) (fun i => parentV i.castSucc) ++
  family fs (-10001*d) (-20000*d) (fun i => parentV i.succ) ++
  (List.ofFn fun m : Fin 16 => family fs (20000*(numerator k (heads (coins m)):ℤ)) 0
    (childV rank (coins m))).flatten

theorem raw_sound (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) (x : Fin 5 → ℕ)
    (hx : ∀ i j, rank i ≤ rank j → x j ≤ x i) :
    signedEval (raw fs k rank) (fun i => (x i:ℚ)) =
    ((20000*((∑ s : Fin 4 → Bool, (numerator k (heads s):ℤ)*energy fs (next4 x s))+
      (flow fs (left4 x)-flow fs (right4 x))*(denominator k:ℤ))-
      10001*(energy fs (left4 x)+energy fs (right4 x))*(denominator k:ℤ):ℤ):ℚ) := by
  let X : Point := fun i => (x i:ℚ)
  have left (i : Fin 4) : dot (parentV i.castSucc) X = (left4 x i:ℚ) := dot_parent X _
  have right (i : Fin 4) : dot (parentV i.succ) X = (right4 x i:ℚ) := dot_parent X _
  have child (s : Fin 4 → Bool) (i : Fin 4) : dot (childV rank s i) X=(next4 x s i:ℚ) :=
    child_linear rank x hx s i
  change signedEval (raw fs k rank) X=_
  simp only [raw,signed_append,signed_flatten,← List.ofFn_comp',Fin.sum_ofFn]
  rw [family_sound fs _ _ _ X _ left,family_sound fs _ _ _ X _ right]
  simp only [family_sound fs _ _ _ X _ (child _),
    Int.cast_zero,zero_mul,add_zero,Int.cast_sub,Int.cast_sum,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_neg,Int.cast_ofNat]
  simp_rw [mul_assoc (20000:ℚ)]
  rw [← Finset.mul_sum,coin_sum (fun s => (numerator k (heads s):ℚ)*(energy fs (next4 x s):ℚ))]
  ring

def system (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) :=
  sides (collect (raw fs k rank)) 0 0

theorem coefficient_of_cones (fs : List Feature) (k : ℕ)
    (all : ∀ rank : Equiv.Perm (Fin 5), ∀ X : Point, Spans (orderRays rank) X →
      eval (system fs k rank).2 X ≤ eval (system fs k rank).1 X) :
    CoefficientLaw (energy fs) (flow fs) k := by
  intro x
  obtain ⟨rank,hx,span⟩ := sorted_parent x
  let X : Point := fun i => (x i:ℚ)
  have h := all rank X span
  have non : 0 ≤ signedEval (raw fs k rank) X := by
    rw [← collect_sound,sides_sound _ _ 0 0]
    exact sub_nonneg.mpr h
  rw [raw_sound fs k rank x hx] at non
  exact sub_nonneg.mp (by exact_mod_cast non)

end PascalForms

namespace PascalForms

open Finset PascalWindow PascalCone

def leftSlope (rank : Fin 5 → Fin 5) (s : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  if s i then 1 else if rank i.castSucc ≤ rank i.succ then 1 else -1

def rightSlope (rank : Fin 5 → Fin 5) (s : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  if s i then 1 else if rank i.castSucc ≤ rank i.succ then -1 else 1

theorem child_as_slopes (rank : Fin 5 → Fin 5) (s : Fin 4 → Bool) (i : Fin 4) (j : Fin 5) :
    childV rank s i j=leftSlope rank s i * parentV i.castSucc j+
      rightSlope rank s i * parentV i.succ j := by
  cases hc : s i <;> by_cases hr : rank i.castSucc ≤ rank i.succ <;>
    simp [childV,leftSlope,rightSlope,hc,hr,sub_eq_add_neg,add_comm]

def pairDir (a b v : Fin 4 → ℤ) : Vec :=
  ![v 0*a 0,v 0*b 0+v 1*a 1,v 1*b 1+v 2*a 2,v 2*b 2+v 3*a 3,v 3*b 3]

private def units : Fin 5 → Vec :=
  ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]]
private theorem parent_units : ∀ i j, parentV i j=units i j := by decide +kernel

private theorem pair_expand (a b v : Fin 4 → ℤ) :
    compose v (fun i j => a i*parentV i.castSucc j + b i*parentV i.succ j)=pairDir a b v := by
  funext j
  simp only [compose,Fin.sum_univ_four,parent_units]
  fin_cases j <;> simp [units,pairDir]

theorem child_dir (rank : Fin 5 → Fin 5) (s : Fin 4 → Bool) (v : Fin 4 → ℤ) :
    compose v (childV rank s)=pairDir (leftSlope rank s) (rightSlope rank s) v := by
  rw [← pair_expand]
  congr 1
  funext i j
  exact child_as_slopes rank s i j

def oldLeft (v : Fin 4 → ℤ) : Vec := ![v 0,v 1,v 2,v 3,0]
def oldRight (v : Fin 4 → ℤ) : Vec := ![0,v 0,v 1,v 2,v 3]

theorem left_dir (v : Fin 4 → ℤ) :
    compose v (fun i => parentV i.castSucc)=oldLeft v := by
  funext j
  simp only [compose, Fin.sum_univ_four,parent_units]
  fin_cases j <;> simp [oldLeft,units]

theorem right_dir (v : Fin 4 → ℤ) :
    compose v (fun i => parentV i.succ)=oldRight v := by
  funext j
  simp only [compose, Fin.sum_univ_four,parent_units]
  fin_cases j <;> simp [oldRight,units]

def makeTerms (fs : List Feature) (a b : ℤ) (dir : (Fin 4 → ℤ) → Vec) : List Signed :=
  if a=0 ∧ b=0 then [] else fs.map fun f => ⟨a*f.w+b*f.t,dir f.v⟩

theorem make_sound (fs : List Feature) (a b : ℤ) (dir : (Fin 4 → ℤ) → Vec)
    (inputs : Fin 4 → Vec) (h : ∀ v, compose v inputs=dir v) (x : Point) :
    signedEval (makeTerms fs a b dir) x=signedEval (family fs a b inputs) x := by
  unfold makeTerms family
  split
  · rename_i hh
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      change 0=single _ x+signedEval (fs.map _) x
      rw [← ih]
      simp [single,hh.1,hh.2,signedEval]
  · simp only [h]

def directRaw (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) : List Signed :=
  let d : ℤ := denominator k
  makeTerms fs (-10001*d) (20000*d) oldLeft ++ makeTerms fs (-10001*d) (-20000*d) oldRight ++
  (List.ofFn fun m : Fin 16 => makeTerms fs (20000*(numerator k (heads (coins m)):ℤ)) 0
    (pairDir (leftSlope rank (coins m)) (rightSlope rank (coins m)))).flatten

theorem direct_sound (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) (x : Point) :
    signedEval (directRaw fs k rank) x=signedEval (raw fs k rank) x := by
  simp only [directRaw,raw,signed_append,signed_flatten,← List.ofFn_comp',Fin.sum_ofFn]
  simp only [make_sound fs _ _ _ _ left_dir,make_sound fs _ _ _ _ right_dir,
    make_sound fs _ _ _ _ (child_dir rank _)]

end PascalForms

namespace PascalKeys

open PascalCone PascalForms PascalWindow Finset

abbrev Entry := ℕ × ℤ

def vector (k : ℕ) : Vec :=
  ![Int.ofNat (k/6561%9)-4,Int.ofNat (k/729%9)-4,Int.ofNat (k/81%9)-4,
    Int.ofNat (k/9%9)-4,Int.ofNat (k%9)-4]

def key (v : Vec) (c : ℤ) : ℕ := (directionKey v/c+29524).toNat%65536

def encode (f : Signed) : Entry :=
  let c := commonScale f.dir
  (key f.dir c,f.weight*|c|)

def fits (f : Signed) := decide (f.weight=0 ∨
  ∀ i, commonScale f.dir*vector (encode f).1 i=f.dir i)

def val (h : ℕ → ℚ) (l : List Entry) : ℚ := (l.map (fun e => (e.2:ℚ)*h e.1)).sum

theorem append_val (h : ℕ → ℚ) (a b : List Entry) : val h (a++b)=val h a+val h b := by
  simp [val]

def readEntry (e : Entry) : Signed := ⟨e.2,vector e.1⟩

theorem encoded_sound (f : Signed) (x : Point) (ok : fits f=true) :
    single (readEntry (encode f)) x=single f x := by
  rcases of_decide_eq_true ok with hz|hv
  · simp [single,readEntry,encode,hz]
  · let c := commonScale f.dir
    let v := vector (encode f).1
    have eq : dot f.dir x=(c:ℚ)*dot v x := by
      simp only [dot,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc]
      exact congrArg (· * x i) (show (f.dir i:ℚ)=(c:ℚ)*v i by exact_mod_cast (hv i).symm)
    change ((f.weight*|c|:ℤ):ℚ)*|dot v x|=(f.weight:ℚ)*|dot f.dir x|
    rw [eq,abs_mul,Int.cast_mul,Int.cast_abs,mul_assoc]

inductive Trie where
  | empty
  | one (w : ℤ)
  | branch (left right : Trie)

def weight : Trie → ℤ | .one w => w | _ => 0
def kids : Trie → Trie × Trie | .branch l r => (l,r) | _ => (.empty,.empty)

def insertKey : ℕ → ℕ → ℤ → Trie → Trie
  | 0, _, w, t => .one (w+weight t)
  | n+1, k, w, t =>
    let lr := kids t
    if k<2^n then .branch (insertKey n k w lr.1) lr.2
    else .branch lr.1 (insertKey n (k-2^n) w lr.2)

def entries : ℕ → ℕ → Trie → List Entry
  | 0, b, .one w => [(b,w)]
  | n+1, b, .branch l r => entries n b l++entries n (b+2^n) r
  | _, _, _ => []

theorem entries_zero (h : ℕ → ℚ) (b : ℕ) (t : Trie) :
    val h (entries 0 b t)=(weight t:ℚ)*h b := by
  cases t <;> simp [weight,entries,val]

theorem entries_next (h : ℕ → ℚ) (n b : ℕ) (t : Trie) :
    val h (entries (n+1) b t)=val h (entries n b (kids t).1)+val h (entries n (b+2^n) (kids t).2) := by
  cases t <;> simp [entries,kids,val]

theorem insert_sound (h : ℕ → ℚ) (n b k : ℕ) (w : ℤ) (t : Trie) (hk : k<2^n) :
    val h (entries n b (insertKey n k w t))=(w:ℚ)*h (b+k)+val h (entries n b t) := by
  induction n generalizing b k t with
  | zero =>
    have eq : k=0 := by simpa using hk
    simp [insertKey,entries_zero,weight,eq,add_mul]
  | succ n ih =>
    rw [insertKey,entries_next h n b t]
    split
    · rename_i lt
      rw [entries,append_val,ih _ _ _ lt,add_assoc]
    · rename_i ge
      have bound : k-2^n<2^n := by rw [pow_succ] at hk; omega
      rw [entries,append_val,ih _ _ _ bound]
      rw [show b+2^n+(k-2^n)=b+k by omega,add_left_comm]

def makeTrie : List Entry → Trie
  | [] => .empty
  | (k,w)::l => if w=0 then makeTrie l else insertKey 16 k w (makeTrie l)

theorem trie_sound (h : ℕ → ℚ) (l : List Entry) (bounds : ∀ e ∈ l, e.1<65536) :
    val h (entries 16 0 (makeTrie l))=val h l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k,w⟩ := e
    have tail := ih (fun e he => bounds e (List.mem_cons_of_mem _ he))
    have small : k<2^16 := bounds _ List.mem_cons_self
    rw [makeTrie]
    split
    · rename_i hz
      rw [tail]
      simp [hz,val]
    · rw [insert_sound h 16 0 k w _ small,zero_add,tail]
      rfl

def table (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) : List Entry :=
  entries 16 0 (makeTrie ((directRaw fs k rank).map encode))

def valid (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) := (directRaw fs k rank).all fits

theorem table_sound (fs : List Feature) (k : ℕ) (rank : Fin 5 → Fin 5) (x : Point)
    (ok : valid fs k rank=true) :
    signedEval ((table fs k rank).map readEntry) x=signedEval (raw fs k rank) x := by
  let h (n : ℕ) := |dot (vector n) x|
  have read (l : List Entry) : signedEval (l.map readEntry) x=val h l := by
    simp [signedEval,val,h,readEntry,single,List.map_map,Function.comp_def]
  rw [read,table,trie_sound]
  · rw [← direct_sound fs k rank x]
    unfold valid at ok
    rw [← read]
    unfold signedEval
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro f hf
    exact encoded_sound f x (List.all_eq_true.mp ok f hf)
  · intro e he
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
    exact Nat.mod_lt _ (by decide : 0<65536)

end PascalKeys

namespace PascalCone

def selected (d mask : ℕ) (extra : List (ℕ × ℤ)) (i : ℕ) : ℤ :=
  match extra.lookup i with
  | some n => max (-(d:ℤ)) (min d n)
  | none => if mask.testBit i then d else -(d:ℤ)

theorem selected_bound (d mask : ℕ) (extra : List (ℕ × ℤ)) (i : ℕ) :
    |selected d mask extra i| ≤ (d:ℤ) := by
  unfold selected
  split
  · apply abs_le.mpr
    constructor
    · exact le_max_left _ _
    · exact max_le (by omega) (min_le_left _ _)
  · split <;> simp

def weightPlane (d mask : ℕ) (extra : List (ℕ × ℤ)) (f : Term) : ℤ :=
  selected d mask extra f.label*(f.weight:ℤ)

def middle (r : Rays) (i j : Fin 5) (a b g : ℕ) : Vec :=
  fun k => ((a:ℤ)*r i k+(b:ℤ)*r j k)/(g:ℤ)

inductive Certificate where
  | leaf (d mask : ℕ) (extra : List (ℕ × ℤ))
  | split (i j : Fin 5) (a b g : ℕ) (left right : Certificate)

def check (pos neg : List Term) : Certificate → Rays → Bool
  | .leaf d mask extra, r =>
    decide (0<d ∧ ∀ i, (d:ℤ)*atRay neg (r i) ≤ plane (weightPlane d mask extra) pos (r i))
  | .split i j a b g left right, r =>
    let mid := middle r i j a b g
    decide (i≠j ∧ 0<a ∧ 0<b ∧ 0<g ∧ ∀ k, (g:ℤ)*mid k=(a:ℤ)*r i k+(b:ℤ)*r j k)
      && check pos neg left (Function.update r i mid)
      && check pos neg right (Function.update r j mid)

theorem check_sound (pos neg : List Term) (tree : Certificate) (r : Rays)
    (pass : check pos neg tree r=true) (x : Point) (span : Spans r x) : eval neg x ≤ eval pos x := by
  induction tree generalizing r with
  | leaf d mask extra =>
    simp only [check,decide_eq_true_eq] at pass
    apply leaf_sound r x span pos neg d pass.1 (weightPlane d mask extra) _ pass.2
    intro f _
    rw [weightPlane,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (selected_bound d mask extra f.label) (Int.natCast_nonneg _)
  | split i j a b g left right ihL ihR =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨ij,ha,hb,hg,edge⟩,hl⟩,hr⟩ := pass
    rcases split_covers r x span i j ij a b g ha hb hg _ edge with h|h
    · exact ihL _ hl h
    · exact ihR _ hr h

end PascalCone

namespace PascalCone

open Finset

def vscale (c : ℤ) (v : Vec) : Vec := fun k => c*v k

theorem dot_vscale (c : ℤ) (v : Vec) (x : Point) :
    dot (vscale c v) x=(c:ℚ)*dot v x := by
  simp [dot,vscale,Finset.mul_sum,mul_assoc]

theorem dot_vadd (u v : Vec) (x : Point) : dot (u+v) x=dot u x+dot v x := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_vsub (u v : Vec) (x : Point) : dot (u-v) x=dot u x-dot v x := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

def blockVal (l : List Vec) (x : Point) : ℚ := (l.map (fun v => |dot v x|)).sum
def blockAt (l : List Vec) (r : Vec) : ℤ := (l.map (fun v => |dotInt v r|)).sum

def removePart (v : Vec) : ℕ → List Vec → List Vec
  | _, [] => []
  | 0, u::us => (u-v)::us
  | n+1, u::us => u::removePart v n us

theorem remove_bound (v : Vec) (n : ℕ) (l : List Vec) (x : Point) :
    blockVal l x ≤ blockVal (removePart v n l) x + |dot v x| := by
  induction l generalizing n with
  | nil => simp [blockVal,removePart]
  | cons u us ih =>
    cases n with
    | zero =>
      change |dot u x| + blockVal us x ≤ (|dot (u-v) x|+blockVal us x)+|dot v x|
      rw [dot_vsub]
      have h := abs_add_le (dot u x-dot v x) (dot v x)
      rw [sub_add_cancel] at h
      linarith only [h]
    | succ n =>
      change |dot u x|+blockVal us x ≤ (|dot u x|+blockVal (removePart v n us) x)+|dot v x|
      linarith only [ih n]

abbrev Residual := Vec × List Vec
def residual (S : Residual) (x : Point) := blockVal S.2 x-dot S.1 x

def movePart (v : Vec) (S : Residual) : ℕ → Residual
  | 0 => (S.1+v,S.2)
  | j+1 => (S.1,removePart v j S.2)

theorem move_bound (v : Vec) (S : Residual) (j : ℕ) (x : Point) :
    residual S x ≤ residual (movePart v S j) x+|dot v x| := by
  cases j with
  | zero =>
    simp only [residual,movePart,dot_vadd]
    linarith only [le_abs_self (dot v x)]
  | succ j =>
    simp only [residual,movePart]
    linarith only [remove_bound v j S.2 x]

abbrev Allocation := List (ℕ × ℤ)
def cost (l : Allocation) := (l.map (fun p => p.2.natAbs)).sum
def allocate (f : Term) : Allocation → Residual → Residual
  | [], S => S
  | (j,c)::rest, S => allocate f rest (movePart (vscale (c*f.weight) f.dir) S j)

theorem allocation_bound (f : Term) (l : Allocation) (S : Residual) (x : Point) :
    residual S x ≤ residual (allocate f l S) x+(cost l:ℚ)*(f.weight:ℚ)*|dot f.dir x| := by
  induction l generalizing S with
  | nil => simp [cost,allocate]
  | cons p rest ih =>
    obtain ⟨j,c⟩ := p
    let v := vscale (c*f.weight) f.dir
    have a := move_bound v S j x
    have b := ih (movePart v S j)
    change residual S x ≤ residual (allocate f rest (movePart v S j)) x+
      ((c.natAbs+cost rest:ℕ):ℚ)*(f.weight:ℚ)*|dot f.dir x|
    simp only [v,dot_vscale,abs_mul,Int.cast_mul,Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) f.weight)] at a
    have hc : (c.natAbs:ℚ)=|(c:ℚ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using
        congrArg (fun n : ℤ => (n:ℚ)) (Int.natCast_natAbs c)
    rw [Nat.cast_add,hc]
    linarith only [a,b]

def runAlloc (D : ℕ) : List Term → List Allocation → Residual → Residual
  | f::fs, a::rows, S =>
    runAlloc D fs rows (if cost a≤D then allocate f a S else S)
  | _, _, S => S

theorem eval_nonneg (l : List Term) (x : Point) : 0 ≤ eval l x := by
  induction l with
  | nil => rfl
  | cons f fs ih =>
    change 0 ≤ (f.weight:ℚ)*|dot f.dir x|+eval fs x
    positivity

theorem run_bound (D : ℕ) (pos : List Term) (rows : List Allocation) (S : Residual) (x : Point) :
    residual S x ≤ residual (runAlloc D pos rows S) x+(D:ℚ)*eval pos x := by
  induction pos generalizing rows S with
  | nil => cases rows <;> simp [runAlloc,eval]
  | cons f fs ih =>
    cases rows with
    | nil => simp [runAlloc,mul_nonneg (Nat.cast_nonneg D) (eval_nonneg _ x)]
    | cons a rows =>
      rw [runAlloc]
      change residual S x ≤ _ + (D:ℚ)*((f.weight:ℚ)*|dot f.dir x|+eval fs x)
      split
      · rename_i h
        have le : (cost a:ℚ) ≤ D := by exact_mod_cast h
        have hterm := mul_le_mul_of_nonneg_right le
          (mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.weight) (abs_nonneg (dot f.dir x)))
        linarith only [allocation_bound f a S x,ih rows (allocate f a S),hterm]
      · have ht : 0 ≤ (D:ℚ)*((f.weight:ℚ)*|dot f.dir x|) := by positivity
        linarith only [ih rows S,ht]

def initial (D : ℕ) (neg : List Term) : Residual :=
  (0,neg.map (fun f => vscale (D*f.weight:ℕ) f.dir))

theorem initial_eq (D : ℕ) (neg : List Term) (x : Point) :
    residual (initial D neg) x=(D:ℚ)*eval neg x := by
  have zero : dot 0 x=0 := by simp [dot]
  simp only [residual,initial,zero,sub_zero]
  induction neg with
  | nil => simp [blockVal,eval]
  | cons f fs ih =>
    change |dot (vscale (D*f.weight:ℕ) f.dir) x|+
      blockVal (fs.map (fun g => vscale (D*g.weight:ℕ) g.dir)) x=
      (D:ℚ)*((f.weight:ℚ)*|dot f.dir x|+eval fs x)
    rw [ih,dot_vscale,abs_mul]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) D) (Nat.cast_nonneg f.weight))]
    ring

theorem dominates_on_cone (S : Residual) (r : Rays) (x : Point) (span : Spans r x)
    (pass : ∀ i, blockAt S.2 (r i) ≤ dotInt S.1 (r i)) : residual S x ≤ 0 := by
  obtain ⟨t,ht,hx⟩ := span
  have block (l : List Vec) : blockVal l x ≤ ∑ i, t i*(blockAt l (r i):ℚ) := by
    induction l with
    | nil => simp [blockVal,blockAt]
    | cons v vs ih =>
      change |dot v x|+blockVal vs x ≤ ∑ i, t i*((|dotInt v (r i)|+blockAt vs (r i):ℤ):ℚ)
      simp only [Int.cast_add,Int.cast_abs,mul_add,Finset.sum_add_distrib]
      apply add_le_add _ ih
      rw [dot_expansion r x t hx v]
      simpa only [abs_mul,abs_of_nonneg (ht _)] using
        Finset.abs_sum_le_sum_abs (fun i => t i*(dotInt v (r i):ℚ)) univ
  apply sub_nonpos.mpr
  rw [dot_expansion r x t hx S.1]
  apply (block S.2).trans
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast pass i) (ht i))

theorem affine_sound (D : ℕ) (hD : 0<D) (pos neg : List Term) (rows : List Allocation)
    (r : Rays) (x : Point) (span : Spans r x)
    (pass : let S := runAlloc D pos rows (initial D neg)
            ∀ i, blockAt S.2 (r i) ≤ dotInt S.1 (r i)) : eval neg x ≤ eval pos x := by
  have reduce := run_bound D pos rows (initial D neg) x
  rw [initial_eq] at reduce
  have final := dominates_on_cone _ r x span pass
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hD : (0:ℚ)<D)).mp
  linarith only [reduce,final]

end PascalCone

namespace PascalCone

-- Thirty-two little-endian six-bit digits per natural-number literal.
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, block => block%64 :: digits n (block/64)

-- The top bit of each base-64 digit continues a base-32 word.
def words : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | v::cs, n, place =>
    if v<32 then (n+v*place)::words cs 0 1
    else words cs (n+(v-32)*place) (32*place)

def signedMagnitude (n : ℕ) : ℤ :=
  if n%2=1 then -((n/2:ℕ):ℤ) else (n/2:ℕ)

def takePairs : ℕ → List ℕ → Allocation × List ℕ
  | n+1, j::c::tail =>
    let v := takePairs n tail
    ((j,signedMagnitude c)::v.1,v.2)
  | _, s => ([],s)

def readRows (D : ℕ) : ℕ → List ℕ → List Allocation
  | n+1, tag::tail =>
    if tag%2=0 then
      let v := tag/2-1
      [(v/2,if v%2=0 then (D:ℤ) else -(D:ℤ))]::readRows D n tail
    else
      let v := takePairs (tag/2) tail
      v.1::readRows D n v.2
  | _, _ => []

def unpack (D : ℕ) (n : ℕ) (data : List ℕ) :=
  readRows D n (words (data.flatMap (digits 32)) 0 1)

inductive PackedTree where
  | fixed (d mask : ℕ) (extra : List (ℕ × ℤ))
  | affine (d n : ℕ) (rows : List ℕ)
  | split (i j : Fin 5) (a b g : ℕ) (left right : PackedTree)

def packedCheck (pos neg : List Term) : PackedTree → Rays → Bool
  | .fixed d mask extra, r => check pos neg (.leaf d mask extra) r
  | .affine d n rows, r =>
    let S := runAlloc d pos (unpack d n rows) (initial d neg)
    decide (0<d ∧ ∀ i, blockAt S.2 (r i) ≤ dotInt S.1 (r i))
  | .split i j a b g left right, r =>
    let mid := middle r i j a b g
    decide (i≠j ∧ 0<a ∧ 0<b ∧ 0<g ∧ ∀ k, (g:ℤ)*mid k=(a:ℤ)*r i k+(b:ℤ)*r j k)
      && packedCheck pos neg left (Function.update r i mid)
      && packedCheck pos neg right (Function.update r j mid)

theorem packed_sound (pos neg : List Term) (tree : PackedTree) (r : Rays)
    (pass : packedCheck pos neg tree r=true) (x : Point) (span : Spans r x) : eval neg x ≤ eval pos x := by
  induction tree generalizing r with
  | fixed d mask extra => exact check_sound _ _ (.leaf d mask extra) _ pass x span
  | affine d n rows =>
    simp only [packedCheck,decide_eq_true_eq] at pass
    exact affine_sound d pass.1 pos neg (unpack d n rows) r x span pass.2
  | split i j a b g left right ihL ihR =>
    simp only [packedCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨ij,ha,hb,hg,edge⟩,hl⟩,hr⟩ := pass
    rcases split_covers r x span i j ij a b g ha hb hg _ edge with h|h
    · exact ihL _ hl h
    · exact ihR _ hr h

end PascalCone

namespace PascalKeys

open PascalForms PascalCone PascalWindow Finset

def orthant : Rays := fun i j => if i=j then 1 else 0

theorem orthant_spans (x : Point) (nonneg : ∀ i, 0 ≤ x i) : Spans orthant x := by
  refine ⟨x,nonneg,?_⟩
  intro j
  simp [orthant,mul_ite]

def reference : Fin 5 → Fin 5 := fun _ => 0

private theorem head_or_zero : ∀ m : Fin 16,
    (∀ i, coins m i=true) ∨ numerator 4 (heads (coins m))=0 := by decide

theorem all_heads_independent (fs : List Feature) (rank : Fin 5 → Fin 5) :
    directRaw fs 4 rank=directRaw fs 4 reference := by
  have same (m : Fin 16) :
      makeTerms fs (20000*(numerator 4 (heads (coins m)):ℤ)) 0
          (pairDir (leftSlope rank (coins m)) (rightSlope rank (coins m))) =
      makeTerms fs (20000*(numerator 4 (heads (coins m)):ℤ)) 0
          (pairDir (leftSlope reference (coins m)) (rightSlope reference (coins m))) := by
    rcases head_or_zero m with all|zero
    · have left (r : Fin 5 → Fin 5) : leftSlope r (coins m)=fun _ => 1 := by
        funext i
        simp [leftSlope,all i]
      have right (r : Fin 5 → Fin 5) : rightSlope r (coins m)=fun _ => 1 := by
        funext i
        simp [rightSlope,all i]
      rw [left rank,left reference,right rank,right reference]
    · simp [zero,makeTerms]
  simp only [directRaw,same]

def literalSystem (data : List Entry) := sides (data.map readEntry) 0 0

theorem all_heads_of_certificate (fs : List Feature) (data : List Entry) (tree : PackedTree)
    (fit : valid fs 4 reference=true) (matchData : table fs 4 reference=data)
    (pass : packedCheck (literalSystem data).1 (literalSystem data).2 tree orthant=true) :
    CoefficientLaw (energy fs) (flow fs) 4 := by
  intro x
  let X : Point := fun i => (x i:ℚ)
  have span := orthant_spans X (fun i => Nat.cast_nonneg _)
  have check := packed_sound _ _ _ _ pass X span
  obtain ⟨r,ordered,_⟩ := sorted_parent x
  have transfer :
      signedEval (data.map readEntry) X=signedEval (raw fs 4 r) X := by
    rw [← matchData,table_sound _ _ _ _ fit,← direct_sound fs 4 reference,
      ← all_heads_independent fs r,direct_sound]
  rw [sides_sound _ _ 0 0] at transfer
  have hn : 0 ≤ signedEval (raw fs 4 r) X := transfer ▸ sub_nonneg.mpr check
  rw [raw_sound fs 4 r x ordered] at hn
  exact sub_nonneg.mp (by exact_mod_cast hn)

end PascalKeys

namespace PascalCases

open PascalCone PascalWindow PascalForms

abbrev Rank := Fin 5 → Fin 5
abbrev CaseData := Rank × PackedTree

def agrees (a b : Rank) : Bool := decide (∀ i : Fin 4,
  a i.castSucc ≤ a i.succ ↔ b i.castSucc ≤ b i.succ)

theorem system_agrees (fs : List Feature) (k : ℕ) (a b : Rank) (h : agrees a b=true) :
    system fs k a=system fs k b := by
  have hh := of_decide_eq_true h
  have e : childV a=childV b := by
    funext s i
    simp only [childV,hh i]
  simp only [system,raw,e]

def checkGroup (fs : List Feature) (k : ℕ) (ref : Rank) (cases : List CaseData) : Bool :=
  let S := system fs k ref
  cases.all fun c => agrees ref c.1 && packedCheck S.1 S.2 c.2 (orderRays c.1)

theorem group_sound (fs : List Feature) (k : ℕ) (ref : Rank) (cases : List CaseData)
    (ok : checkGroup fs k ref cases=true) (c : CaseData) (hc : c ∈ cases) (x : Point)
    (hx : Spans (orderRays c.1) x) :
    eval (system fs k c.1).2 x ≤ eval (system fs k c.1).1 x := by
  have test := List.all_eq_true.mp ok c hc
  simp only [Bool.and_eq_true] at test
  obtain ⟨a,b⟩ := test
  rw [← system_agrees fs k ref c.1 a]
  exact packed_sound _ _ _ _ b _ hx

def allRanks : List Rank :=
  (List.finRange 5).permutations.map (fun r i => r.getD i.val 0)

theorem rank_covered (e : Equiv.Perm (Fin 5)) : (e:Rank) ∈ allRanks := by
  have hp : (List.ofFn (fun i => e i)).Perm (List.finRange 5) := by
    exact e.ofFn_comp_perm id
  apply List.mem_map.mpr
  refine ⟨_,List.mem_permutations.mpr hp,?_⟩
  funext i
  change (List.ofFn (fun j => e j)).getD i.val 0=e i
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]

abbrev Group := Rank × List CaseData

def covers (groups : List Group) : Bool :=
  let ranks := groups.flatMap (fun g => g.2.map Prod.fst)
  allRanks.all (fun r => ranks.any (fun v => decide (v=r)))

theorem coefficient_of_groups (fs : List Feature) (k : ℕ) (groups : List Group)
    (coverage : covers groups=true) (pass : ∀ g ∈ groups, checkGroup fs k g.1 g.2=true) :
    CoefficientLaw (energy fs) (flow fs) k := by
  apply coefficient_of_cones
  intro e x hx
  have found := List.all_eq_true.mp coverage (e:Rank) (rank_covered e)
  obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp found
  have ve : v=(e:Rank) := of_decide_eq_true eq
  obtain ⟨g,hg,hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  rw [← ve] at hx ⊢
  exact group_sound fs k g.1 g.2 (pass g hg) c hc x hx

end PascalCases

namespace PascalKeys

open PascalForms PascalCone PascalWindow PascalCases Finset

theorem raw_agrees (fs : List Feature) (k : ℕ) (a b : Rank) (pass : agrees a b=true) :
    raw fs k a=raw fs k b := by
  have hh := of_decide_eq_true pass
  have same : childV a=childV b := by
    funext s i
    simp only [childV,hh i]
  simp only [raw,same]

def literalCheck (data : List Entry) (cases : List CaseData) : Bool :=
  let S := literalSystem data
  cases.all fun c => packedCheck S.1 S.2 c.2 (orderRays c.1)

def GoodGroup (fs : List Feature) (k : ℕ) (g : Group) : Prop :=
  ∀ c ∈ g.2, ∀ x : Point, Spans (orderRays c.1) x → 0 ≤ signedEval (raw fs k c.1) x

theorem literal_group (fs : List Feature) (k : ℕ) (ref : Rank) (data : List Entry)
    (cases : List CaseData) (fit : valid fs k ref=true) (matchData : table fs k ref=data)
    (ranks : cases.all (fun c => agrees ref c.1)=true) (pass : literalCheck data cases=true) :
    GoodGroup fs k (ref,cases) := by
  intro c hc x span
  have agree := List.all_eq_true.mp ranks c hc
  have checked := List.all_eq_true.mp pass c hc
  have le := packed_sound _ _ _ _ checked x span
  rw [← raw_agrees fs k ref c.1 agree,← table_sound _ _ _ _ fit,matchData,sides_sound _ _ 0 0]
  exact sub_nonneg.mpr le

theorem coefficient_of_good (fs : List Feature) (k : ℕ) (groups : List Group)
    (coverage : covers groups=true) (verified : ∀ g ∈ groups, GoodGroup fs k g) :
    CoefficientLaw (energy fs) (flow fs) k := by
  intro x
  obtain ⟨rank,ordered,span⟩ := sorted_parent x
  have found := List.all_eq_true.mp coverage (rank:Rank) (rank_covered rank)
  obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp found
  have ve : v=(rank:Rank) := of_decide_eq_true eq
  obtain ⟨g,hg,hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  rw [← ve] at span
  have hn := verified g hg c hc _ span
  rw [ve,raw_sound fs k rank x ordered] at hn
  exact sub_nonneg.mp (by exact_mod_cast hn)

end PascalKeys

namespace PascalCoverage
open PascalWindow PascalKeys PascalForms PascalCone PascalCases

def code5 (a b c d e : Fin 5) : ℕ := a.val+5*b.val+25*c.val+125*d.val+625*e.val
def code (r : Rank) := code5 (r 0) (r 1) (r 2) (r 3) (r 4)
def labels : List ℕ := [194, 198, 214, 222, 238, 242, 294, 298, 334, 346, 358, 366, 414, 422, 434, 446, 482, 486, 538, 542, 558, 566, 582, 586, 694, 698, 714, 722, 738, 742, 894, 898, 954, 970, 978, 990, 1014, 1022, 1054, 1070, 1102, 1110, 1138, 1142, 1178, 1190, 1202, 1210, 1294, 1298, 1334, 1346, 1358, 1366, 1394, 1398, 1454, 1470, 1478, 1490, 1634, 1646, 1654, 1670, 1726, 1730, 1758, 1766, 1778, 1790, 1826, 1830, 1914, 1922, 1934, 1946, 1982, 1986, 2014, 2022, 2054, 2070, 2102, 2110, 2134, 2146, 2154, 2170, 2226, 2230, 2382, 2386, 2402, 2410, 2426, 2430, 2538, 2542, 2558, 2566, 2582, 2586, 2638, 2642, 2678, 2690, 2702, 2710, 2758, 2766, 2778, 2790, 2826, 2830, 2882, 2886, 2902, 2910, 2926, 2930]

private theorem exhaustive : ∀ a b c d e : Fin 5, ([a,b,c,d,e] : List (Fin 5)).Nodup →
    labels.contains (code5 a b c d e)=true := by decide +kernel

theorem label_present (r : Equiv.Perm (Fin 5)) : code r ∈ labels := by
  have nd := (show ([0,1,2,3,4]:List (Fin 5)).Nodup by decide).map r.injective
  exact List.contains_iff_mem.mp (exhaustive _ _ _ _ _ nd)

theorem code_unique (r s : Rank) (same : code r=code s) : r=s := by
  simp only [code,code5] at same
  have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt
  have g0 := (s 0).isLt; have g1 := (s 1).isLt; have g2 := (s 2).isLt; have g3 := (s 3).isLt
  have a : (r 0).val=(s 0).val := by omega
  have b : (r 1).val=(s 1).val := by omega
  have c : (r 2).val=(s 2).val := by omega
  have d : (r 3).val=(s 3).val := by omega
  have e : (r 4).val=(s 4).val := by omega
  funext i
  fin_cases i <;> apply Fin.ext <;> first | exact a | exact b | exact c | exact d | exact e

def coversCodes (groups : List Group) :=
  let ns := groups.flatMap (fun g => g.2.map (fun p => code p.1))
  labels.all (fun k => ns.contains k)

theorem byCodes (fs : List Feature) (k : ℕ) (groups : List Group)
    (cover : coversCodes groups=true) (proof : ∀ g ∈ groups, GoodGroup fs k g) :
    CoefficientLaw (energy fs) (flow fs) k := by
  intro x
  obtain ⟨r,ordered,span⟩ := sorted_parent x
  have key := List.contains_iff_mem.mp (List.all_eq_true.mp cover _ (label_present r))
  obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp key
  obtain ⟨c,hc,same⟩ := List.mem_map.mp mem
  have eq := code_unique c.1 r same
  rw [← eq] at span
  have h := proof g hg c hc _ span
  rw [eq,raw_sound fs k r x ordered] at h
  exact sub_nonneg.mp (by exact_mod_cast h)

end PascalCoverage

namespace PascalMirror
open Finset PascalWindow PascalCertificate PascalForms PascalKeys PascalCone PascalCases

def flip {n : ℕ} {α : Type} (x : Fin n → α) (i : Fin n) := x i.rev

theorem flip_twice {n : ℕ} {α : Type} (x : Fin n → α) : flip (flip x)=x := by
  funext i
  simp [flip]

private def idx (i : Fin 52) : Fin 52 :=
  ⟨([28,51,16,33,23,27,20,41,10,36,8,45,48,29,47,25,2,31,43,49,6,21,22,4,34,15,
     38,5,0,13,50,17,42,3,24,40,9,44,26,46,35,7,32,18,37,11,39,14,12,19,30,1] :
     List ℕ).getD i.val 0 % 52, Nat.mod_lt _ (by decide)⟩

private def item (i : Fin 52) : Feature := features.get i
private theorem inv : Function.Involutive idx := by
  change ∀ i, idx (idx i)=i
  decide +kernel
private def perm : Equiv.Perm (Fin 52) := ⟨idx,idx,inv,inv⟩
private theorem pairs : ∀ i, (item (idx i)).w=(item i).w ∧
    (item (idx i)).t= -(item i).t ∧
    ((∀ j, (item (idx i)).v j=flip (item i).v j) ∨
     (∀ j, (item (idx i)).v j= -flip (item i).v j)) := by decide +kernel

private theorem energy_eq (fs : List Feature) (z : Fin 4 → ℕ) :
    energy fs z=(fs.map fun f => (f.w:ℤ)*|form f.v z|).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [energy,List.map_cons,List.sum_cons,ih]

private theorem flow_eq (fs : List Feature) (z : Fin 4 → ℕ) :
    flow fs z=(fs.map fun f => f.t*|form f.v z|).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [flow,List.map_cons,List.sum_cons,ih]

private theorem enum_sum (f : Feature → ℤ) :
    (features.map f).sum=∑ i : Fin 52, f (item i) := by
  rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]
  rfl

private theorem pair_abs (i : Fin 52) (z : Fin 4 → ℕ) :
    |form (item i).v (flip z)|=|form (item (idx i)).v z| := by
  have eq : form (item i).v (flip z)=form (flip (item i).v) z := by
    unfold form
    simpa only [flip,Fin.revPerm_apply,Fin.rev_rev] using
      (Equiv.sum_comp Fin.revPerm (fun j : Fin 4 => (item i).v j.rev*(z j:ℤ)))
  rw [eq]
  rcases (pairs i).2.2 with h|h
  · rw [funext h]
  · simp only [form,h,neg_mul,Finset.sum_neg_distrib,abs_neg]

theorem energy_flip (z : Fin 4 → ℕ) : energy features (flip z)=energy features z := by
  simp only [energy_eq,enum_sum]
  calc
    _ = ∑ i : Fin 52, ((item (perm i)).w:ℤ)*|form (item (perm i)).v z| := by
      apply sum_congr rfl
      intro i _
      rw [pair_abs,(pairs i).1.symm]
      rfl
    _ = _ := Equiv.sum_comp perm (fun i => ((item i).w:ℤ)*|form (item i).v z|)

theorem flow_flip (z : Fin 4 → ℕ) : flow features (flip z)= -flow features z := by
  simp only [flow_eq,enum_sum,← Finset.sum_neg_distrib]
  calc
    _ = ∑ i : Fin 52, -((item (perm i)).t*|form (item (perm i)).v z|) := by
      apply sum_congr rfl
      intro i _
      change (item i).t*_= -((item (idx i)).t*_)
      rw [pair_abs,(pairs i).2.1,neg_mul,neg_neg]
      rfl
    _ = _ := Equiv.sum_comp perm (fun i => -((item i).t*|form (item i).v z|))

def difference (k : ℕ) (x : Fin 5 → ℕ) : ℤ :=
  20000*((∑ s : Fin 4 → Bool, (numerator k (heads s):ℤ)*energy features (next4 x s))+
    (flow features (left4 x)-flow features (right4 x))*(denominator k:ℤ))-
  10001*(energy features (left4 x)+energy features (right4 x))*(denominator k:ℤ)

private def coinsRev : Equiv.Perm (Fin 4 → Bool) := ⟨flip,flip,flip_twice,flip_twice⟩

set_option maxHeartbeats 900000 in
theorem difference_flip (k : ℕ) (x : Fin 5 → ℕ) : difference k (flip x)=difference k x := by
  have hl : left4 (flip x)=flip (right4 x) := by funext i; simp [left4,right4,flip,Fin.rev_castSucc]
  have hr : right4 (flip x)=flip (left4 x) := by funext i; simp [left4,right4,flip,Fin.rev_succ]
  have hn (s : Fin 4 → Bool) : next4 (flip x) s = flip (next4 x (flip s)) := by
    funext i
    simp only [next4,hl,hr,flip,Fin.rev_rev]
    cases s i <;> simp [OMA.S_mo_479618.combine, Nat.dist_comm, Nat.add_comm]
  have hc : ∀ s : Fin 4 → Bool, heads s=heads (flip s) := by decide +kernel
  have sum_eq : (∑ s : Fin 4 → Bool, (numerator k (heads s):ℤ)*energy features (next4 (flip x) s))=
      ∑ s : Fin 4 → Bool, (numerator k (heads s):ℤ)*energy features (next4 x s) := by
    calc
      _ = ∑ s : Fin 4 → Bool, (numerator k (heads (coinsRev s)):ℤ)*energy features (next4 x (coinsRev s)) := by
        apply sum_congr rfl
        intro s _
        rw [hn,energy_flip,hc s]
        rfl
      _ = _ := Equiv.sum_comp coinsRev (fun s => (numerator k (heads s):ℤ)*energy features (next4 x s))
  simp only [difference,sum_eq,hl,hr,energy_flip,flow_flip,neg_sub_neg]
  rw [add_comm (energy features (right4 x))]

def coversMirror (gs : List Group) := let ns := gs.flatMap fun g => g.2.flatMap fun c =>
    [PascalCoverage.code c.1,PascalCoverage.code (flip c.1)]
  PascalCoverage.labels.all fun k => ns.contains k

theorem byMirror (k : ℕ) (gs : List Group) (hc : coversMirror gs=true)
    (proof : ∀ g ∈ gs, GoodGroup features k g) : CoefficientLaw (energy features) (flow features) k := by
  intro x
  obtain ⟨r,ord,sp⟩ := sorted_parent x
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp hc _ (PascalCoverage.label_present r))
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp h
  have go (y : Fin 5 → ℕ) (order : ∀ i j, c.1 i≤c.1 j → y j≤y i)
      (span : Spans (orderRays c.1) (fun j => (y j:ℚ))) : 0≤difference k y := by
    have hr := proof g hg c hc _ span
    rw [raw_sound _ _ _ _ order] at hr
    exact_mod_cast hr
  suffices 0 ≤ difference k x from sub_nonneg.mp this
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with h|h
  · have eq := PascalCoverage.code_unique _ _ h.symm
    apply go x <;> simpa only [eq] using (by first | exact ord | exact sp)
  · have eq := PascalCoverage.code_unique _ _ h.symm
    rw [← difference_flip]
    apply go
    · intro i j hij
      apply ord i.rev j.rev
      simpa only [← eq,flip,Fin.rev_rev] using hij
    · obtain ⟨t,ht,hy⟩ := sp
      refine ⟨t,ht,fun j => ?_⟩
      simpa only [← eq,orderRays,flip,Fin.rev_rev] using hy j.rev

end PascalMirror

namespace PascalRay

open PascalKeys PascalCone

structure Atom where
  source : ℕ
  dest : ℕ
  amount : ℤ

def magnitude (x : Point) (k : ℕ) := |dot (vector k) x|
def pick (x : Point) (j : ℕ) : ℚ :=
  if j=0 then 1 else if dot (vector (j-1)) x<0 then -1 else 1

theorem pick_abs (x : Point) (j : ℕ) : |pick x j|=1 := by
  simp only [pick]
  split
  · exact abs_one
  · split <;> simp

theorem pick_value (x : Point) (j : ℕ) :
    pick x (j+1)*dot (vector j) x=magnitude x j := by
  simp only [pick,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,magnitude]
  split
  · rename_i h
    simp [abs_of_neg h]
  · rename_i h
    simp [abs_of_nonneg (le_of_not_gt h)]

def atomsVal (h : ℕ → ℚ) (x : Point) (as : List Atom) :=
  (as.map (fun a => (a.amount:ℚ)*h a.dest*dot (vector a.source) x)).sum

def onRay (r : Vec) (as : List Atom) : List Entry :=
  as.map fun a => (a.dest,a.amount*dotInt (vector a.source) r)

theorem on_span (h : ℕ → ℚ) (as : List Atom) (r : Rays) (x t : Point)
    (hx : ∀ j, x j=∑ i, t i*(r i j:ℚ)) :
    atomsVal h x as=∑ i, t i*val h (onRay (r i) as) := by
  induction as with
  | nil => simp [atomsVal,onRay,val]
  | cons a as ih =>
    change (a.amount:ℚ)*h a.dest*dot (vector a.source) x+atomsVal h x as=
      ∑ i, t i*(((a.amount*dotInt (vector a.source) (r i):ℤ):ℚ)*h a.dest+val h (onRay (r i) as))
    rw [ih,dot_expansion r x t hx]
    simp only [Int.cast_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def pay (k : ℕ) (w : ℤ) (row : Allocation) : List Atom :=
  row.map fun q => ⟨k,q.1,-w*q.2⟩

theorem pay_eval (k : ℕ) (w : ℤ) (row : Allocation) (h : ℕ → ℚ) (x : Point) :
    atomsVal h x (pay k w row)= -(w:ℚ)*val h row*dot (vector k) x := by
  induction row with
  | nil => simp [pay,atomsVal,val]
  | cons q qs ih =>
    change ((-w*q.2:ℤ):ℚ)*h q.1*dot (vector k) x+atomsVal h x (pay k w qs)=
      -(w:ℚ)*((q.2:ℚ)*h q.1+val h qs)*dot (vector k) x
    rw [ih,Int.cast_mul,Int.cast_neg]
    ring

theorem price (row : Allocation) (x : Point) : |val (pick x) row| ≤ (cost row:ℚ) := by
  induction row with
  | nil => simp [val,cost]
  | cons q qs ih =>
    change |(q.2:ℚ)*pick x q.1+val (pick x) qs|≤((q.2.natAbs+cost qs:ℕ):ℚ)
    rw [Nat.cast_add]
    apply (abs_add_le _ _).trans (add_le_add _ ih)
    rw [abs_mul,pick_abs,mul_one]
    apply le_of_eq
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun n : ℤ => (n:ℚ)) (Int.natCast_natAbs q.2).symm

def prepared (D : ℕ) : List Entry → List Allocation → List Atom
  | [], _ => []
  | e::es, rows =>
    if e.2<0 then ⟨e.1,e.1+1,-(D:ℤ)*e.2⟩::prepared D es rows
    else if 0<e.2 then
      let a := rows.headD []
      pay e.1 e.2 (if cost a≤D then a else []) ++ prepared D es rows.tail
    else prepared D es rows

theorem source_bound (D : ℕ) (data : List Entry) (rows : List Allocation) (x : Point) :
    -(D:ℚ)*val (magnitude x) data ≤ atomsVal (pick x) x (prepared D data rows) := by
  induction data generalizing rows with
  | nil => simp [prepared,val,atomsVal]
  | cons e es ih =>
    change -(D:ℚ)*((e.2:ℚ)*magnitude x e.1+val (magnitude x) es)≤_
    rw [prepared,mul_add]
    split
    · change _≤((-(D:ℤ)*e.2:ℤ):ℚ)*pick x (e.1+1)*dot (vector e.1) x+_
      rw [mul_assoc _ (pick x _),pick_value,Int.cast_mul,Int.cast_neg,Int.cast_natCast,mul_assoc]
      exact add_le_add le_rfl (ih rows)
    · split
      · rename_i pos
        let row := rows.headD []
        let a := if cost row≤D then row else []
        have budget : cost a≤D := by
          dsimp [a]
          split <;> simp_all [cost]
        have cap : |val (pick x) a|≤(D:ℚ) := (price a x).trans (by exact_mod_cast budget)
        have bound : val (pick x) a*dot (vector e.1) x ≤ (D:ℚ)*magnitude x e.1 := by
          apply (le_abs_self _).trans
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right cap (abs_nonneg _)
        have factor : 0≤(e.2:ℚ) := by exact_mod_cast pos.le
        have append (l m : List Atom) : atomsVal (pick x) x (l++m)=
            atomsVal (pick x) x l+atomsVal (pick x) x m := by simp [atomsVal]
        rw [append,pay_eval]
        apply add_le_add _ (ih rows.tail)
        change _ ≤ -(e.2:ℚ)*val (pick x) a*dot (vector e.1) x
        linarith only [mul_le_mul_of_nonneg_left bound factor]
      · rename_i nonpos
        have hz : e.2=0 := by omega
        simpa [hz] using ih rows

def upper (es : List Entry) : ℤ :=
  (es.map (fun e => if e.1=0 then e.2 else |e.2|)).sum

theorem upper_bound (x : Point) (es : List Entry) : val (pick x) es ≤ (upper es:ℚ) := by
  induction es with
  | nil => simp [val,upper]
  | cons e es ih =>
    change (e.2:ℚ)*pick x e.1+val (pick x) es≤(((if e.1=0 then e.2 else |e.2|)+upper es:ℤ):ℚ)
    rw [Int.cast_add]
    apply add_le_add _ ih
    by_cases hz : e.1=0
    · simp [pick,hz]
    · simp only [hz,ite_false,Int.cast_abs]
      simpa only [abs_mul,pick_abs,mul_one] using le_abs_self ((e.2:ℚ)*pick x e.1)

def rayCheck (as : List Atom) (r : Vec) : Bool :=
  let es := onRay r as
  es.all (fun e => decide (e.1<65536)) && decide (upper (entries 16 0 (makeTrie es))≤0)

theorem ray_nonpos (as : List Atom) (r : Vec) (x : Point) (pass : rayCheck as r=true) :
    val (pick x) (onRay r as) ≤ 0 := by
  simp only [rayCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
  have bound := upper_bound x (entries 16 0 (makeTrie (onRay r as)))
  rw [trie_sound] at bound
  · exact bound.trans (by exact_mod_cast pass.2)
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp pass.1 e he)

theorem leaf_valid (D : ℕ) (hd : 0<D) (data : List Entry) (rows : List Allocation)
    (r : Rays) (x : Point) (span : Spans r x) (pass : ∀ i, rayCheck (prepared D data rows) (r i)=true) :
    0 ≤ val (magnitude x) data := by
  obtain ⟨t,ht,hx⟩ := span
  have base := source_bound D data rows x
  rw [on_span _ _ r x t hx] at base
  have non := Finset.sum_nonpos (s:=Finset.univ) (fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (ht i) (ray_nonpos _ _ x (pass i)))
  have pos : 0<(D:ℚ) := by exact_mod_cast hd
  nlinarith only [base.trans non,pos]

end PascalRay

namespace PascalColumn

open PascalKeys PascalCone PascalRay

structure Column where
  /-- Zero selects the linear (unconstrained-sign) column. -/
  label : ℕ
  demand : ℕ
  pieces : List Entry
  rest : Vec

def absolute (es : List Entry) := es.map (fun e => (e.1,|e.2|))
def scaled (d : ℤ) (es : List Entry) := es.map (fun e => (e.1,d*e.2))
def coefficient (es : List Entry) (i : Fin 5) : ℤ :=
  (es.map (fun e => e.2*vector e.1 i)).sum
def signedDot (es : List Entry) (x : Point) := val (fun k => dot (vector k) x) es

theorem dot_coeff (es : List Entry) (x : Point) : dot (coefficient es) x=signedDot es x := by
  induction es with
  | nil => simp [dot,coefficient,signedDot,val]
  | cons e es ih =>
    have eq : coefficient (e::es)=vscale e.2 (vector e.1)+coefficient es := by
      funext i
      rfl
    rw [eq,dot_vadd,dot_vscale,ih]
    rfl

theorem scaled_val (h : ℕ → ℚ) (d : ℤ) (es : List Entry) :
    val h (scaled d es)=(d:ℚ)*val h es := by
  induction es with
  | nil => simp [scaled,val]
  | cons e es ih =>
    change ((d*e.2:ℤ):ℚ)*h e.1+val h (scaled d es)=(d:ℚ)*((e.2:ℚ)*h e.1+val h es)
    rw [ih,Int.cast_mul,mul_add,mul_assoc]

theorem parts_le (es : List Entry) (x : Point) :
    |signedDot es x| ≤ val (magnitude x) (absolute es) := by
  induction es with
  | nil => simp [signedDot,val,absolute]
  | cons e es ih =>
    change |(e.2:ℚ)*dot (vector e.1) x+signedDot es x|≤
      ((|e.2|:ℤ):ℚ)*magnitude x e.1+val (magnitude x) (absolute es)
    apply (abs_add_le _ _).trans (add_le_add _ ih)
    rw [abs_mul,Int.cast_abs,magnitude]

def charges (c : Column) : List Entry := (c.label-1,-(c.demand:ℤ))::absolute c.pieces

def exactColumn (c : Column) : Bool :=
  decide ((c.label=0 → c.demand=0) ∧ ∀ i,
    c.rest i=(c.demand:ℤ)*vector (c.label-1) i - coefficient c.pieces i)

theorem column_le (c : Column) (fit : exactColumn c=true) (x : Point) :
    -val (magnitude x) (charges c) ≤ pick x c.label*dot c.rest x := by
  have ⟨hz,hr⟩ := of_decide_eq_true fit
  have rest : c.rest=vscale (c.demand:ℤ) (vector (c.label-1))-coefficient c.pieces := funext hr
  have gain : pick x c.label*((c.demand:ℚ)*dot (vector (c.label-1)) x)=
        (c.demand:ℚ)*magnitude x (c.label-1) := by
    cases h : c.label with
    | zero => simp [hz h]
    | succ j => rw [Nat.add_one_sub_one,mul_left_comm,pick_value]
  have cost : pick x c.label*signedDot c.pieces x ≤ val (magnitude x) (absolute c.pieces) := by
    apply (le_abs_self _).trans
    rw [abs_mul,pick_abs,one_mul]
    exact parts_le _ _
  rw [rest,dot_vsub,dot_vscale,dot_coeff,mul_sub,Int.cast_natCast,gain]
  change -(((-(c.demand:ℤ)):ℚ)*magnitude x (c.label-1)+val (magnitude x) (absolute c.pieces))≤_
  simp only [Int.cast_natCast]
  linarith only [cost]

def claimAll (cs : List Column) := cs.flatMap charges
def rests (s : ℕ → ℚ) (cs : List Column) (x : Point) :=
  (cs.map (fun c => s c.label*dot c.rest x)).sum
def costOnRay (cs : List Column) (r : Vec) :=
  (cs.map (fun c => if c.label=0 then dotInt c.rest r else |dotInt c.rest r|)).sum

theorem all_le (cs : List Column) (x : Point) (fits : ∀ c ∈ cs, exactColumn c=true) :
    -val (magnitude x) (claimAll cs) ≤ rests (pick x) cs x := by
  induction cs with
  | nil => simp [val,claimAll,rests]
  | cons c cs ih =>
    change -val (magnitude x) (charges c++claimAll cs)≤pick x c.label*dot c.rest x+rests (pick x) cs x
    rw [append_val,neg_add]
    exact add_le_add (column_le c (fits c List.mem_cons_self) x)
      (ih (fun _ h => fits _ (List.mem_cons_of_mem _ h)))

theorem on_cone (cs : List Column) (r : Rays) (x : Point) (span : Spans r x)
    (cap : ∀ i, costOnRay cs (r i)≤0) : rests (pick x) cs x≤0 := by
  obtain ⟨t,ht,hx⟩ := span
  have h (l : List Column) : rests (pick x) l x ≤ ∑ i, t i*(costOnRay l (r i):ℚ) := by
    induction l with
    | nil => simp [rests,costOnRay]
    | cons c l ih =>
      change pick x c.label*dot c.rest x+rests (pick x) l x ≤
        ∑ i, t i*(((if c.label=0 then dotInt c.rest (r i) else |dotInt c.rest (r i)|)+costOnRay l (r i):ℤ):ℚ)
      simp only [Int.cast_add,mul_add,Finset.sum_add_distrib]
      apply add_le_add _ ih
      rw [dot_expansion r x t hx,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (ht i)
      by_cases hz : c.label=0
      · simp [hz,pick]
      · simp only [hz,ite_false,Int.cast_abs]
        simpa only [abs_mul,pick_abs,one_mul] using le_abs_self (pick x c.label*(dotInt c.rest (r i):ℚ))
  exact (h cs).trans (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i) (by exact_mod_cast cap i))

def balanced (ls : List Entry) : Bool :=
  ls.all (fun e => decide (e.1<65536)) && (entries 16 0 (makeTrie ls)).all (fun e => decide (e.2=0))

theorem balance_sound (ls : List Entry) (h : ℕ → ℚ) (ok : balanced ls=true) : val h ls=0 := by
  simp only [balanced,Bool.and_eq_true] at ok
  rw [← trie_sound h ls (fun e he => of_decide_eq_true (List.all_eq_true.mp ok.1 e he))]
  unfold val
  apply List.sum_eq_zero
  intro q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  rw [of_decide_eq_true (List.all_eq_true.mp ok.2 e he)]
  simp

theorem leftover_nonneg (x : Point) (es : List Entry) : 0 ≤ val (magnitude x) (absolute es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    apply add_nonneg _ ih
    exact mul_nonneg (by exact_mod_cast abs_nonneg e.2) (abs_nonneg _)

theorem certified (D : ℕ) (hd : 0<D) (data surplus : List Entry) (cs : List Column)
    (balance : balanced (scaled (-(D:ℤ)) data++claimAll cs++absolute surplus)=true)
    (fits : ∀ c ∈ cs, exactColumn c=true)
    (r : Rays) (cap : ∀ i, costOnRay cs (r i)≤0)
    (x : Point) (span : Spans r x) : 0 ≤ val (magnitude x) data := by
  have eq := balance_sound _ (magnitude x) balance
  simp only [append_val,scaled_val,Int.cast_neg,Int.cast_natCast] at eq
  have non := (all_le cs x fits).trans (on_cone cs r x span cap)
  have pos : 0<(D:ℚ) := by exact_mod_cast hd
  nlinarith only [eq,non,leftover_nonneg x surplus,pos]

end PascalColumn

namespace PascalColumn
open PascalKeys PascalCone PascalRay

/-- Unspent positive weights are permitted. The inequality is checked
independently of the supports and their orientation. -/
def dominated (ls : List Entry) : Bool :=
  ls.all (fun e => decide (e.1<65536)) &&
    (entries 16 0 (makeTrie ls)).all (fun e => decide (e.2≤0))

theorem dominated_sound (ls : List Entry) (x : Point) (pass : dominated ls=true) :
    val (magnitude x) ls≤0 := by
  simp only [dominated,Bool.and_eq_true] at pass
  rw [← trie_sound _ ls (fun e he => of_decide_eq_true (List.all_eq_true.mp pass.1 e he))]
  unfold val
  have sum_nonpos (qs : List ℚ) (h : ∀ q ∈ qs, q≤0) : qs.sum ≤ 0 := by
    induction qs with
    | nil => rfl
    | cons a l ih =>
      exact add_nonpos (h _ List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  apply sum_nonpos
  intro q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  exact mul_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp pass.2 e he) : e.2≤0))
    (abs_nonneg _)

def fromPieces (label demand : ℕ) (es : List Entry) : Column :=
  ⟨label,demand,es, fun i => (demand:ℤ)*vector (label-1) i-coefficient es i⟩

private theorem pieces_correct (k d : ℕ) (es : List Entry) :
    exactColumn (fromPieces (k+1) d es)=true := by
  apply decide_eq_true
  exact ⟨fun h => (Nat.succ_ne_zero k h).elim,fun _ => rfl⟩

/-- Indices refer to positive entries in the normalized table. Bit zero is
the sign. The next ten bits give the index. An upper field of zero represents
a full allocation of D units and any other upper field is its magnitude. -/
def grant (D : ℕ) (ps : Array Entry) (n : ℕ) : Entry :=
  let e := ps.getD (n/2%1024) (0,0)
  let m : ℤ := if n/2048=0 then (D:ℤ) else ((n/2048:ℕ):ℤ)
  (e.1, if n%2=0 then e.2*m else -(e.2*m))

def flatGrants (d : ℤ) : ℕ → ℕ → List Entry → List Entry
  | _, _, [] => []
  | p,n,e::es =>
    let tail := flatGrants d (p/2) (n/2) es
    if p%2=1 then (e.1,e.2*d)::tail
    else if n%2=1 then (e.1,-(e.2*d))::tail else tail

def demandColumns (D : ℕ) (ps : Array Entry) : List Entry → List (List ℕ) → List Column
  | [],_ => []
  | e::es,gs =>
    fromPieces (e.1+1) (D*e.2.natAbs) ((gs.headD []).map (grant D ps)) ::
      demandColumns D ps es gs.tail

private theorem demand_correct (D : ℕ) (ps : Array Entry) (es : List Entry)
    (gs : List (List ℕ)) (c : Column) (h : c ∈ demandColumns D ps es gs) :
    exactColumn c=true := by
  induction es generalizing gs with
  | nil => simp [demandColumns] at h
  | cons e es ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact pieces_correct _ _ _
    · exact ih _ ht

structure Witness where
  denom : ℕ
  plus : ℕ
  minus : ℕ
  extra : List ℕ
  columns : List (List ℕ)
  constant : Vec

/-- Twelve low bits encode a donor and a sign. A short record allocates D
units. A long record stores the positive magnitude in the following field. -/
def grantCodes (radix : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, b =>
    if b≤1 then [] else
    let h := b%4096
    let rest := b/4096
    if h<2048 then h::grantCodes radix n rest
    else (2048*(rest%radix+1)+(h-2048)) :: grantCodes radix n (rest/radix)

def fromBlocks (d radix plus minus extra : ℕ) (cols : List ℕ) (base : Vec) : Witness :=
  let read := fun b : ℕ => grantCodes radix (b.log2/12+1) b
  ⟨d,plus,minus,read extra,cols.map read,base⟩

def basePieces (w : Witness) (ps : List Entry) :=
  flatGrants w.denom w.plus w.minus ps ++ w.extra.map (grant w.denom ps.toArray)

def baseColumn (w : Witness) (ps : List Entry) : Column := ⟨0,0,basePieces w ps,w.constant⟩

def colList (w : Witness) (data : List Entry) :=
  let ps := data.filter (fun e => decide (0<e.2))
  baseColumn w ps :: demandColumns w.denom ps.toArray (data.filter (fun e => decide (e.2<0))) w.columns

def baseCheck (w : Witness) (data : List Entry) :=
  exactColumn (baseColumn w (data.filter (fun e => decide (0<e.2))))

def accounts (w : Witness) (data : List Entry) := dominated
  (scaled (-(w.denom:ℤ)) data++claimAll (colList w data))

def caps (w : Witness) (data : List Entry) (r : Rays) :=
  decide (∀ i, costOnRay (colList w data) (r i)≤0)

theorem witness_sound (w : Witness) (data : List Entry) (r : Rays) (hd : 0<w.denom)
    (base : baseCheck w data=true) (bal : accounts w data=true) (cap : caps w data r=true)
    (x : Point) (span : Spans r x) : 0≤val (magnitude x) data := by
  have correct (c : Column) (h : c ∈ colList w data) : exactColumn c=true := by
    rcases List.mem_cons.mp h with eq|ht
    · subst c
      exact base
    · exact demand_correct _ _ _ _ _ ht
  have bounded := (all_le (colList w data) x correct).trans
    (on_cone _ r x span (of_decide_eq_true cap))
  have mass := dominated_sound _ x bal
  simp only [append_val,scaled_val,Int.cast_neg,Int.cast_natCast] at mass
  have pos : 0<(w.denom:ℚ) := by exact_mod_cast hd
  nlinarith only [mass,bounded,pos]

inductive PacketTree where
  | leaf (w : Witness)
  | split (i j : Fin 5) (a b g : ℕ) (l u : PacketTree)

def AllRays (P : Fin 5 → Prop) : Prop := P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4

private theorem each_ray {P : Fin 5 → Prop} (h : AllRays P) : ∀ i, P i := by
  obtain ⟨a,b,c,d,e⟩ := h
  intro i
  fin_cases i <;> assumption

def obligations (data : List Entry) : PacketTree → Rays → Prop
  | .leaf w,r => 0<w.denom ∧ baseCheck w data=true ∧ accounts w data=true ∧
      AllRays (fun i => costOnRay (colList w data) (r i) ≤ 0)
  | .split i j a b g l u,r =>
    let m := middle r i j a b g
    (i≠j ∧ 0<a ∧ 0<b ∧ 0<g ∧ ∀ k, (g:ℤ)*m k=(a:ℤ)*r i k+(b:ℤ)*r j k) ∧
      obligations data l (Function.update r i m) ∧ obligations data u (Function.update r j m)

theorem tree_sound (data : List Entry) (t : PacketTree) (r : Rays) (h : obligations data t r)
    (x : Point) (span : Spans r x) : 0≤val (magnitude x) data := by
  induction t generalizing r with
  | leaf w =>
    obtain ⟨hd,hb,ha,hc⟩ := h
    exact witness_sound _ _ _ hd hb ha (decide_eq_true (each_ray hc)) x span
  | split i j a b g l u ihl ihu =>
    obtain ⟨⟨ij,ha,hb,hg,eq⟩,hl,hu⟩ := h
    rcases split_covers r x span i j ij a b g ha hb hg _ eq with inside|inside
    · exact ihl _ hl inside
    · exact ihu _ hu inside

theorem order_sound (fs : List PascalWindow.Feature) (ref actual : PascalCases.Rank) (data : List Entry)
    (tree : PacketTree) (fit : valid fs 0 ref=true) (matchData : table fs 0 ref=data)
    (agree : PascalCases.agrees ref actual=true) (ok : obligations data tree (PascalForms.orderRays actual))
    (x : Point) (span : Spans (PascalForms.orderRays actual) x) :
    0 ≤ PascalCone.signedEval (PascalForms.raw fs 0 actual) x := by
  rw [← raw_agrees _ _ _ _ agree,← table_sound _ _ _ _ fit,matchData]
  simpa only [PascalCone.signedEval,List.map_map,Function.comp_def,val,magnitude,
    PascalCone.single,readEntry] using tree_sound _ _ _ ok x span

end PascalColumn

namespace PascalColumn
open PascalKeys PascalCone PascalRay

structure Tile where
  w : Witness
  rays : List Vec

def Tile.Good (data : List Entry) (t : Tile) : Prop :=
  0<t.w.denom ∧ baseCheck t.w data=true ∧ accounts t.w data=true ∧
  ∀ u ∈ t.rays, costOnRay (colList t.w data) u ≤ 0

inductive CoverTree where
  | use (n : ℕ)
  | split (i j : Fin 5) (a b g : ℕ) (l u : CoverTree)

def covered (ts : List Tile) : CoverTree → Rays → Bool
  | .use n, r =>
    match ts[n]? with
    | none => false
    | some t => decide (∀ i, r i ∈ t.rays)
  | .split i j a b g l u,r =>
    let m := middle r i j a b g
    decide (i≠j ∧ 0<a ∧ 0<b ∧ 0<g ∧ ∀ k, (g:ℤ)*m k=(a:ℤ)*r i k+(b:ℤ)*r j k) &&
      covered ts l (Function.update r i m) && covered ts u (Function.update r j m)

theorem covered_sound (data : List Entry) (ts : List Tile) (good : ∀ t ∈ ts, t.Good data)
    (t : CoverTree) (r : Rays) (pass : covered ts t r=true) (x : Point) (span : Spans r x) :
    0 ≤ val (magnitude x) data := by
  induction t generalizing r with
  | use n =>
    unfold covered at pass
    cases he : ts[n]? with
    | none => simp [he] at pass
    | some tile =>
      rw [he] at pass
      have ht := List.mem_of_getElem? he
      obtain ⟨d,base,acc,h⟩ := good tile ht
      apply witness_sound _ _ _ d base acc _ x span
      exact decide_eq_true (fun i => h _ (of_decide_eq_true pass i))
  | split i j a b g l u ihl ihu =>
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨ij,ha,hb,hg,eq⟩,hl⟩,hu⟩ := pass
    rcases split_covers r x span i j ij a b g ha hb hg _ eq with inside|inside
    · exact ihl _ hl inside
    · exact ihu _ hu inside

theorem covered_order (fs : List PascalWindow.Feature) (ref actual : PascalCases.Rank) (data : List Entry)
    (ts : List Tile) (tree : CoverTree) (fit : valid fs 0 ref=true) (matchData : table fs 0 ref=data)
    (good : ∀ t ∈ ts, t.Good data) (agree : PascalCases.agrees ref actual=true)
    (ok : covered ts tree (PascalForms.orderRays actual)=true)
    (x : Point) (span : Spans (PascalForms.orderRays actual) x) :
    0 ≤ PascalCone.signedEval (PascalForms.raw fs 0 actual) x := by
  rw [← raw_agrees _ _ _ _ agree,← table_sound _ _ _ _ fit,matchData]
  simpa only [PascalCone.signedEval,List.map_map,Function.comp_def,val,magnitude,
    PascalCone.single,readEntry] using covered_sound _ _ good _ _ ok x span

end PascalColumn

namespace PascalKeys

/-- Each entry stores a 16-bit base-nine direction and an index into a weight
dictionary. Both the dictionary and the packed records are checked against
the table computed directly from the 52 features. -/
def unpackWeight (ws bits i : ℕ) : ℤ :=
  let n := (ws >>> (bits*i)) % (2^bits)
  if n%2=0 then ((n/2:ℕ):ℤ) else -((n/2:ℕ):ℤ)

def decodeRecords (ws bits : ℕ) (factor : ℤ) (stride : ℕ) : ℕ → ℕ → List Entry
  | 0, _ => []
  | n+1, v =>
    (v%65536, factor*unpackWeight ws bits (v/65536%(stride/65536))) ::
      decodeRecords ws bits factor stride n (v/stride)

def literalRecords (ws bits : ℕ) (factor : ℤ) (stride : ℕ) (size : ℕ) (blocks : List ℕ) :=
  (blocks.flatMap (decodeRecords ws bits factor stride 8)).take size

end PascalKeys

namespace PortableWeights0
def ws : ℕ := 0x9654961e7e003947d3ee1c281a6b802c99340c0d45870f330551abe046cac2a2742f8ed741491d6c5f71b09e19d5c23aa84eeca57510a826e4472f464c13498797d2318943e699b4234460afe4b3d2820e74af602b40f59853d91ac06f2a1e33279837530a6951b01b8cdb5adc900d75a92cc6dd8688933c4958034359b96719819e3bb0af5580ca265264076064efa88532963273d26100261936755f9ac80c4097155f980612a1344bbc4308d05df2b9817e79f96b6280b62878bc74445b0c389b07d82bdc9ee2d47414bc1d4883280a4547cdaed285190b5dadd0027199daf0e281361d964890009a15a4b7497444e2aca211002225e47afe0010805ea08f14083a57020926841ce95ec05682075647357350f90f9ab597007c1d6e20f8c03de3f8a99be81edb28b8513d0f6d1017a0250792a1e9e79803a773ba320401ca130db751b0dabfea109e806d00c1ed22c035e97d4a7c601a5170821aba0d1ef2dbf72c06845eb4a30b8338b267dfca018d1109966a50c637fd90f64062b5856d2554311da3b619201882e06ea5700c331b4a6c9406116df2e7ec8306efdb3a588177a4bc75f680b8e8cf1704405beea0ac87e02da79923875016c24fad16710b5b915bfbb0058e58a0143082c5d791bcc60160289fd236a0aefda0c3c10056b0c0135e902a99289c80601545d35a77000a3a7b90c4b4051894c6dd43027e8ad5aa01a13f24b6faf8009f26621374504cb634fe0c302659096ce432131cfa4b90960976f1216f1c048a5c4732b0c241f6e36e73011c44545691808daeb69af1804414d88654c0217ab1ac198c10a7b6c485dd07fac6b3a76c03fa4fd291f301f337627c3ac0f203c6e490a06fa5ad01e7a83764a21eeecc1af4aff71e800d71ab3773c40689048f3ad6834206c3055a01a070e794a3a0ccc6c626ee6065554e211ff8328ce67b9a80192f37c144080c84f7da8da80642478b733e0313307180f40183ea1ecba180bcdb8d7a22a05e65827489b82ef8b9b3029c177a4bc75f680bbcc3a8288e05c7da4a759302d5dc7dcfcd8168fcb783b800ab71ae4de09054df46be9e582a5fd95a43981492deb6d2000a42c5e7c2f4051e775f7f6e027cade7cb84813ddc25197f609bc6a4c35a20470d394e9c002362cba6977011356c0a95c808829b10ca980440e6e092970217ab1ac198c109700dc597c080ba8eee1f403fd6359d3b601fe2861af42c0fe9c7b79c3607f49fa523e603e7cc41e35001f20f26ed4780f7477faea1c0761eac97ecd0392290ad97501c1b90fff7400dace2a892a006c953c0f1f6036224dcf27401ae3566ee7880d10a239672406783f987c0003331b189bb98198e76d4b3e00cba052096860655212ed2f0032906653588019386610b6480c848f16e67c064073d12b28031f4e57a80e018d010e81c200beb96349a7005ed2b5d3c4802f1721fac8c017798750511c0bb70031cb4005bb12f59dae02dc2a056a2801692ab2571300b47e5bc1dc00596aa2b1c3c02c4f29a670c0161abb812f780afc05a454a0057c44fd910002bc5431369d015b2959215000abb026fb1760551a297222802a0cd885eca014b7f1d169d00a53f525829e05253e9a2ccb02925bd6da40013d6e75aba1009e7436d1e4004f1fc2bbf940278dbfa8aaf813b6d84df0e8095dd34a6bca04accbf68390025423af02d4012926504844008dffa897bf0044b72c05c7b022391d258d201076076281a0080ba8eee1f4039943c3e2a301c914856cba80deada5e754806eef2ddce380366f6fbf5e001b169290da800d55231373780688511cb39203432e10ecc101a11ec6663000ce9c0dafc6006615351fae0032bf19071b001901cf44aca00c3bb55367d806165f53d60c0306e991a7ac0183681e894100bd89f56af8805e38d5a755002e8ad8de44001692d07ab7600b0d5dc097bc0578a8626d3a02bb4f9f2d6a0155ebc3d6ec00a9c3f563c00054ab02094d802a3d684f944014859afe4ef00a3ed823a3b405056583139c0247fa9cda44011bff512f7e008d1a6b1e9c804638ec36d500231927098e2011441b3a2a28088e4749634804396a6347da02131b75f36c01079dec72280083b03b140d004073cf1d8c00201b8af657200ff0e2cc1010079d5936e02c039fbaf24f6001c35f3c603000dffeb913ed006eef2ddce38036193ab41a801a73731015400d33749f7da806970cee652003481e4da2ca019d2a997e5200c4b8c703840061ce10e0de00306d03d1282017a4d577c6200ba4319f62a005d15b1bc88002e1d3bc11c8016a8e69b73000b49683d5bb00591b6969df002abd787add80154e33ac5f900a9c3f563c00051b7e8bff80028ab19fc8ec013527513e3300993f3b1d38004c6dbca1030023702d3e8da011a64f6f23c0087d45d232c0042636ebe6d801db1e1e2e0a00ebba14822300726c3c2f82003825a864c8001b80efcdf6400d79cf93c2f006bae30dfbb8035c7972a28001a52c06a62000d15e7dccd000672c7f65660031f47db77d0018f96dd7bdc00c37fce718e005b32b8522c802d25a0f56ec015d5272aa6800a9152dc4eb0052dd15bba10025a57d3b2700124ed95c04800918a57f27e00486768ae4700234c9ede4780111e78548680087d45d232c00427aabc4500020e26e6c9b800e4d8785f04006d218d710c003660d1bf3c001b144c29acc00c9c2da5d900063e5b75ef70030018722700017c83bcc3f000ba444e04b400578d4fdc800027843ab7080013b540bda500091a32a05c800484a24108400223cf0a90d001092f3f276000808cc1bc74003c447f4515001dc53424db000e7a6a36f80006f110d612200364d52f870001afe7f5058000ce1a945db00064d2d18304002fa7c9b57c00174889c096800b4274cd8b00057332c88fa002468ca81720011833ab33a0007c53570c18003b02aff1dc001bee4b5675000ce13d7a88800621ebff8900028c2598ae00011a848979600084979f93b0003e29ab860c001c013c8020000c49db75a4000600fe7d558002e7465edd00012c6f2e6fc000803c3324a0002230c21ad0001007866494000738abc6e00002111221e60000844488798000110daa8d40096e3ac1501014968dd251880dc48b41b8840ff9499ae002093dcbbfce010736943a616083ffbb8f67b8421ba7ea785a214c48556be010c3da7ae5b00866c228fbd004351f6a1996021bd944f817710e5bcb071db089c3bbc4f58044f67376520022a64db16ca0115946aed4e008afaa33ac70045b7dc07e920231512753df011b216171d2008e3ec59c5c40478955a17a8023dc88e70550120a20dc31700935e7c127d004a9936c5b2802607198515d0130c62fb7ea009be4c0f73774516d3f95f66028f4b3faf1d014cd7c4553c80aae1688fc79857326d57e3402d2587ebf960169ade68f2700b822ade96e4062da7f2becc03a6b79a3c9c01
end PortableWeights0

namespace SharedK0S0
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![4,3,2,1,0]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 601 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0xa43a9e3f5d4cabaea407e75180239db091ced42ae75a0373a4,0xf3ac2011d60834eb02eb757a0bbabcb91d5830eeaa9387542,0x12bacd83dd65402eb280c75930fbac6df5d63036eb14117589,0x4bbaed629d75010eba6ce75c22b3adb081d67e4aeb3d44759c,0x38bb0d1f9d7fabaebec1075ef063af6dadd7981aebca0675e4,0x66bb2e2f9d90042ec7d3a762e03bb16bb5d8b000ec4952761c,0x7e3b40571d9d810eceb0e7674073b3703dd9b43aecd5917664,0x703b5f091daf57ced788976a49c3b4c069da3c24ed1d6f7686,0x44bb7d235db810eeda12976ce0a3b66841db1c08ed8c1376bf,0x123c2d849e168a4ee84fd773a4c3b94399dc799cee31387706,0x103ccb845e45c3ef1ea1478f30f3c5204de1dc4af0ea0e786e,0x48c1ee3d60ee1e9071090837671c1a42220c902ef33e1d799e,0x4ac25422212308f08d8a884683842241861111210854598418,0x89c26a322133b2309893984bc7cc25d4e212c95909611084aa,0xb6c2a63e6152a050a4121851c6b428b4fe1412c309f8bb84f8,0x50c2c42b215d8f30ae15d85669742af56615730f0aa8688552,0x5d432927619389d0c907986364643171c216c2110b58bc858c,0x48436b0d61aca4b0d542d86a034c33b41a19c9f30cd4958658,0x8c3988b61cc03d0e080486f254c37506a1ba5e90dd11086d8,0x74c3b907e1d56eb0ea95a874c68c3a247e1d08370e753b8732,0x7c3ce9721e714d0f2c0987942fc3c91e61e30190f16c8877a,0x5fc3f25121f73110fa82587d31ac3e910a1ee93b0f6c9587ae,0x88441755620b2db1038f4881a1043fbc721fd9d70fdd3b87e6,0x3c449426224806f122c4189101fc47f11e23e8c311b43488d6,0x37c4b517a2599ad12c05c893c54c49d0c624d19d126495892a,0x7ec4e113a26e0d1136446898e4e44c520a26090512e4538970,0x4444fd0f22778cf13b84189d6c544ea17227302b13967f89ca,0xc453681629912114b8308a421a451f176287b2714382c8a1a,0x7ac5670422b1dad156c0c8ab548c5554fe2a92d714ec598a6e,0x8346001e62fe99117d0e98be04445b138e2cf9211620f48afe,0x36c6212c230a2c91848598c1eafc60e2423031ff1815208c04,0x4ec64110a31f85518ccd88c64bd462e12231510718a4588c4a,0x3cc65617e3298071948a68ca23e464e2423269971914598c88,0x4f467b00a33d58519e8ed8cec82c6720aa3389d3198cc88cbe,0x8646a42763511911a7d308d2ca5c6920a63422551a0d3a8cfe,0x9e46c30b63610d31ad9068d681dc6b13fe3580b31aa0998d4e,0x4846e641a3718d31b84b78da846c6d034a3660e51b2c268d8e,0x4647051e638089d1be09d8dea5d46f332e3781e91bbd338dce,0x7c79aa0a3cd2ad1e381d8f1aaac7763d23b6a8b1d58e38e88,0x7a47c70a23e18171efa908f7c8747ba35a3d19eb1e800e8f3e,0x54c8071724031c71fe0348fd0b747e726a3f308f1f583f8fa8,0x37c82e2b240e0f320655d9028684810256407adf202c689014,0x4e48422ee42010520f45390786b483406a419e0520c012905e,0x7ec86531e4309f321813890b820c85b44242c12b215c82908a,0x7a48df2a646f08f2228a1911038487818643b0d121b44e90d4,0x9dc90b3824838e5240cd1920446c8fe2de47d12123a11091ce,0x1f492c192495079249c5c923c2fc91a0ca48c05b2430139217,0x4049533ea4a7a3b252c14929546493c1e649c02124be4e925e,0x2cc98a2a64c4921260467930015495d3464ae10f2560b892a8,0x3749cc1724e492b27009d93782149ba0aa4d297d26802d9338,0x30ca311c2517943287c47943a2bc9de13a4ed06f27445f939c,0x884a4f106526271292cf9948e63ca463f652109d28f4689474,0x564a8b1be53ca0529dcd694e6414a6a2ee53393929949594a0,0x2e4aa12a65500d12a74ce95384aca9834254babb2a4c79951c,0x2d4b070ee5748b32b803f95a623cad119a5608692afc55955e,0x584d202866820c333ec5596c6444b5116659d1212cc4919632,0x71cd941c26c6111362c429af444cd751a66b88d334a4e49a48,0x74cdcb3366e32973709069b824ecdb81866d307f3674479b2a,0xa2ce362f27171c738b48c9c383f4e173a6709ac93849069c12,0x5dd02527280ea054050ac9f18344f8344e7751593b84709c6e,0x12d0bed8685b01d427c24a0930950453d6817a4340b956a04c,0x3451ba07a8c91234344bba1a07ad0c804e863cdf431d02a17e,0x1d52c815695ba154ad888a55c51d2ad1a29328834970aca386,0x2bd31907e97f4294bd6c0a5b6a352d649a9690af4b4438a59a,0x4453461ae99f0ab4cf473a6587253273029919194c8852a63c,0x58d3732269b78d54da839a6b251d3581569a80c54d3c44a68e,0x4653c545e9e21c94f00b1a77608d397a329be8fd4de0e9a6e8,0x18d43a106a188d74fa4e3a7d05ad3e02229ef8af4f3852a792,0x1055d7a72aeb88d573c91ab9c37d5c616aae2883537068a9a6,0x2f56791beb389eb59c0bbacd048d66705aafdc3b57dd02abc0,0x38586838ec3008f617c68af6a5657ac106b898d15c289cad04,0x3f58d0232c6593b623506b10846588314ac3f8af61e888b0d2,0x23d90a222c81069640430b1f21fd8f017ec6f13b6354e9b1a8,0x30d9921a6cbb11365c842b2da21592515ac90865647055b216,0x3fb336]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 128 128 0x407588547104471c74710477d4647380007973e10542bd17bc6824557abfbc1c4c0f41d7d4f0d0102a87a6e281004088e1d46004023c14383041d35b18e1122 0x28082398800838e3a88238b8c6b85820804283c40200005c388810040a3b2d00a080b0f2fe9c178191c1ef6af551a0b1deabd40a087cebe0420e71625d 0xb8bcc83709dad5c4daad1b20255d63eaff4521329e38b2fac65c44c9a5091f6d223e23ed146b7b89bb91282a23d6c454088821108ba0f3dc0bb8814 [0,0,0,0,0,0,0,0xafb843f5609a7a45501c4c9188f,0x21a8201c4c8e81f,0,0,0,0,0x8a9341320d1f78a23c94440180e,0,0,0,0,0x16b268ee265e40f4280e,0,0,0,0,0,0,0,0,0,0,0,0,0x54de623aa6394cc66740fcb8a096d1390e3,0,0x9f638bd45d75c692b6c877d77cca08432da4e4d5ac5a84895,0xdea50234751e7a5748fc5903046,0,0x13e60b57c92758149a8280f,0,0x1837e0dafb8fa8fa2e5d6179c1a8627e474744586a742cce63697d732061821721e1a5f4275083c,0,0x4b009d5f6da6ab53ac2a4d4b444c6815,0,0,0,0x46528028ed,0,0,0,0x27741e9984c6ba0885,0,0,0x11f5de469ab45341050b935052,0x4fca45f71e107b842fd7b5e3b2bacb70b589d09684527065c084e,0,0,0x68c451680e,0,0,0,0,0x997198ec1f1ac14c2a260ec4a4d884,0,0,0,0,0,0,0x26f06dc57536aa8a2a451d329d01c2012da123b24c5aad898,0,0,0,0x22ae482dc2039cc,0,0x37eac0ad5309a5017a152d81a4d06c0f1080e,0,0x13da8d7a87a546e98ad0b5344fa66260213d0b65c074760e81e,0,0x685d71cd47b7a2cc4757c2e8207484cb68e80f,0x17b7e07bc66eb2b5c341af17b50c5080e9408124488f7869,0,0,0x4f40ade41c118097ae6ab6224853c4232ba3b2146b93889,0,0,0,0x9dc37b7abb530123b0144c03816,0,0xf5b54032f8065b01c4d1081f,0,0x13a4635548e5b06c760581e,0x1e9724720a2e18bce8219cc1b2,0x26ef33b52716a42,0x3a6f20ef96dd308b566357c62ad84cf10c8ec,0x445d645aa6435302a99825281fa08] ![55239967241227240000,-839031067200350500000,-1976295741502018880000,-5303087287963992800000,-1979478788677480220000]),[![0,0,0,1,2],![0,0,1,1,1],![0,0,1,2,2],![0,0,1,2,3],![0,1,1,1,1],![1,1,1,1,1],![1,1,1,3,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 1024 1024 0x40758c747104471c7471047754647390407973e10502bd17bc682c7478b5bc1c4c0f41d7d4f0d0102a85a6e2a1014088e1d46004023c17383041d35b18e15a2 0x801388823b8823838eb888238a846b85820c14e83c40200205c388814042a3b2508a080b0f2be9c178191c1ef62f571a0b1dcabd40a087ce9e0420e71625d 0x198afbb49b84d62d2cc9b20e82c3da7abf036ac00caa6806a933fa2ac9279fc09e3f4e568be8ed1aa35bba8994b22517388f95214fb583c1a207bef817 [0,0,0,0,0,0,0,0x134ed57c6a7e28a94076a2c2967a58b91101a3b564884,0x12aee4f13b4823a1030422543c81f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x46abac732740299cc139a2e23dbb84e,0,0x4fb0ebb492ef14aa2b33a084ba4d41d8ec20235c2d40f816,0x47eb9206ed56f1a509167a4098ed046,0,0x532b210e2c383ca08f2e5ec12970,0,0x7c8b86f5aa98a108e087886a0f9d0f56732b19b2d225f4aa9710ae56b5c95411f9ce444fb8cbc2e305338b906332a1381c83c,0,0x530b2f73aafa199708924d72389a,0,0,0,0x11aa9401b8ed,0,0,0,0x17a69980ca081f635c31885,0,0x1fc6ac038a7e2fe8a807a0908e78c45c30cf38c1,0x573bd4672eb825b0eeb2a281a9e22ae4d5aa852,0x6e6bf0672fb99caf32eb27425a78e8b08100797dc0e32ecb8b9069,0,0,0x687bbb7f6a913a96c4023b4db89ba9a2510d884,0,0,0,0,0x662af22f02995b63b2958d60a656a2100f81e,0,0,0,0,0,0,0,0,0,0,0x10dae18229d0,0,0,0,0x1a2ef50ee0e98e90db888abe41aaa8981139e836a79863038805898,0,0x4f6977bba98aeb8a6b4a6cecbe02b213182681e68207487083397b2665c0608ec,0x12dc28668e8b14d9b25e21382c83c,0,0,0,0,0,0,0,0,0x6b3b542365c03e898,0,0x45bb5446acba15a663aa5b0258ec,0x1e52eb2d4b923902d6e10cd8ae97d28a5501a894,0,0,0x4fc918bf03ea3e83de3d22fd2d62babe2aa81baa6] ![1657273541360146540000,-10422778483273749000000,-4421350338077649480000,-49375337714594768400000,-16098899954133976300000]),[![0,0,0,1,1],![0,0,0,1,2],![0,0,1,2,2],![0,0,1,2,3],![0,1,1,1,1],![1,1,1,3,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 64 64 0x407588545104471c74710457504472900079f2e105429d57bc68245538b59c4c040d44d5d4f050122887a6a281014088e1140004021c17280000935b1861122 0x8082388000838e388822888c6b848000042838402000054388800040a2b2f00a080a0d2be99150101d1ed4ae551a0a17eaa942a8874b9e04208516849 0x6fbccd2e3dcb84cad5e1b4b7ecb39b1b9ec205a429684b59eee26a6a99bd65f489349246d78fb323b3d8d47a33ef8a2ba2532880de1905863e60d70814 [0,0,0,0,0,0,0,0x47b864ed553b3606cbc1b191b2154123ec686d,0x152d24eaaa127a428840607c080f,0x4ca4c88a4895c8d08a88699a121da1c82e66c5d4296d15f144123109723ec39ba8e40b10ad262001df886d05402b013009005,0,0,0,0x162d2c5b2c4eb6c7e4094f132063b048e4060d40cd881e,0,0,0,0,0x519344226548859207ae80e,0,0,0,0,0,0,0x4db36f6c64bf4b708a420e8b08787d069e911f86364b80e,0,0,0,0x172cd9aab08e658396d1492233cf8a2,0,0,0,0x13ec92f4afbae36cbf0b212ef28a23a5a82019351030b5,0x176e48bc49aaa6e94219e9f6118380e,0x4ba4bab0268b35a006e65858da91b0a3edd8d90a6058026,0x46b21729aa29d6,0,0x13f23f03eedefa0ec98b9296b20a189f89d3096d8e30558b904e03c,0,0x138212d299b2d16c6abada2ce2b62284a890e9d6065b05ac388e815,0,0,0,0x16af481a50022641846,0,0x4e608b542ec24a7009e81a6a06302881073,0,0x13dae6ee85b2f2ccd2a616885,0x4ae98ab08e9089a001ba1110a3ed78cf6e3052863,0,0x11ef506b7aaad245aaa26826036758993542211d852,0x42bac8ae401b862f32ebd293979d0662e66863,0,0,0x12f4124d018d40d20701e1903835,0,0,0,0,0x1763b308d6,0,0,0,0,0,0,0x19a8215898,0,0,0,0x10ae1819d0,0,0x1e6a98c934,0,0x4e69eabe2b482aa8aa981a5f128ec3a358c899,0,0x1def50fbaee2de8db882874870a1852,0x13ea1efa0f785bbaf2eb1cb9076e119ac8be8b0f8b9,0,0,0x13e63d03ca3a61ac84b000abe8a9aaca24fa5390895,0,0,0,0x4ab8e378025f01898,0,0x18ad529b2e1e668197c1a4d41898,0,0x4f20ef8ee0e9109e8165b02898,0x48b92cae184b84342068b249d0,0x4fbcc3c22ac202aa622998968aa4e3290899ee,0x4cb567aaf83898,0x10aa9b6a66869400a08] ![47744957288914500000,-317199250474395900000,-1206496456478459320000,-1352753168529611160000,-1647715619173235000000]),[![0,0,0,0,1],![0,0,0,1,2],![0,0,1,1,1],![0,1,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact h.elim
def c119 : CaseData := (![4,3,2,1,0],.fixed 1 0 [])
def tree119 : CoverTree := (.split 0 1 1 1 1 (.split 0 2 1 1 1 (.split 1 2 1 1 1 (.use 0) (.split 1 4 2 1 1 (.use 0) (.use 1))) (.split 1 4 2 1 1 (.use 0) (.use 1))) (.use 2))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order119 : ∀ x, Spans (orderRays c119.1) x → 0 ≤ signedEval (raw features 0 c119.1) x :=
  covered_order _ _ _ _ _ tree119 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c119])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c119] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | h
  · exact order119
  · exact h.elim
end SharedK0S0

namespace SharedK0S1
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![0,4,3,2,1]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 563 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0xa43a9e3f5d4cabaea407e75180239db091ced42ae75a0373a4,0xf3ac2011d60834eb02eb757a0bbabcb91d5830eeaa9387542,0x12bacd83dd65402eb280c75930fbac6df5d63036eb14117589,0x4bbaed629d75010eba6ce75c22b3adb081d67e4aeb3d44759c,0x38bb0d1f9d7fabaebec1075ef063af6dadd7981aebca0675e4,0x66bb2e2f9d90042ec7d3a762e03bb16bb5d8b000ec4952761c,0x7e3b40571d9d810eceb0e7674073b3703dd9b43aecd5917664,0x703b5f091daf57ced788976a49c3b4c069da3c24ed1d6f7686,0x44bb7d235db810eeda12976ce0a3b66841db1c08ed8c1376bf,0x123c2d849e168a4ee84fd773a4c3b94399dc799cee31387706,0x103ccb845e45c3ef1ea1478f30f3c5204de1dc4af0ea0e786e,0x2741b21a20d78c3069870834850c19411e0c902ef33e1d799e,0x4e41da2560e2a2107104183829c41c03e60de18f06ecfd836e,0xaec2081e610195908006f83dc8141ec35a0f4105077cbb83b8,0x1a423438e1120b90858a9842a34421233a10892b0834d08418,0xaac2a655a1471eb09f09084bc7a42550fe12408f09189a846c,0x5bc34824219b2210cd4f4865a54c32c38e16c28b0b18f4855e,0x8343681a61b305b0d693b86b27043551ca1a89a30d408d8698,0xf43823221be93b0de80486f28643782561ba8350dd2f986d8,0x43c3a62e61d11010e8427873a8f43990461cc6970e2930870c,0x4843cf03e1e74cf0f380987940643c58aa1d583f0eaad18754,0x5844080821fdc6b0fcd7987dc25c3ea0961f4cb30f60a987ae,0x74c42c3222140f3107d06883890441a3e620bab31039648814,0x3c449426224806f122c4189101fc47f11e23e8c311b43488d6,0x29c4b81be25a8bd12cc5c893c54c49d0c624d19d126495892a,0x3fc4e55ca27089d13706889b29fc4ca11a2639391314f78982,0x16450d22227e87913bc6789dc20c4eb02a2750b913981589cb,0x2cc53706229b6e114c8908a5c1845210d228f8bb143d938a1c,0x7a457f35a2b61eb159c108ac74145630322ad5231554288a76,0x91c6213ee307ae318395b8c0c8ac6052222d89c7167c908b10,0x64c64115231f86d18cd8c8c64a5462e31631528318a4f28c4a,0x8dc66341e32f93f19587a8ca601c6523323288ed1938c48c8a,0x1746845063419d119fd248cf601467ab6a33d2cb19d9788ce4,0x4346e10be3661bb1b1c3d8d864b46b14563581f71aa0af8d4e,0x5b470527e3808c11be0c98dea77c6f33123782571b9d328dc6,0x97476d5763b48f31d90ac8ec250c7582f23ab2111d18708e88,0x90c78e0763c6a051e30f98eeeb6c7761a23b9b0f1dc9598edc,0x89c7b235a3d19771e800e8f3eb0c79e03e3cd6871e68d68f22,0x8847c72b23e226f1f0cf98f7e05c7bece63df3251ee8c88f6a,0x4848071863fd0e11fe0a88fd0b747e711e3f31111f58958f90,0x4148453d64200a720f01a906709482f2464170b320416c9016,0x4848e84424739e9237ca991bc44488a38e43c1212184f490b0,0x16c90c04e485e77242ce0920e39490334648111b23f8b791f4,0x8492f93a49787d24b06492541e492717248f0bf2468329230,0x43c9582e24aa101254cfa929e8ec94b0524a551924f0799270,0x5f49a00b64ce0b32628a9931248498119e4c00552574d192b8,0x1bc9d117e4e70dd27305c93924ac9c02764de08526e82a934a,0x274a3d1a251d0c328c470945e50ca1f11e50e8af27784e93b4,0x4e4a65256528221293c4194989c4a4b3e652398f2918fd9484,0xaeca931e65471592a2c6f94f2814a7735a53990529a8bb94ce,0x1a4abf1565578b92a84a99540344a9d33a54e12b2a60d0952e,0x484b3124658c8b52c1c3b95d22ccae00fe56988f2b44669582,0x2bcd162226828e13410e399f823ccfb1565b19112d44599674,0x4ecd713a66b80fd35b08c9ace4ecd2941a690119347c529a36,0x34cdb81566d388f3698889b3c1a4d9d1866ca94336305f9af4,0x344e7f28671ba1138b9169c24a34e0e2c27049613704e49b7a,0x8150251be80e9eb4070bba02848d0131a27951593c84419d10,0x12d0bed5a85f24342d8f5a16a07509f092824c25411561a05c,0x89d1fa07a8c90d14584aca2b08150d004e863d39431cbba17e,0x7852d120696691f4b20eca56e61d2b653a9570eb4ab4aca406,0x85d3235469911a94c78f0a6320fd2fe85297ae174b6d6aa5a4,0x2a536a23a9ac8eb4d60eca6a024d34f1429a38f74cf8a4a658,0x3dd3e932a9f01bd4f1118a7804353bb0469cbd0d4dccb3a6de,0x2355cf246ae70df57185aab8a20d4dc1a2a6986350e841a862,0x7ad6702eeb34123599c16abf70ed5f740aaf0041575e9cabae,0x23d85f1a2bda9595eb041ae2634570a272b410bd59e46face2,0x4ed88d41ac42119620c52b0fe2bd87a222c348e161a0e3b0c0,0x1a59010c2c7c87f63c05fb1bc4ed8d53a6c6a0fd63408cb196,0x44d97210acb6885649456b24219591c156c8588f642888b204,0xfeccd8c3664869b2ec]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 64 64 0x34bbd63bbaa3b4bfd63b3aa234bec62ace97082e15eafded5162bebf970c5408f57ff6a8b1df5fcb0c5408f67fb55162bcb9f08281193131821122 0x4000009400114004008401040a741420100002210404040a2a0a10080081108202020a3a0e1008008221041040a541420420c71224d 0x13ae984b81eed1aeae686b42bab0ce9f81a6fe287b7a10e2774f9d19270bb9c0ea6f6e9b2d268be96c5658f88f0b234a18be1228bd8537a11fc83e420f778249207ba81dd205d8814 [0,0,0,0x70b2b1ea4671c5c842088cf1a311a89207b1e078680f,0,0,0,0x14a0f0881f,0x102ca9ea892e9fc39d0025b4683c,0x135c30d42b984a0086798601f975fa53bc92dee37128d28e289d885009,0,0,0,0x12274499a2128060f56814,0,0,0,0,0x60ae372a33ca6e2671271869c3de084722052e80e,0,0,0,0,0,0,0x579d00e7185f04e788c59224fa863060cc980e,0,0,0,0x13a02a00e9e06a1e4258c094e6a0980824,0,0x4a6a0a542242e71c6d68917105420c8981e,0,0x1386d6df0dd0d80cf0ae509b33644440c38dd422ff48b105d,0x1aee2bab801eca9ba8922e1d9ee2041dc4863360f06815,0x13943402aa24292855d9e60a4b431c28a2062144817,0x41a8c0e704a8b106148481c,0,0x4e88dfcd08c7cc54c3cbbcafcad4960d9c31655a45c44f19110b746216c86dbe1ac19c17a384e,0,0,0,0,0,0x112ca82b0576b445816,0,0x136c34c22602850a9d01353628c483c720c85825,0,0x14ee28d584962322fc58a33e0ca4827,0x7daf72966e9e08c87a10ea80019c60b5,0x106c113ab012a21ea540268b68cf044,0,0x70ba62ca0711e1b4f86b054,0x106bd8bb0b0049bc36210283f,0,0,0,0,0,0x186c10bc0b825ac8029bc68f009c,0,0,0x17ab883a79,0,0,0,0,0,0,0,0,0,0,0,0,0,0x13640ed188e029c3261b5b84e,0,0,0,0x4e709b7c35882a3085869dc2670df974,0,0,0,0,0,0,0x4bf19ac86e9e09a99a141b84e5883880,0,0,0,0,0] ![-2034000927035600140000,1065851174482814560000,-158027722732337680000,-1245651807882356320000,-1486276084509796780000]),[![0,0,0,0,1],![1,0,0,1,1],![1,0,1,1,1],![2,0,0,1,2],![3,1,1,1,3],![3,1,1,3,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 1024 1024 0x343ac63a2882343ac42a288230388003eb9f082815e8bde34123bfa79f0c1408f45ef1a091dfd3cf0c1408f45ef341023cb94080011d31b18e1502 0x40401c40410840411c4241094000002141c20100002e1c404060e0a0e100800e170e202030e3a0e108800c2e1c41060e741c20420e71624d 0x12eacae1fb2267ec87a3ae4406b2f56a720c294a53a1cf8274f679d182671ff89c0e5a6809796a6963c3ef8a204e0f1c480ee4602aa3809 [0,0,0,0,0,0,0,0x14ae0f09681f,0x10ead0096118a3822e0a23ac5a81f,0,0,0,0,0x13b2c145bae42a29c81e9d399a7305a9a7102,0,0,0,0,0x654b0526e733569c201a7017a947a223cc1b80e,0,0,0,0,0,0,0,0,0,0,0,0,0x137028852a7606d43496d9065104144b8f308f35e17d2984e,0,0x10ded0a12ab70faa3a3fa8c0bb8c22c6508afc36148a180f,0x4e8898b8a36411d3163ac327a487763a1194e81f,0,0x75fb80372d0842ab71b65ac1b80f,0,0x4aaac39ae7e0629c7faa68844c4442f45a8777ba1b41aed584e50a0f05b81f,0,0x41db2397ec82b3acda16b14a73c0a8e2d6a106ceb99a608906f3c61486d80b,0,0,0,0x457a822229e03c8f305a2c40b81f,0,0,0,0x129a47aa0802a3646e7600f8a3eba22c1b81e,0,0x4089c71a268084871044,0x44bb2a6a6adf49a8406e6989e96b51a2bc5880f,0x428ac34ee7e21086dc9e17c1883c,0,0x4c38bf0be8bbb06adea6eb09309c61160be09c,0,0,0,0,0x408b1024ec1045b022f02e0a125186a8f2,0,0,0x10a2c10adaca0be0582b80f,0,0x426ade2d4116b08ae06096c68633836870,0,0,0,0x1662d8848a7425415e7e0789c2052688828f27223c1238ea58a0f10f81f,0,0x6ab96c,0,0,0x4b8b224269d23aa1e2d2870908f083a05cdb80e,0,0x747b9e390b6ee28e20cd128a78ca28d0fc9cc0be7085d87596c,0x4e73b9b0241ea32e6a386528d8ce9a66de2c417670846,0x4930668e28ea,0,0,0x138627ee00df8d82eab42226ca95cac52bb2a82dea304ca8226a1b810819e2bc5088b073,0x4bab2af62c424faca17c97633a0b880d0a1c0cd862,0x4d1ade126b082896c,0,0x6adba6026d1811ae66f6510358ea,0,0x47db22318a26c20b494bacc072b103296a0e0,0x4dd1b2b2a32831e3142c82be2b42aaa09989d825e7404a1f3880cc61895b808,0x126646e8781e96c89e5a9c0817,0x1546e98e5266b62fb6b9bcea521f634e3a82a81e,0x136822ac8975b084329d0908a8a1e3d6870579c7190,0x1226e28d70d40d3bc4b40076c418fa8228e9e267a36,0x4e80b7b9e36e35afd6d18cf8a909f9a9a7867e9d0d6a34228] ![-10365758005005553720000,5579551469741143720000,-11274852113290833800000,-45609186897325235920000,-12690453831502100520000]),[![0,0,0,1,1],![0,0,0,1,2],![1,0,0,1,1],![1,0,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 128 128 0x203ac63a38a2b13ac63a18a23d3ec63acf9708aa14a8bd655163be2f970c150a955ef3a8b1df57cb0c150af55ff35162bcb9f082a14911b1861122 0x4009404114004009400114004008401040e541c21100102a18404040e3a0e108800c110c202020e2a0e1088008221841040e141c22420851624d 0x56dc581b44256577ac292582f5b0281560f2a0f1d3a54a3e6d43d2279b4ce1069a27b320525f6a4b6668f2cb17c162c3944e6887d0d07b6e0d4dc0bf0814 [0,0,0,0x1156205344ce4480e71c6d44e04141451b6892950be9a139340f2180f,0,0,0,0x5241e1281f,0x9b78bb2a1f622065b44a42c1e0481f,0x134d4161506b2cb05d55513012e11932a1e2001ac833202eba658d0ca7619210c7911440f60b00a86a0d4cc15f7809,0,0,0,0x56d9592a74272d872350ec0f30817,0,0,0,0,0xeeb432e32885f4f03990e71864e158947331d73211c740a2a80e,0,0,0,0,0,0,0x22ec45353c0f5b29c6493722e6212da3549462c8893063,0,0,0,0x51d868daaa2b43c5658c1ca74e826,0,0x1576e06a062c409a824e3da9b8117890e2d217c5c270190481e,0,0,0x55d950a96d571aa1020eea60f0ec0fb2816,0xdbb0d2ed2421aa1346319e82288b43e87835,0,0,0x4e8885a11879778fc0ecb299a11d113750e3b21b594232b80f,0,0,0,0,0,0x48bb54be098f3,0,0x11f714764807479de82a,0,0x4e5c510a198bf111461a0a984138180f,0x9d30cacb6d55452c265b3646285a8250280e,0x4b4d14d8cf044,0,0x65c272283c,0,0,0,0,0,0,0x17f6209ec10bc0e4a3138ea,0,0,0x226c10041a0180f,0,0,0,0,0,0x9a308a741fec1344f23a84c5107809,0,0,0,0,0,0,0,0x26c8a2c12cd1b798b1,0x69db83eab0254252534993266acca7068ea,0,0,0,0x266016caa259417e16830aca2c8,0,0,0x89b021d5bcaa8f82c750c89c,0,0,0x137e3743567565063c6285ec57c5690aa0844e11286c,0,0x9d41d21d01cf1ca1b17db4433e334e15bd56931b4f3068ea,0,0x1390497147106b8a29e12d1b09946,0] ![-2642622593395647120000,1905562699360167920000,306598678531113640000,-3898200039430288800000,-3016938247118645240000]),[![0,0,0,0,1],![0,0,0,1,2],![1,0,0,1,1],![1,0,1,1,1],![3,1,1,3,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t3 : Tile := ⟨(fromBlocks 256 256 0x203ac63aa8a2b43ac63a388220388423ce97083a15eab5675162bead9f045508f55fb328b15f57cf041408f55af141023ca94080011d15b18a1522 0x400014000109c04114024139c400002141420100002218004040a2a0e1008008150c202020e3a0e5008008aa1c41040e751ca0420a516249 0x13bba838b3ef1b2be7b02f1ae4cea7ecaa74d3a6fb7a10ca9dd7e9d1ab9a2a098cda97efb95e8a926308f2b98936e872fe835f98241980ead809 [0,0,0,0x1829d82696d3881e5280f,0,0,0,0x1b4b0f0dac32da5822e0b8f2438a27f89d077,0x149afb0ba820b9c6c89111b85d1081f,0x134d2f726aaa24623e83a001f21d62f9c71b9163117109de8f70e40d22e8c5228a209845893063fa83c7a82bec817,0,0,0,0x1399d14c926188f74a81e12817,0,0,0,0,0x15db05989c2cf9472f8eb6480e,0,0,0,0,0,0,0x14ab0f2662253ea154696c1391290d5248bf7f89d778810483c0a80e,0,0,0,0x111ae644a153ea104f8bf1c8a21080e,0,0x13903504eac329ad1a58689d8418f2748bf2381e,0,0x111b602ab4228eb2a8c419c320946d78b1868af,0x1b5afba2ac357a821b40d96c11d369110c9328a20461a81f0d80e,0x119afd2ef28830a7e12a1e129d117d14e27926078f7d08c5158bf005,0x133cc3aa8009c30c9840395f0bb1c8b1,0,0x13a224b643402b920ab72365f9f8113788ea0bd06d06ba184e,0,0x13ab04e4acd2842ba6e339d05f9c61b3349a65596d1030e16087306f2b81f,0,0,0,0x118b1162a820380e,0,0x108a14549c62996d8482a,0,0x10bb102d538a821ea139d8098b1198a308f7585d,0x10db2be5afd296eca1e7ba000e9c71730a8a287881be84a,0,0x12d31aacd26a71a14ca9a60396d228a36d85d052,0x109b8a64b64399f80e8ea2684e,0,0,0,0,0,0,0x14db042f02e02de239c3128f2,0,0,0x117b0408a1105825,0,0,0,0,0,0x194b46c6b3ed3ae624c0f9f8539a25f8f251809,0,0,0,0,0,0,0,0x139c75b64d4b42dab10deab73ba8c238248ea3684e,0x1c3ba89aba42ed34ae80dae4d8aaa254559f84084a,0,0,0x1386374edb603baa829c0da8c2261d9dc788af8088b0892f87300834,0x1ea984,0x10e9467e88a,0,0x141b8833417b0219ae62497e0c8f2,0,0,0x138037e36c35632831402a8c20c169dc07984,0,0x13a664ba43a039e394bdb883703683626ab46caae82a034a7424219a5e98c228ea,0,0x1f5b8a35c,0] ![-3981027145969818560000,134318356701191080000,-2152085154763957840000,-6300751588627460280000,-5949430393358857040000]),[![0,0,0,0,1],![0,0,0,1,2],![1,0,1,1,1],![1,1,1,1,1],![3,1,1,1,3],![3,1,1,3,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g3 : t3.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t3.rays.all (fun r => decide (costOnRay (colList t3.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t4 : Tile := ⟨(fromBlocks 8192 8192 0x202ac4220802203ac42a288230288003cb97082814e8bd635102be2f970c140ab45ef028815f13cf0c140a954eb0410238b95082010915b1861122 0x400014004039c4415c424039c400002141c20100002218404040e3a0f100800c510c202020e3a8e1088008aa1c41040e751ca04208516259 0x3bedb76ddfdb0d2eed7999369189bb2231ad843efec16e4b5f7d55ae44df542dbe29ca667401aec9e64a9ce667c671ccf7340b319833664c0693a5ccd432d4dee968ffdcb1e2e657a1e31a11358bfdeb452402a288f4312693f853fcb41a84760ada5103c4fc80e [0,0,0,0x24d8a671d84b84c1276a5b40cd1624a080f,0,0,0,0x26688d9afbc465330e9a8000ff2da23a1927438a2077,0x373ead312555b85766981c32d817620281f,0x4da8cfd6bd666b1130f2aa68cd3f1305e128f88948546d46b10973402ea27221220a1f81f578c8d20c58dd44984083182c02a025294a0f2bd505604d5f4817005,0,0,0,0x44b560a5aa038a85b55ce608525b43a11ed0564e5814,0,0,0,0,0x3020b036de4e10e03f8651f9b11e624c814,0,0,0,0,0,0,0x25129e67e3ca75f122757fd07899280e,0,0,0,0x52494003c79a0152cb6b8b653801707844880e,0,0x2510299a66f0551a165a5b40291e449184e,0,0x268407db301a1d81442aadde71518224a38e694d31d1657c19928d0808b108b,0x198856193c06425b044423d75908ce3081f,0xa762b465cb4fc3d667e9a017e2d84b98be65b44a507513a9a183c033,0x80eac4111159a0b2a8c0e74d312321480d10680a980f,0,0x2fa3b642efce757333bab0cae495157d3f04f29c347acd1603e44c2f53370da0d7b6d84e,0,0x1460569dddab343f558a55051c02fa8cacdd421350a2a1ca34d41502d71d815,0,0,0,0x86765b04e51e666e8b1,0,0x1182cc10a665b1e1b1a24bc8a3,0,0x2534397a8c0c2cc122a22c47e714602a80f,0x4a5894a0f543c32d9c7c994c006b65b435494b17e6a2893,0x1511d0f0b7e71cde1340a238bf,0x222ab0425454601aea1041329e1c215f232852,0x540b3f131d86d,0,0,0,0,0,0,0x252ab042f02e0cb8d6f1cdab41ea128c1a580f,0,0,0x22f0b10777d681fc289835d02a04680f,0,0,0,0,0,0x414f6c868c3d3b0824c711cd1095a5323a31d401886d,0,0,0,0,0x8ccee08ec76442a8b18265d39517687158743442009d8f2,0,0x273c721c9eb8a3882f05c11b71ad1a70aa6b908d8fed3844288a4,0x17d9db219b2c41935604ca9ab722154612c13427081768a508c5c280f,0x13a83a63a43a03944efdb81b4059ad2129b680397ae62421fe17ccfc239668bb5129832c86d,0,0,0x4e18e00df8dd0db087f6c06ac69868eb042d9f0256295d94e141603a898da13040039620dd06f,0,0x4d1b5bc7ef912,0,0x57434383e88ea,0,0x193c58c29725aa4212d00438ea,0,0x971ae080c56f04c4b5e56e58c10ea9c9e012d43868ea,0x13628e75a45fb2d12d636815f5b0814c57315229869d010f3843343206798ea,0x2730de0b82208dbb21ea8f8ac143d53ba1a,0x4e88e706c171561fb7035c350fc0d980d7ea33bb54701f4a3422e,0x2341b82fce5bc204ad10cfab3b4e88409f8] ![-36553710924254814040000,44401486770975488280000,-147275196000741670880000,-222401607545462565040000,-177532003848133528360000]),[![0,0,0,0,1],![0,0,0,1,1],![0,0,1,1,1],![1,0,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g4 : t4.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t4.rays.all (fun r => decide (costOnRay (colList t4.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t5 : Tile := ⟨(fromBlocks 64 64 0x3dbfd62bbaa3bcbfd62b1a823c288003cfb718ae15eeffef5163bebf9f0c540af77fb7a8b1dfdfcf0c1408d47ff141023cb9408001193531861122 0x4000040000014000140000014000002141c20100002218404040a3a0e10080081108202020a2a0e1008008221801040a741e20420851624d 0x68b3d96c9fcb18d6c29bb04daad73a96fa9e1da1e7e775f9d81670bc9c0566e7298cf65b3092df23cbc8f0a634808ad2e28958857a1c78854e60f8f83562052080f [0,0,0,0x47a819d88a6d4383262079c80f,0,0,0,0x1de119d82b,0x11ea13d91d1a174381f,0x4e293b5c3402aa23822e2001751210c5f22fd28b57e28a885f04eb20d45817009,0,0,0,0x439dd0a70028f02a349781e,0,0,0,0,0x10e71ae9c2,0,0,0,0,0,0,0x102cadfa82266627185cdd8d58224c204b82b,0,0,0,0x12687929b94659418cf0a24c183c026,0,0x196a31a9c76205c9814,0,0x4e70d8029c30bdea2c6f88b,0x1b6a109ac89569b91a68e5f04e44a4191d763541dc78463e0cc581f,0x1aed717a1e5a76058c424417d8cf8e2d4c8a21a1502814,0x409c3122c5b873,0,0x166d90d0845c44c3e8f87106d,0,0x15acf08acd2c52bb2a829c226726d040fd8f6ca2be387306f3614818340207e0816,0,0,0,0x48a840e354288f02174180e,0,0x10ec1449dc2634c48a3,0,0x137e7ea0828bff223eb832020a8281e,0x1029e096069d806289b8935a17fd83c4e0ad9814,0,0x40b8628e065b418f60e2bf785dc61480834,0x13a296d90c562ab9b65950871,0x13a4b16884,0x4bf32af632b8bcae096b78b28b20b08af9cab83e228388406a,0,0x4de49b263002dc2c622ad0ba970c63a210583f,0x45ae20ab80b5088b4,0,0x17ec10bc15ae266b78b40da8d023c8273d888,0,0,0x15ab8818f2,0,0x4e04fb2ad2c78bbb0ab6,0,0,0,0,0,0,0,0x4d60eb2626c2cb6459dc32637e8ac,0,0,0,0,0,0,0,0x1fae18db0d585a8c3277069c3,0x4dd49b2a16bd8bb08ab612a343201888,0x45b2a0ac60b4b6acc,0,0,0,0,0x134c7aca8ab1e30e30c2fa1abd85ab62140e7704402e888ae,0,0,0,0,0] ![-1959929516912971460000,496049467186752600000,-936580614833453260000,-764314916211944260000,-1426746712815684940000]),[![0,0,0,0,1],![1,0,0,0,1],![1,0,1,1,1],![2,0,0,1,2],![3,1,1,1,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g5 : t5.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t5.rays.all (fun r => decide (costOnRay (colList t5.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t6 : Tile := ⟨(fromBlocks 64 64 0x3dbff63bbee33dbff63b3e823c388002ce9f18ac10e8fffdd1e3bebd9f0c1408747ffee8f1dfdecf0c1408f47ff141023cb94080010911b1821102 0x4040144000084040144000084000000101420000002218000040a0a0e0008000140e002020802020008000201c00040a0000004208516241 0x5ca78d69c87a6f6a99239b21a68b89a04656f28f2223c378d2ea28948a1a2215d835d60af98247e0278807 [0,0,0,0x47a8b9d3223c0683436078e80f,0,0,0,0x49ad2a001b93a5cc42408a2921dc1815,0x44a640a800d9d90a3146852,0x127d2604e8c87c86c46b86005c45004ac47c43440418d20c70c3022881e41d4386706505b05805404a2e0f04835b207c6807005,0,0,0,0x1827307814,0,0,0,0,0x13e71b28f7016ba051780e,0,0,0,0,0,0,0x1b6a1024c983c0a0d4098a80e,0,0,0,0x11634908c5,0,0x4a6894b29b51a680414b87d060d00c8982a,0,0x12a80a2fe98b1f623fb8730714a1483834,0x11a767097313912911da6314205a877221765852,0x12aa9280018c5a219c18c3835,0x13a2c4080b,0,0x12b0ea69845c43c2b7287d07bde1b41a4d84e8e11811008152e03df809,0,0x4b14aeca71c9cd1a6cc40e388b08906fda174780b,0,0,0,0x409d2326d028f3,0,0x4a2828a30e0d05814,0,0x10e0d0481e,0x12a046a1099aba32aa286983c16090180e,0x495059a2123021f417c484e,0x4ae5fa64ea2ec68b10af0e1cc386d,0x13a20e80128676e139b846,0x156c80bd8aa8d269cd692c,0x5dafc2d22d02cc2ca2c82c02b62b4faa0cc920112da35033832268be0bc09c06a,0,0x112770d9c39e4b16884,0x40a83024b1a8d6,0,0x12e22defab70fa8d623c248d62235108be,0,0,0x4ab0006a3438f2,0,0x61afc526cb2920163c048ba06239a88a,0,0,0,0,0,0,0,0x4dd62a79de9b889889085083019dc1270ed95a,0,0,0,0x4e70d80d3cd08a387a8c2581269b29a2323d8f84e,0,0,0,0x138638037e3ecf14a8c2501fc1e770e9d80a71c69c3,0x1d2c00bc0bb8b80b080abe0e77099c6163c048be,0x12d412a34a9c6123c848f0,0,0,0,0,0x4d5afb3ca6c80c78c50c38be80adcfaaf9a9d802730c9c01100e3c0286c,0,0,0,0,0] ![-2260350426710380940000,639215964751111700000,-519817076261518580000,-1451675896864046400000,-631759788266719740000]),[![1,0,0,0,0],![1,0,0,0,1],![1,0,0,1,1],![1,0,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g6 : t6.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t6.rays.all (fun r => decide (costOnRay (colList t6.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2,t3,t4,t5,t6]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact h.elim
def c23 : CaseData := (![0,4,3,2,1],.fixed 1 0 [])
def tree23 : CoverTree := (.use 6)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order23 : ∀ x, Spans (orderRays c23.1) x → 0 ≤ signedEval (raw features 0 c23.1) x :=
  covered_order _ _ _ _ _ tree23 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c101 : CaseData := (![1,4,3,2,0],.fixed 1 0 [])
def tree101 : CoverTree := (.split 1 4 2 1 1 (.split 2 4 2 1 1 (.use 3) (.use 0)) (.split 1 2 1 1 1 (.use 0) (.use 5)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order101 : ∀ x, Spans (orderRays c101.1) x → 0 ≤ signedEval (raw features 0 c101.1) x :=
  covered_order _ _ _ _ _ tree101 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c115 : CaseData := (![2,4,3,1,0],.fixed 1 0 [])
def tree115 : CoverTree := (.split 0 1 1 1 1 (.use 1) (.split 2 4 2 1 1 (.use 3) (.use 2)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order115 : ∀ x, Spans (orderRays c115.1) x → 0 ≤ signedEval (raw features 0 c115.1) x :=
  covered_order _ _ _ _ _ tree115 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c118 : CaseData := (![3,4,2,1,0],.fixed 1 0 [])
def tree118 : CoverTree := (.use 4)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order118 : ∀ x, Spans (orderRays c118.1) x → 0 ≤ signedEval (raw features 0 c118.1) x :=
  covered_order _ _ _ _ _ tree118 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c23,c101,c115,c118])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c23,c101,c115,c118] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h
  · exact order23
  · exact order101
  · exact order115
  · exact order118
  · exact h.elim
end SharedK0S1

namespace SharedK0S2
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![1,0,4,3,2]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 572 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x7e3a9c339d4ca70ea408975140239db091ced42ae75a0373a4,0x23ac1069d605c0eaf41775795f3abc335d57322eaa95d7542,0x7baca805d65018eb261f758d43bac609dd62822eb121e7584,0x53aea021d74ed8eba4ce75c22b3adb081d67e9aeb3825759b,0x3f3aff575d7d820ebde0c75ed143af3035d796ecebc89775da,0x723b2c089d8f9d0ec5c07762dc1bb16001d89294ec392c761a,0xa43b3e4ddd9d810eceb0e7674073b3703dd9b43aecd5877664,0x703b5f091daf57ced787e76a0aebb4c069da3c24ed1d727686,0x44bb7d235db810eeda12976ce0a3b66841db1c08ed8c1376bf,0x123c2d849e168a4ee84fd773a4c3b94399dc799cee31387706,0x103ccb845e45c3ef1ea1478f30f3c5204de1dc4af0ea0e786e,0x48c1ee3d60ee1e9071090837671c1a42220c902ef33e1d799e,0x7ac29055a13f2ab0998f484baa742463b211a1210854598418,0x4ec32713a1920f30c6c8c862e71c2e822216b1e90adc90855c,0x1ac3594961aa85b0d406986768343393e619a92b0cb0ba8652,0x7cc37d4821bd0090de50686f03cc37506a1ba5910db0e986d0,0xc043a60da1d08330e7411873158438c5921c52b30e181e8704,0x4c3ca17e1e48f30f180c878b6443bd3a61dc83f0eaa4c8754,0x16c3f20961f4c850f749d87b64ac3d703e1e74b90f38a68796,0x86441c27620d191105d30881ca5c40a0821fdc6b0fed2587ee,0x1fc47f11e23e8c311b43488d634c42e41a2161f310a095883e,0x54c49d0c624d19d126495892a3c449426224806f122c418910,0x4e44c520a26090512e453897037c4b517a2599ad12c05c893c,0xc544ea17227302b13967f89ca7ec4e113a26e0d1136446898e,0x32c5211d628f94f143d938a1c24c50d0f22778cf13b84189d6,0x20c53c5fe29d9f314dc188a6d63c53601a29909d14b4688a54,0x6b455b0322ad5051568bb8aae4e45554fe2a912b1501108a7e,0x6845875762c18f315f8ac8af637c56940a2b3821158ed68ac6,0x23c5c11862d886916bc5c8b2254c5901a22c699d1630958b10,0x54c60e2423030cf1814a98bfa7a45fc4422fa12117cc3f8b86,0xbdc63254a3171af18a92a8c527546254fa31085b1880598c1e,0x7a46572a632b0071948678c9c48464d2a63228b319102a8c66,0xa3c67b00a33d63519e9588cecc7c6720da3389211981108cbe,0x2046a744234faab1a796d8d2c7a46950ba3422e71a0d368cfe,0x82c6cc2823658431b1d628d8616c6c20ee3588cf1ac0598d50,0x33c6f82a63781e91bbd108dce4846e60aa36aa071b50b48da0,0x4ac76411e3a31431d10708e6830c7321663811531c04908df2,0x89c77a3223bbb231dc9398edc7cc76d4e23b49591da1108eca,0x90c79e35a3cd81f1e6a828f349fc7925863c703b1e34bb8f18,0xacc7be62e3dd0d11ee56d8f6c7cc7b535a3d1a051e800e8f3e,0x86c7e630e3eb14f1f50ac8f963cc7c85723e1a5d1efc0b8f7d,0x684810256407adf202c68901454c8071724030eb1fa16e8fce,0x6b483406a419e0520c012905e37c82e2b240e0f320655d9028,0x20c85b44242c12b215c82908a4e48422ee42010520f4539078,0x38487818643b0d121b44e90d47ec86531e4309f321813890b8,0x2fc8db29a46c8b9235895919a4ec8c910a46388f2228a19110,0x19491804e485c55240cbe91fc16c8fa3a6475991239c7991bc,0x3cc938042497c9d24bc3e925832492a0f24938b924785f9234,0x7cc96f41a4b58d325a42e92a896494f0da4a5829252a8c9278,0x5f49a00b64ce11926347993122749802764be97525ec9592f0,0x1bc9d117e4e70dd27305c93924ac9c02764de08526e82a934a,0x7aca772465328b3291c90947c2aca1f2225068af27784e93b4,0x48cb1916a5838772ba45995c0474ac13b25579212a60f4951e,0x724d242c269014334106199f62acb632225a88b32ce8909662,0xa34dc645a6e121b3698a79b3a214d7a2266ba8d335c4699a52,0x4e501d40a80a1433920619c7e34ce1c39270b961384cb09b96,0xb0d0b603a84f849412612a08a7ad02f4868172ad4098bba04a,0x5651692468689774340f5a19009d0c79be863a0542fc25a17d,0x34526510692e159485068a4165651c31a28dd03d464913a2e4,0x2ad2b711e95b1114ab834a55a23d2a538e9520e14a7088a536,0xfd2fe85297aded4b6ccda5acabd2d24269688714b34a2a590,0x61d33e3b299e9254cb07ea64e7b532359e9910a54c7909a632,0x29536f1de9b511d4d6475a6b07653501269a78eb4d1d4ea68c,0x96d3c41fa9e018d4eec11a72f63537d1fa9bc25b4dd0c6a6e6,0x1a53f111e9f49c74fa070a7c04453df1de9e70a54f24c6a78a,0x3454d3106a458d1520831a87420d4311569fd88f4fe888a7e4,0x4e55d711aae792357386fab8c2d55c51a2a96959549041a9b8,0x37d6713d6b3817759a091acce0b55fb876afba05578020abaf,0x34d8cb1a6c4191361fc42b0f41fd857186c271395a085eacf2,0x21596d10ac928ad648432b23832d8f929ec781616350e4b1a0,0x1fd99b186cc90d365d889b2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 1024 1024 0x25382e28a8e8e38e8e20a028a2000002cfcad45d45d4450438b59c18706b2823a3c745870587055c612e294080a044405404404002000c9ac8841882 0x5010100105045070104500c040010008008088088810040a502808154040838683868b80082c1868f6b07a8288ae8bc8ad4fcf0211551a265 0x56cba4982e346db55ab6cc70ab265e2c39b9b0215abc631aeeeceb6de2acba56b1d40ac05de9cb33a2df327df8e9d8f3e756cd9a863a649bb8eda7a31525862ec207564807 [0,0,0,0x4b4b036366226297311c0ae2842e870,0,0,0,0x13082a117292534a4245a773e38f5c2e21415822009,0x422aefaaaae00ba7e3aa80c919dc1a65f8424364e7876,0x1d52ed8b6af117eb64d2ac96deaea6baaa24023c21a03e832759d306273c71c499a89c26485a45484625f8d20262841e871a5e18506833015,0,0,0,0,0,0,0,0x1e52bdc92af00ca7dbcd9e81e495a770cc9d20be6a7529359b64a5bc8c9,0,0,0x43aa7e2612b6934319e8e565f85f42593885e3244e81c,0,0,0,0,0,0x500b9e556aa8e397243628cf68718560ea2d83302a,0,0,0,0x4c705baf1eca7f81f9d82de6a072989,0,0x1032bc410ac0278176830069fe0aa32022c16877,0,0x13b2162e4257b582babc4a5902a1026a2a6618a13ce215be844,0x4c8b64e8a924efa42226c52808678b897313606e3d43082eb7087a64a1c5b6822,0x10facee7aafc2cf72eb24a089a892ca49f067e348a98a31c61c409804153807,0x1552ae0cba2c086500368a128a1400e832,0,0x4da0bacb348d2a4a322224be8406f0577f38e90e711e2a65f891e0622414813240844,0,0x5aaaef99a7c5c2988f664e2d9863d7214232822,0,0x139c25ab84f2adf05a7d0559ce,0,0x6feb9e04ae208bad90ba7c0169892b24d02d833,0,0x5c5bb86dacec55af1ab6b00459fe3127c28b877,0,0x10f2c98a90dfa72258092625919283f628c74877,0x1fb2e2147b3b872b2c9584f9d852628de983a2320cd46807,0x1832e901cb3136ebc4a4351a4ce46830bc9d3093,0x157ee403bb643402120727d0eb94025242cb5871,0x18e6ee0aabb6a3ee3969ac729a29228a2529c83e6438ed67e24420567861,0,0,0x10667d4c290a,0,0,0,0,0,0x55bafc2aeb9b12ad80227d4340918a8,0,0,0,0,0x134a2f81aabd85bae002e96805940,0x6e7b541b6ce8b9092ae01b814e14244a500339608c4,0,0x19da7d27f90a,0,0x133ed61219b6,0,0,0,0,0x13a25e6e42f5b6434c76a908399f4b766d86a92f8a1,0x604b7c01ed60d58c3247aba56a8c8c9a1002e3a47d889,0,0,0x13ac332e4003b64ee29f89e8988999f4,0,0,0x10a2bf024ae6b42b8b0cade2d214a3ee3022e8a8,0x59eb8c2a2d5041b3a12eb681b9400b0,0x1cbab992eae29e6b80b702f9d5c0e3008e87a,0x4dc8ca0c5814af009a4285b8a8,0x4dd00fb3a4d2cc0cb8c88c60c10b4160ac81527d3909ce,0x13ae216e90b7b26a1ac3990b02,0x5fab7c37836233ed60eea100227d1bc940,0,0x4e80e616fb8e3820f2aa912a72fce96894812a10,0] ![-361938705474797940000,-23688055259263691760000,9434544523955592960000,-32993326819345057440000,-20546805083667770220000]),[![0,0,0,0,1],![0,0,0,1,1],![0,1,0,1,1],![0,1,1,1,1],![1,1,0,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 128 128 0x3fffffbafae8e38e8e20a00000000003efefff7ff7f77f457eb7bf5af56f3823a2c74587040704502028214080a044004004004000000e9ee8ee1882 0x105041010505743dfc0000008008008008800040810000804404082848284828808281868e7b5728288bfbbfbbd5fdf02101102205 0x2b6e11c598feb261d64a12bfa857938a263d40bea7bd2cc59f970e525aea42f546280877eb098be0d60c193781f [0,0,0,0x316c0f64f4bb99805326226205fe8c9808e08c8b832,0,0,0,0x85a422301f38e3541a62452a14281081d,0x51521599c7,0xa2b5830e30aad4851a8986f2a4d80cf33999a93247a62704b48a908087a86f89807,0xd69589b19a721cc4c1908806,0x2065a844a2c781e,0x124ec94957e7507492c92869ad8cddd03986051fc0642806,0,0x10164902c50740720578547b4a289188b9f83802000a,0,0,0x484fb029e8a53b856506849e864bf80c,0,0,0x10d4083e7a1749ea9931,0,0x306bec9989214cfb469ce0528e1a3261ec44192a808,0,0,0,0,0,0,0,0,0x23acc1f58a7aaff5d5e63e466628fcb88b79b838,0,0,0,0x5d5022a9b01f3329e64944acdf89d085,0,0x12136c1e27554318684c,0,0,0,0x1ef4587a8119cdc1e9690d91513af21421c1c36834,0x5c4e7159c6f928e76052a40414806,0x454fb2d877,0,0,0,0,0x35ae30e0082824f70bc118b5c50e75218cc41a0c832,0,0,0,0,0,0,0,0xd1b85196605a46e7dcac8506833,0,0,0x4958304aee255c45b9022e82e0644e03833,0,0,0x27eb9a057066ade253ee5e7740ca009c1b90a0ce0c2,0,0x2f6be8d525838ccdb168d61e8141985807,0,0,0x58ca01090a,0x26c06a86acc1f570139dd1424d28002428a46243876011,0xcb924,0x2aeca03cc54b988172,0,0x1336b01e8b10cdb03930,0x4dd0c48aa044fb1f9d4013115e5a81c190e806,0,0,0,0x151718570067db6cd40284c,0,0,0,0,0,0,0x1116c90ebf0bda7d775fae6893703a5004d8b49a0943e8ba,0x1096605f062b7864960c876,0x1ed6c8618611b2c19dd7e1aaeed95c41a6e3449a0d9240c0,0x81b30736043ebb89cc5084728e6,0x137033a1166065d4eca005936fb2432231c318316473140e6205f12cb50ae0c8e6,0xbf970,0x26d06c50ad60d58d30d28d025cdb119a8,0,0,0] ![10559071025043480000,-7432494654847681220000,1486144058162881780000,-970274862811634440000,-1672042390103803200000]),[![0,1,0,0,0],![0,1,0,0,1],![0,1,0,1,1],![0,1,1,1,1],![1,1,0,0,0],![1,1,0,0,1],![1,1,0,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 1024 1024 0x3fb4bebafae8e38e8e28a00082000003efcff77f77d77f457ab79d5af16f2823a2c7458504850554202a2940808044404404004000000c8ac8ac1902 0x104005040501742dbc0000008008008008800040a502808114040828482848a88082c1868e6b4728288afbbfbbdcfcf0211551a225 0x10c2e9ad3b31ec2cb6a4af5f2ab64d7a4887a8d2669f4052773f39d8de27343c9a83865fdfd97017e5aee893093a31474872e5a1c5de861ec61318f83af760cbf280e [0,0,0,0x168a622c2973,0,0,0,0x6dcb4c0cac0942a4211e62457411918d3a2ea45850,0x106e6252e938,0x13401bc1b019e052667ec992602627d19690da56454837c02844,0x4c3cc2ed79581021ccd3806,0,0x1b8292a529d234673871a4e94b1a234c3441ec9781c6020332b806,0,0,0,0,0x43d9f66167a0539dc1ab2264f433939a8a4d7ed91966208a7e80c,0,0,0x1c765fb0493d,0,0x4aeae7cb673b968d3d9e070052c6808,0,0,0,0x13fabd6659dc9f26a1db999006621fb9821620ea0860ca10822,0,0,0,0x5099dc15e6a39f96b1560880c80e,0,0,0,0,0x1368af2908899029e80d2664129921aa6249097207a5644043d4217fc844,0x101ee98c449a8868869cd02a621a798217c0f909231620861052048,0x10f2661fb8e9,0,0,0,0x131ed8327a492301e666028973a724e036433aa189d6e614055809,0x12665ba93bc19f60ce74a0c925,0x139c4fab7c169f403e504e2808,0,0x428b3902e7605b98245a4c068871,0,0,0x4e025aab82a85da7a4269dd52e62847349873063,0,0x13acf1ae98e88e83d6b3913acb447af50c6b6702acd2aa1085762726f83a,0,0x4fcacd692ae0a589f9e0a342121be42c1e8e9,0,0,0,0x4a890a,0,0,0x1586c0b50ae647a92cb08ba0b8,0,0,0x1b02b78b49d094063a4d8b890a0c2,0,0x4b394a128,0,0,0x16365008b90a,0x150ad80d50be336ae0ff68b06e05098b8c4,0x12fc986be8fc94af8a518e6924,0x4e109fb3032831c3188e2bb9739f41527509390a,0,0x100ed88cfb580068b1209b6,0x5779d20d66605e0d1958,0,0,0,0x139077ee30ed9a83b26607093c7923a44d84c,0,0,0,0,0,0,0x52bb6428ed6122b4c9aac0938afaa42bd8b88b701c946226502709362ae429a98c0,0x17ced801db3004ebd0c8ae000ab60069400b0,0x1b4ed90c30c20c1864afa5babd90b924186428322558c0,0x508aee3fa62881972,0x4dd0dc0ce86db3032e3223163122f2bba90a4e0327d3aa9d468e6282d9680e6,0x601970,0x187ee33fbb62a2ed60d58d2ade9b60426295c934,0,0,0] ![184492506145431220000,-49191707851201664200000,9313820640060507480000,-3239383805162076880000,-24692391203334615180000]),[![0,0,0,0,1],![0,1,0,0,1],![0,1,0,1,1],![0,1,1,1,1],![1,1,0,0,1],![1,1,0,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact h.elim
def c29 : CaseData := (![1,0,4,3,2],.fixed 1 0 [])
def tree29 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order29 : ∀ x, Spans (orderRays c29.1) x → 0 ≤ signedEval (raw features 0 c29.1) x :=
  covered_order _ _ _ _ _ tree29 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c43 : CaseData := (![2,0,4,3,1],.fixed 1 0 [])
def tree43 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order43 : ∀ x, Spans (orderRays c43.1) x → 0 ≤ signedEval (raw features 0 c43.1) x :=
  covered_order _ _ _ _ _ tree43 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c46 : CaseData := (![3,0,4,2,1],.fixed 1 0 [])
def tree46 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order46 : ∀ x, Spans (orderRays c46.1) x → 0 ≤ signedEval (raw features 0 c46.1) x :=
  covered_order _ _ _ _ _ tree46 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c47 : CaseData := (![4,0,3,2,1],.fixed 1 0 [])
def tree47 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order47 : ∀ x, Spans (orderRays c47.1) x → 0 ≤ signedEval (raw features 0 c47.1) x :=
  covered_order _ _ _ _ _ tree47 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c103 : CaseData := (![2,1,4,3,0],.fixed 1 0 [])
def tree103 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order103 : ∀ x, Spans (orderRays c103.1) x → 0 ≤ signedEval (raw features 0 c103.1) x :=
  covered_order _ _ _ _ _ tree103 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c106 : CaseData := (![3,1,4,2,0],.fixed 1 0 [])
def tree106 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order106 : ∀ x, Spans (orderRays c106.1) x → 0 ≤ signedEval (raw features 0 c106.1) x :=
  covered_order _ _ _ _ _ tree106 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c107 : CaseData := (![4,1,3,2,0],.fixed 1 0 [])
def tree107 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order107 : ∀ x, Spans (orderRays c107.1) x → 0 ≤ signedEval (raw features 0 c107.1) x :=
  covered_order _ _ _ _ _ tree107 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c116 : CaseData := (![3,2,4,1,0],.fixed 1 0 [])
def tree116 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order116 : ∀ x, Spans (orderRays c116.1) x → 0 ≤ signedEval (raw features 0 c116.1) x :=
  covered_order _ _ _ _ _ tree116 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c117 : CaseData := (![4,2,3,1,0],.fixed 1 0 [])
def tree117 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order117 : ∀ x, Spans (orderRays c117.1) x → 0 ≤ signedEval (raw features 0 c117.1) x :=
  covered_order _ _ _ _ _ tree117 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c29,c43,c46,c47,c103,c106,c107,c116,c117])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c29,c43,c46,c47,c103,c106,c107,c116,c117] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact order29
  · exact order43
  · exact order46
  · exact order47
  · exact order103
  · exact order106
  · exact order107
  · exact order116
  · exact order117
  · exact h.elim
end SharedK0S2

namespace SharedK0S3
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![0,1,4,3,2]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 577 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x7e3a9c339d4ca70ea408975140239db091ced42ae75a0373a4,0x23ac1069d605c0eaf41775795f3abc335d57322eaa95d7542,0x7baca805d65018eb261f758d43bac609dd62822eb121e7584,0x53aea021d74ed8eba4ce75c22b3adb081d67e9aeb3825759b,0x3f3aff575d7d820ebde0c75ed143af3035d796ecebc89775da,0x723b2c089d8f9d0ec5c07762dc1bb16001d89294ec392c761a,0xa43b3e4ddd9d810eceb0e7674073b3703dd9b43aecd5877664,0x703b5f091daf57ced787e76a0aebb4c069da3c24ed1d727686,0x44bb7d235db810eeda12976ce0a3b66841db1c08ed8c1376bf,0x123c2d849e168a4ee84fd773a4c3b94399dc799cee31387706,0x103ccb845e45c3ef1ea1478f30f3c5204de1dc4af0ea0e786e,0x2741b21a20d78c3069870834850c19411e0c902ef33e1d799e,0x4e41da2560e2a2107104183829c41c03e60de18f06ecfd836e,0xaec2081e610195908006f83dc8141ec35a0f4105077cbb83b8,0x86c2361d611a0b90858a9842a34421233a10892b0834d08418,0xc3c26256612f25d09755d84b23cc2542b212894f0920c3848c,0xb0c28e4fe1451ad0a052184fc81427c3e6133adb09986884c6,0x5642b44e21599f30abd39855cc8c2aa322152a270a88bb8520,0x7a432d2a61960c30ba87085d050c2d811e16b12b0ae110856e,0x9dc3593821aa8e50d44d186a046c34c2de1a41210cd910866a,0x7a43875b61c303d0e095586fc88437d0121bc8350dd22d86b4,0xfc3aae321d52950e98f18744a0c3a108a1cea9f0e64118731,0x2cc3d82a61eb9210f3c0f879d33c3ce0261e50190f16368756,0x1043fbcee1fd9c10fdd1e87e668c3f25361f72e90fa82587d3,0x23c47d18623686911ac9088528844283d2210153107c2d87f8,0x18c49a33a24c92b12547889284c44900de24588312203f88fe,0x2344c72722629ef130453897037c4b517a2598b91278a9893a,0x544ea17227302b13967f89cab944e113a26e0d113653f8994,0x32c5211d628f94f143d938a1c24c50d0f22778cf13b84189d6,0x20c53c4de29d9f314dc188a6d63c5365da29909d14b4688a54,0x84563bde2b1819156a828ab45dc5572722aa92b1501108a7e,0x4ac5883422c3abb160c798afc56457b35a2b60df15a5028ace,0x1fc5c311e2e08c316c4348b5e2e45912a62c80d11634ce8b18,0x48460634230293b18090c8c004ac5fd3e62fa20d17c0698bdc,0x43c62e12a31510118a5298c4a39462152e3090b3183d398c1c,0x1c65229a3288b91938958c8a4ec64110a31f85518ccd18c64,0xc1c6763c63391d3198c908cc097465f3d232b98f19585f8ca6,0xb246922c234805d1a11418d0674467f25233d80519eada8cf4,0x1dc6b13423580b31aa07f8d4e8346a44823511f31a7d598d2c,0x1546d534636a10f1b40b98d984046cb09e363a3d1b0ce98d68,0x4846f91e237c13b1bd4ba8de64ac6f03e6373a0d1b8c698dc2,0x7ac78c2423b71e91d94888e8c71c7342323828b31c08c78e02,0x8747ba5563db1ad1e8c0e8f3eab479e03e3cd5051e681d8f1a,0xb6480b2424039d91fa16e8fcea747d60a23e19e91efc0b8f7d,0x7a485820a4229eb21005390780d483384a41792320b8599020,0x5348d917246b12b23349d91922148c72224451c721e09090c2,0x9c90b8aa48197d23f82d91f474c8eb3224738f323785f91b6,0x8492f93a49787d24b06492541e492717248f0bf2468329230,0x83496b1a64b485d25512c929e1b494b0524a551924f0799270,0x16c99c2324c68f326244e93004ec97d2ea4bd92b25e0f992de,0x2fc9ce1ba4e60b927249593804ec9bc10a4dd0552694be9340,0x48ca6516652392128f855943e444a0d15e4ef09d27683793a2,0x2d4b070ee5748b32b808e9582764aaf24254c1e92a3cf594ee,0x384d0438e67e08f33ec5596c6444b5116659d1212cc4919632,0x3f4d6c2326b393b34a5069a40464d1f14a68d8af3458889a0a,0x464db83b26d398736994e9b3c3acd9d17e6bd13b35c4e99ae0,0x834e1352e70919b3838e99c12834dcb5926e11d337047e9b7a,0x564ed01067440d139fc889c92384e4838e72008f38fc9d9c38,0x7ad01c2ee80a123404cac9ef689cf721a27951593c84689db2,0x90d0b63d685a81d427c24a09309504558681720540946fa03a,0x50d29c07a8c9205434013a18f4e50c72ee85f84b42fb56a17c,0x5d52d139a9668dd4b2055a56e23d2b62229570694ab461a54a,0x2fd3234829912914c78baa6320fd2fe85297acbf4b6c9da5a4,0x32536a23a9ac8eb4d60eca6a024d34f29e9a3a1b4cf83ea658,0x8653c43f29e014d4eec11a72f4ed37d41a9ba14d4dcc97a6de,0x2ad3fb11e9fd1114fc834a7e230d3e92869f00bf4f389da78a,0x34552d2b2a92083537068a9a620d48b1a2a4106350e841a862,0xed5f740aaf0041575e9cabae2355cf246ae70df57185aab8a,0x30d84e272b410bd59e46face27ad6702eeb34123599c16abf7,0x53d8f02c2c6a1c9634069b19634d883226c3f88561e83fb0ae,0x30d9921a6cbb11365c842b2da21592515ac90865647065b1f2,0x3fb336]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 128 128 0x3dbdbfbefeffdeffd8e388082a10e0003cfce757757f47f45d7dea9f47ffabffe8f0e82be3abe36f041408eb1525408aa04150a204000808848800802 0x1000008400000000000000000000000000000000040001000000001414102020200002100000061a0a105020210211551a225 0x445975db12075f11ebcfcd7769abaa7554c290b4d1500a207f3fe726a314cec5947cb21826416f475238c9eb180e62cc9453fa89df1107c21ef0c127980e [0,0,0,0x5fc195c823,0,0,0,0xafa151bb1411126ab61401c1140809,0x43cf27693501164022b5142803833,0x84a155f35033232e3204e5d05584843f8332941d01369810007,0,0,0,0,0,0,0,0x124e7316e060ccbc116680c,0,0,0x80a1493380422b414198280c,0,0x784628683201c014,0,0,0,0xd7a864f48e12849fcffae9a809907f7f0ca861841c1d64818,0,0x2f63de7c5384aab832,0,0x4458aa5a3a1343a268499c6c95818,0,0x4808350009d8e8b31d0f60ba661319c1505822,0,0x4b2438dfc6af588d230de361ac2c260a82a,0x4c5db50ac8a06d72e9162def43a82d95810,0x6158a982a7a8631441be8484965c6cb6854048,0x118c3725e23a0e354c42803832,0,0x25258e4bddc6afc8d1a50df5e1ac14af4260220211580d,0,0x5350cf59e419bd7252237b634edc6403695850,0,0x42453be808,0,0x88a202917212274041d04818,0,0x4d459a382a,0x95414713b12f57a462366143806791ace00be1d8eb,0x282800cc599986f,0x2cec54ba4b5cb34ad5d0da3aad44026e1ba1b61a20c1ddac2a0683a,0x67d4b18a7a534000a34404598988d079,0xd8ac70e1,0x96280ab80d4f53a90839ccc359583a,0x4c2035631c99c112be24c8e410a477098c1086066,0x4558c18318097016d62ad22d02ce1ae152fe4a57dcca30a2369381181918ab62fdbc510440345d860,0x1e75ea3ab2b8c7a018c4,0x26710ac60a7e1d0e0ca0b95fa32081a3ba0c5c208747f0c80ae4a1540fc541d8380f,0x88af42d83b2700a4346477288b8,0x96f21aca5927caa4e41475518be08e,0x28ac90157a37af22ea106032052e3b8b4531d825,0x4f59243b1033204823d9ec56148a2,0x58d8cfbaf847474664f8947b2f8ac,0x1296483e57c54770180f,0,0x4cf0759218502adc12a272501a4088c69008a3070,0,0,0x3b6c89dd8817e1cad33f58ed65f8440b486008f6,0,0,0,0,0x2710685d6cb0359203addf7494468506f06a83c818d8f5,0,0,0,0,0x9b1186a7a3a5b401f2780601c4bf31903,0,0,0,0x9dd1da1d51d21ca1ac7eab857554540bea589fafd3d13313113003a4a2486d40c0a7800cd69c82a,0x44d960eb2431cf15b9f66b0681148106f008a2,0x98d2ead41d4300e6a04caf008f6,0,0x91b22436240e8802cbf018f6,0,0,0x26f0674661dacb82d7750ad49d594568a80d1049a18792bce24f84c7b1d8a3,0,0,0,0,0] ![-3015330874646353900000,-1058842832968584100000,1255350010706673660000,-2523970568372068820000,-2175186928880480600000]),[![1,0,0,0,0],![1,0,0,0,1],![1,0,0,1,1],![1,1,0,1,1],![1,1,1,1,1],![2,1,0,1,2],![3,3,1,1,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 64 64 0x3ffffffefeffffffd8e3a0382b1088023efeeff7f77777747d7fea9f77efbbfbe8f1e82aea8aeb6b041408a93525408a20c440aa0400080ca0aa00802 0x251310400000000000000000000000000000000000000000040010822005000210a600071a8a1533a2e50211553a265 0x1e6c7a7af782bbb8ae296b5e6a56868825968ca4f889396241608f7f22cd08a3ae2758885b61bdb83c3e0eb480e [0,0,0,0,0,0,0,0x1c66f4485c894861406844420574809,0x47a19022c90850,0x12121f01cc366f739ad1991971904a5584503322894061a21100f8583a0261e0619815010,0x10667009791421361260c78a15c4855360f4070a806,0,0x4938872ea141b81941221110e43431414ef806,0,0,0,0,0,0,0,0,0,0x4bf4aa09d89792a4a24642853b90d0ff36305c8574e0503806,0,0,0,0x4ea203a3bd583cde060080e,0,0,0,0x1160e88824,0,0,0,0,0x1317206167906305d2c9560997a1d416c5850,0x59ad72cd1881a5e27925460e8d824,0x7992f023d838eb,0,0,0,0x1a2cbf99e419b13512911b0d30c8062c81b46850,0x4c04a388d87f849dcf267208c1,0x4ea180a3aca808,0,0x4ea560228c080e,0,0,0x7a9dc1c00267108c1,0,0x71a7e26e269588e9389d9a2141214824,0,0x12b82660e13a35421cf844,0,0x42b1f42bd8fad256b185f058179240d8de2fcc83b,0x5bb18314304beb48b38b2049ae4e606e973de51058f6c2350341c8a2821d3a855,0x11abb93ad40a5c888f7623a828a8,0x1c6c803b082ea1ab8c572f9389641118a107e461bb1868120ed3825,0x558ee1a28938a1,0x106c7ba9af365c8c93e862a048a0,0x4db206ac63bb081700e510418c8f66a3b8880f,0x68b242f4f6b91c8ea,0x1ae6006939164bc4283d078be6a2a0d869,0x122c605af60688428eb,0x1de5e1996814c0e5140905063dcf8a0,0x133c16ce8cc05b2431a2dcde4a9c870,0,0,0,0,0,0,0,0x112d08ce3ab2c30606b94b9ac1a0,0,0,0,0,0,0,0,0,0,0x4e23ab4222ce84b2c42c90c70c30c2a9ac6569286e86a8500792a0de,0x11eb50aa18122822870,0,0,0,0,0x4de30b3a5acb97aee8eb50a80da7e5a928920ca207686098a3,0,0,0,0,0] ![-1446093995255883280000,-1369954677168307780000,-263557741537058320000,813876708763203200000,-1841473714984401940000]),[![1,0,0,0,0],![1,0,0,0,1],![1,1,0,0,1],![1,1,1,1,1],![2,1,0,1,2]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 128 128 0x3ffffffffffffffffffcaeaa80108842befefff7ff7ff7ff7f7ffbdf77efbbffeefffb2ae28ae96b04570aa9152548a8000000a000000269a68a61c92 0xe1028400000000000000000000000008000000000000000444041000200010821086155f1a2e5573aae100001002005 0x5ad9579aeedd5da2eb886d54359964d2fdc6510cc82b28b7e1169b22cf4c53f684cd909722105141c92832 [0,0,0,0x19332c2b51255d6ca006a99832011,0,0,0,0,0,0x8c83a956a32822420ac07cc60cc7c1481300eb9813007,0x497891a050e0c9dc1b8194cf18ef62a424190381e,0x1073382445e31e240f03812,0,0,0x29a67063032c30c245902e0884d2b070320d01c198102c81e00a,0x8282c,0,0xf780c,0,0,0x22380a0cc44160780c,0,0,0,0,0,0,0,0,0,0,0x8e8b51b16414a1160fa0da0be4a1297c206f828,0,0,0,0xc182c,0,0x128e190e21a1009c1a03832,0,0,0,0x4142341c5e834,0x8c82c,0,0,0,0,0,0x93b11b3ea1c8315211fca1c46c192382c,0,0,0,0x12b8e35501629c11014190082c,0,0x25f85c05b18ab215cf2159793327e274230063d8cc7703435812,0x1318f162872c30c20c10b90b38e5641621fa13f93e3a2702a4ce0a33d8ee451d41c41c01e3627c5004303f6a874060,0x28eb888c81a38f4,0x16b6566406065f7ca7706259cb82d9153b1ec4e3bbd4560981e,0x86b142ea2d0972e0164fc047b0a8ee,0x1195c45684854f2969812127c1245042824818f8f4,0xc89e42d381a65e584b48b00a109b09365904231edde3623c5b0e8a0098,0x9b980bb204de3d8245614874,0x1ab5f016bb9ac8a07f458f4,0x93b2b215d92e6004477048b6,0x97f029f02d2282a40c2c7a0a813,0x26503ac90ad7116e089729d2d02998a4e174974f90d,0,0,0x5ed9228af82b5c5a281ac4bf108f7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x149649f6c43158618080af82d22d40c1a5126c9f1c9381241921a0a3ac7c53a08a1,0x8dae2ed2e41251284972190d,0,0x46d9201b10115c5268480ca2038f7,0,0,0,0,0,0,0,0] ![-2765052191468564000000,-5162173245338553560000,3041850024682970860000,90062865027127360000,-1918929761528804700000]),[![1,0,0,0,0],![1,1,0,0,1],![1,1,0,1,1],![2,1,0,0,0],![2,1,0,1,2],![3,3,1,1,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t3 : Tile := ⟨(fromBlocks 16 16 0x3ffffffefefffeffd8e28020020000003ffeeff7ff7ff7f47f7ffa9f57efa3fbe8f0e82ae18ae16b041408e810000008000000800000006de68e61882 0xef77bdc0000000000000000000000000000000010000400000041000206100e2f8bf5107bebf75fbebf700001000001 0x1cb289b243b1e1b193b152b02ca0229e0097ec96d790c5829e81f781b [0,0,0,0x11b1059de39a915a793f011,0,0,0,0x130b6941690c28500815,0x11564809,0x1317bb151b1130d307212c9f0b9cc19719018817216814313712712105603e0269807005,0x11b18cb03cb011a1459fe89dc19810b68c3184a,0x12464a1c69dc292a39090f988c3a80a2806,0x12b012ffda141bac9ac999c5944d928991188cd0cb0c70c558c10bf01c180c,0,0x11c0599c296c393a138b9090b5e8a5d84a020012380a,0,0,0x12b3c8b1c19a879a0793e12ec92a11c88c108a5,0,0,0x109a8b93a,0,0x132cdaf92480a1869e019ac8a91832780c,0,0,0,0,0,0,0,0,0x1eb201460fda8ed,0,0,0,0x13093058a0629f039cc49a81740d3071,0,0x1bacb2a362a02,0,0,0,0x12d53acb6a0669e4c98028d706d05fc8507840,0x1388cb3c8b3a24a1bc18386828e814480c,0x12b1119de79a0188b,0,0,0,0,0x13583b3a338276ca363a1c99fe59e01ae1aa2828,0,0,0,0,0,0,0,0x12de18eac8d607c,0,0,0x18ae614c08ec08ea68cc,0,0,0x14b102fc1af82f018c59100fe18eaa809,0,0x16ae62980197e38ec781b2807,0x10b222b1ebb18134092811a,0,0,0x14b245b22c97e697a,0,0,0,0,0x134228e25eea1829ac28a908fd88b,0,0,0,0,0,0,0,0,0,0x18b220b202b1e3b1c31a99448940,0x12b3a2b1c30e,0,0x12b280b24897a,0,0,0x137833032e4b1e2a82a024e5a1c79de39a808c1,0,0,0,0,0] ![-23376355354417840000,-1139635417859674880000,183658998067159520000,-86811806480957280000,-76492660216180480000]),[![1,1,0,0,0],![1,1,0,0,1],![1,1,0,1,1],![1,1,1,1,1],![2,1,0,0,0]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g3 : t3.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t3.rays.all (fun r => decide (costOnRay (colList t3.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t4 : Tile := ⟨(fromBlocks 1024 1024 0x3ffffffefeffffffd8e388203f1088003ffeefffff7ff7f47f7ffabfe7ffa3ffe8f0e83ffbebe1ef0c1408ef1525408000000000000000e9ee8ee1882 0x400001179d400000000000000000000000080000000100000000040410a18041000010361005182f55fbb68300001002201 0x756b24e8ac8b47b21c4ac276caf7f86bbaf2ae254a8da5e9e0a9677aac9a8ac2568e1910c8241ffe8ef2d23a8f28c417e303d88bb99a2df528b360a2b7b18abf7a29dae896b961d42886f08e1a78484c44a0caea829 [0,0,0,0x17a60ca3e811,0,0,0,0,0,0,0x1706871648c7b462d43086022a10231806,0x5b199c0cfa6a31fba8c3bae180fe81e,0x466065832c448c330a03192808,0,0x60f99c2e61b81700984da32081de81e00a,0x10f267038808,0,0x7aba4e7020433c80c,0,0,0x47084d,0,0x4aa0aea48f468608503340f83804e0c80510a806,0,0,0,0,0,0,0,0,0x6179dc1324b62d44d8aa94225c18817c12b2e84025a0e172820,0,0,0,0,0,0x108e0e037832,0,0,0,0x1050c120e01f832,0x453a4e24610207a33808,0x124a23e9202da18,0,0,0,0,0x49d89782f8380340fe0c8070c2806,0,0,0,0,0,0x4c1167a1c79e77002944d725001892b11d0de0d809a2e91d86e8321a0e2860,0x4c621fb1630c2f22eaa8ab48b18d5a1c1c0b0a57f3794413a1262924102a8f62063d4348ac8b2cce281d686e,0x5e292a11a1fa3d0788ea68a2a02b8a108e08a,0x4ecb08194122120916412278ac4661d02786e0644520a0e081e004,0x492af622657cc49440fa0fa3ac3d8a0,0x4c685499a6323aa938d508229c290c089207c,0x4b7b202f4f26bb15cad22cb17c37a418ef90222e3d4398321988b683e2a4618a0,0x1c3e409c28f6,0x440b242e4432b893299a3de3a96b8d50be1322a1ce869,0x45c01b95f53a56f1d91145241045840,0,0x1c3e6b01e95e5024a9c18f4,0,0,0x1ab28d8803ed9e4682780008ef0363ab908c0,0,0,0,0,0x4cb1bbaa037e6b06a868056832,0,0,0,0,0,0,0,0,0,0x133831c31030a076bb8b506f06e86b80f9ac16028a5004d04b8758f6c32314e7893,0x435aed1de578c292a1281de3d0548ad,0,0x4cb867b244dec5cc38c1c279de0e23d00e8c0,0,0,0x138837834233c33a330172c88a7b1790ea82c0a48046791319de54a6a27799a0fe,0,0,0,0,0] ![-21634975039051126980000,-37510943654317030260000,4676991544705797400000,-13786106820022172260000,-6173047638829613220000]),[![1,0,0,0,0],![1,1,0,1,1],![1,1,1,1,1],![2,1,0,0,0],![3,3,1,1,3]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g4 : t4.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t4.rays.all (fun r => decide (costOnRay (colList t4.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2,t3,t4]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact h.elim
def c5 : CaseData := (![0,1,4,3,2],.fixed 1 0 [])
def tree5 : CoverTree := (.split 0 1 1 1 1 (.use 3) (.split 2 4 2 1 1 (.use 4) (.use 2)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order5 : ∀ x, Spans (orderRays c5.1) x → 0 ≤ signedEval (raw features 0 c5.1) x :=
  covered_order _ _ _ _ _ tree5 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c19 : CaseData := (![0,2,4,3,1],.fixed 1 0 [])
def tree19 : CoverTree := (.split 1 3 1 1 1 (.split 2 4 2 1 1 (.use 0) (.use 2)) (.use 1))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order19 : ∀ x, Spans (orderRays c19.1) x → 0 ≤ signedEval (raw features 0 c19.1) x :=
  covered_order _ _ _ _ _ tree19 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c22 : CaseData := (![0,3,4,2,1],.fixed 1 0 [])
def tree22 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order22 : ∀ x, Spans (orderRays c22.1) x → 0 ≤ signedEval (raw features 0 c22.1) x :=
  covered_order _ _ _ _ _ tree22 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c5,c19,c22])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c5,c19,c22] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h
  · exact order5
  · exact order19
  · exact order22
  · exact h.elim
end SharedK0S3

namespace SharedK0S4
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![2,1,0,4,3]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 528 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x6a3a9e3f5d4cabaea407e75180239db091ced42ae75a0373a4,0xf3ac2011d60834eb02eb757a0bbabc9f9d582baeaad917544,0x12bacd83dd65402eb280c75930fbac6d4dd63032eb14117589,0x2baf22cdd76b14eba80875d3673ae1159d6d840eb3eeb759e,0xbd3b0e3cdd869c8ebfcce75f8083af7831d7b6feebcc0d75e5,0x9c3b31519d9719eec8026763eb33b1701dd8b6c0ec58007624,0xb7bb43461da0050ecec087675c5bb3a039d9b81eecda1d766a,0x23b6304ddafc48ed7a8d76bc44bb524e1da6034ed1e12768e,0x40bb8f575dc59faee085276fa46bb703c9db3828ed9a1076c7,0x9bc3b895e1d41cf0dc24785b093c2d149dd09faee74987728,0x7ac1dc05de67c3af33c20799708bc8b87de3d428f1e61e78a4,0x61c23644a11a0e108909a84444842153ee106121080c9183dc,0xc3c2625c612f25709753884b288425525612a0e109210f848c,0x8142904861471ad0a2d3f8504b0c27e2ee13e221099d5984cc,0x3cc2b8576159a270ac907855ec8c2aa1a2154a610a98ac8540,0x46433b1e619b1910cb4f086522743241e618d9190c5cac8576,0xb6c37e3d21be8090de4a986ea0d4374bd21ba2210db09086d6,0x21c3a109a1cea770e6411873117c3984421c3aab0e181e8704,0x4ac3bc2c21dc93b0edd3b87560fc3aa9321d52a90e998c8744,0x4ac3d703e1e74b90f3886879604c3ca42e1e48190f16f9878a,0x8e43fb3ae1fbaef0fc94d87dc12c3e9c721f48850f749d87b6,0x18c49a3f624c8c112506889224c44900de24588312202087f7,0x4144c120a25c8a712e06f896a2f44b335a258083128c79893a,0x57c4e533a27092b13746789b86b44cb11a26393913153f8984,0x24c50d26a27e86913ec3c89de33c4ee02a2750ed13981589cb,0x7dc53706229b6e114c8908a5c45c5210d228f9dd143d938a1c,0x6445f43a62f81eb159c108ac706455aa462aa92115016b8a76,0x5ec62a1623128db1884e98c2864460f4c23032a31808798bfa,0x3e464e2423269971914598c884ec64110a31f8db18cc8d8c5c,0x58466332e3301e9197d338cae48465642e3298071948868ca2,0xb3467f50a33d80519eae28cf4c1467635633910919c49d8cca,0x2cc69f57e34f1211a58ff8d2a8b469241a3481a71a10858d06,0x34c6b641a35a0771ac4ff8d602cc6a82663539bd1a916a8d44,0x6446ef1e63731191b84b78da846c6d048e3658391b1cb78d84,0x7479f03e3cd6ad1e381d8f1a4647051e638089d1be0f08de6,0x73c7d43d23e3ad71f0c0b8f7dadc7be43a3dd1e91ed4f58f40,0x54c80717240308f1fe9008ff03ac7e85ba3f3aa11f98478fac,0x37c82e20a4151532064f990309c4814456408189203cce9016,0x5dc84020a41e8a720f0d690680d4833b5a419a0520c012905e,0x56486427e430abb21704190b66448581a242910521149c9084,0x9c90bbae483a47240c8d91fc5bc8fa1a243689d21a8fd90ca,0x8492fa924960a924a83c924e2e491e17e48d0652460b79218,0x79c94f0da4a5829252ad192942fc93e1a649e0b924e4959260,0x8849773d24b795325b82b92ba68c95c33e4ac06725514192a6,0x3cc9c813a4df8af26e859931454c9892424c08cf26009092f0,0x564a433f652109d28f46894742bc9de13a4ed06f27448f9398,0x414a6a2ee53393929946894aa644a4f1065262bb292c9f948c,0x624a9845654ba712a4cf9951e54ca8e1be53ca0529dcd694e6,0x23cad12ae5608eb2afca8955e23caad1725509532a80ce9538,0x724d6c2c26b41232c645a960e2ccaf225a5748b32b805d95a6,0x73cd9d11e6caa013650709b184d4d8b10a6bd11335d4869ae2,0x66ce0e52e7052c93729329b824ecdb81c26d3a933698bc9b3c,0x8150142b27c60d13e0d139ef4564f7123270e0fd385d1b9c26,0xab50b62ee85a81d427c24a09309504540a817ac340989ca03a,0x48d0d12ee8681eb432013a18f37d0c73d685f84b42fb21a17c,0x3652d10e29668754b2068a4ca20d25c2b29298d149281ea324,0x7253273e2991a8d4c7926a6340fd2fe85297ad194b6852a5ac,0x80d3583069a81374d3c63a68e88d34629699f1554cf473a658,0x74d3bc0469cbe2f4df0e4a6f070d3732269b78d54da874a6b2,0x20d44c1a2a2186350e841a8622bd3ce14a9e496d4f147ea780,0x7ad5e02eeaec041575e91abae2355cf246ae70df57185aab8a,0x34570a272b410bd59e502ace04e566705aafdc3b57dc6fabc2,0x74d88c1fac4416d620c52b0fe2bd87a1a2b929595c7041ae26,0x1a590122ec7c8e163e0e7b1e023d8ef17ec6f193635506b198,0x34d92e226c950a9649456b24219591c176c8588f64289ab204]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 1024 1024 0x3ffdc01e001ff54001f5019d0000fd5651003fff5b5d00ff7fbfd6007efbe82c0000000390000000074400000036ae00001fbfdd00002 0x2200e6000083e000e00ebff00000285c000000223000000000e00000002415d79f0035f9feff00bad5fdf80010d57e000020967d 0x7eeaf3522b9cefae5bceb1318ab452aaa880a9dcb298d64a4f53a870189e6fa26e7d99b5d9e69f17981b625d800956c524939291c9e63794a8bbf6e2078e876e361d4a7870ede09ce7820 [0,0,0x49c8259b410a6005d058ffe95710609818821,0,0x12a122a8059f97c99256c9e884a920c8ac81d,0,0,0,0x49baf60beba05c09c9170762ec4081d,0,0,0,0,0x736a271d51c3222698c381c,0,0,0x156a0ccf181c,0,0,0x112ac5865ac026e7f00e9a61460f017a2ca4288f0450ba071ab80e,0,0x5b6affa425e54895a1ae0803f81c,0,0,0x1632c9873a6821207e6c3a48c51b62c85e873706058ef80e,0x46ab2642eb14aaac0dc6978c8a271b7e425805704292511e16a31776863024,0x5f29696e608a35820,0,0,0x10e26fa1785f,0x12926016e9780c65a27b95f19a2ee45823,0,0,0,0,0x11ea870359be18c14b12e3122ecb181b,0,0,0,0,0,0,0,0,0x4ce248afff3eba119a5424a6a68000d9a82aa5f40795e1465684f0448408aa8d008954e214e98734461ae3d816010,0x499a62052978aca5205a6e0569770561c42a80e,0x1ae2be89b8941caa0007a7f3f19a86d25f44b403873bb61ac9e81c,0x1062998810598dc8d313e1cc4d81c,0x1e2e85927968a52304668bb,0,0x127a2224ca870229690b7bbe199e785f,0,0,0,0,0,0,0,0,0x1042bc873a16c8a3481d8ba7422c871874,0x12c2e66ac90f9bf0da5a0358cd8ba83221068872,0x12c639aad09292405e2e92a87249a1c088862,0x12ca88a3416a8c00946f2238708762fa1c10f866,0x642998052490929160c61c01f80f,0,0,0,0,0,0,0,0,0,0,0x4cf86eb1665eb9896ac03eeaacf4a4e4125eccf97715213a1230a2,0x4e7b426dab0078a5e25c4ba9386c86e9601045862c87d80e,0x19f6d08cf0cd170b2296ebab0fae46f29a038a6213e9387f823880,0,0,0x181ec98c6065ab303e7f3309b06f2666cf91710a1cc9980e,0x4ca0c9146afa2eca6e99ae5a54a026f97b95e08e1cc5c820,0,0,0,0x12ce616379318d019e1c92987001609f4d81b,0x5b7aaaf9a7986c91c,0,0,0,0x745b16476b989fac0dfaa7352a5209693afa97b,0,0x1266d08d00cda8eb22320cdebd9a3aea02a9a0419fc,0x134a0aebd8bc09d9c3a682065367f058968,0x152699902a1c6927f0ae9b0] ![-869645550078614860000,-12296681578976186680000,-64629573650579694020000,13490787045459417800000,-8523834262883303240000]),[![0,0,1,0,0],![0,0,1,0,1],![0,1,1,0,0],![0,1,1,0,1],![0,1,1,1,1],![1,1,1,0,0],![1,1,1,0,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 256 256 0x3f51c01c001f5545019500150000bd5211403d7d5b5d00ff6f96d60178caa8ac2a80000394002000054410000036ae80a01f3c9c30002 0x2000a6000283e0006006abf002022848000000222000000014e000015424155597403569f6ff00ba957d780114957a000028925d 0x1b0b4c52b3f11b33e7ae7b9ac49cabff8aa7b3a642ca5feba49f4a2a7ca17da9ce3999ce49925d943fd937da922958bd8d8ba218afdc89fb7885be870e18460183a308333b8287c81cf4815 [0,0,0,0,0,0,0,0x1259a70398c1841536d92e2a8380580b,0x1dc970678c50781d,0x13061e0419a7f398c1889296914f1090f7ce8d00942088e7383a6583801bbc80b,0,0,0,0x12981c,0,0,0,0,0,0x13181460f0a888f7280e,0,0,0,0,0x12bb26a8ab5639b08b917518c52280e,0x136ac59ca5e25cf8960eb95c30925068290240d81d,0,0x1adae41cac122a6624a6ba442362262062041d21b619a2199073966119050d30a35e8730440345f828,0,0x108afa01a1c219177b85f,0,0,0,0,0,0x104afa7da1c1be6a9a70798ce394b3091710f1f8af,0x18983a3f838,0,0,0,0,0x13022840ca1c7a9c82c9a79192e4e8af0553680b,0,0,0x13283246eac7200699fc1997993c2a8db3588f5b86d07810,0x133afe0eac512a4e13a480781d,0x135666ac72c3b5a6c2504a93c0d7089f7810,0x120ab4138da168733a81c,0x1cbafe2af82a161d41f96801936388719d832,0x106aa74ba6423a2289f47885308280580b,0x1a9afa44a9d29527a222249ce3b8b73586d7186b8385f2e838,0,0x14eb4c2d40aa2ac599c112528af30833,0,0,0,0x123abe1b8ae2a829,0,0,0x117ac01b94b11eed904308d014872,0x128ac62b2baa9c298498dac38b61c86c4d86a3f817,0x14d924758da488ba2c872,0x12ca27ab860aaa1f9de8de278ba318b2,0x109b272bab41f916458c40380f,0,0,0,0,0,0,0,0,0,0,0x13223eabe35a5e25253a4e06960249231d8470a814,0x182b4266b26caac02ca4e9a9fe1b21395c13a189251480e,0x111b4233c3343162ea8ca6845a4e649fe4c968,0,0,0x144b2609ab53fa662129b9b0229702b86b5080e,0x135234e33847afa26e49a6c3ca6609a1c179fc849c83a93c028734f86d1386bbf816,0x134a32a2f02d293a441e61c2dd99017a8b96633873,0,0,0x1edb33a9b1d2ced7ab82b69eaaa2a04e924208decd8b20f872,0x11a9921892407870,0,0,0,0x1acb3e17ae625a4ea1942698bc,0,0x16ab423401db262f624a68009fc,0x132055b1c51ae42764da6839a66089fc,0x133625a6668a1c739fc] ![-349208050945674320000,-1166347370615708460000,-12141267518071972960000,1966828559836474860000,-6152461872597365160000]),[![0,0,0,0,1],![0,0,1,0,1],![0,0,1,1,1],![0,1,1,0,1],![0,1,1,1,1],![1,1,1,0,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 256 256 0x15500004001f554001df019d10003d4210001f555900007f3f9ed6007ceaa82c00800003940000000d441000007eae90801fb49c00002 0x2200e600028be00060062ab00202285c000008222000000014e00000003417d79e0035f976ff00b09474f80010957a0002289279 0x176b4c18b469fb3f06b2acbb065fac4beabfdaaaaa2aa7eda9f63a5f649f92e9a8509811f97de6976db975b58ff698bac68b1eb8af5b8a77a872e4838aa828e4820f281bf8815 [0,0,0x128522621521120d439800897416315f038bb138ae063023,0,0x10ba651d4679a9b297c15b103028bb03834d3811,0,0x1818da4f8bb18880b6855538345481d,0x154b0240ae55594b12e088ff0f70d8750a8380281d,0x11ab02059a7d78d2088bb0b880,0x15fb309bae52422321f61e418c188179671310d0178b703a0f8385e81d005,0,0,0,0x14f881258740e8353881c,0,0,0x12cb44deaec0ca64208170048ba498752e835,0,0,0x13362e8d5ab5249fc191178351880e,0,0x110b021caec254689a80f98112d1121e8d2058ba0852b810,0,0,0x116ac75fa66059250c51386b568245380e,0x1d4b4224b262f671ac527610a681b71b26395c11e0b8bb45829,0x1348e6b46a5ac327020eed9790c70c3698b21a820,0,0,0x1129be078b7,0x12fe03aed2da2b1c91c24e980119781a9745c9660c8bb958b3,0,0,0,0,0x135a2cb067eb027daf1f1a9d15a2a6ba1caa9be799a746967117088d205875,0x136235e3569fb309db2e06b0675a8622ea994ba38a70f81d0c81b,0,0,0,0,0x146b2a1faa793a1c7f9a73a8da228754885517834,0,0,0x1338ebb243182b326c72a582371d34b946104038d732881588750386d0a8340163180e,0x100b3e24aab0da9c21a5e08a4e18977,0x132859ac315a648ca58250200199b394613cfb8d70a2089028810452e834,0x12062049a9f84296654881,0,0x188b4c11a9f0b9810f8b10e828,0x13526dafa81af129929522221a419be018bada8b7,0,0x100ae53caa728d89a86bba2a1842c97d428da06815,0,0,0,0x129019b069231e8fe4a8bc288b03683f,0,0,0,0x1e8ac60a924138bcd186cbd86a56825,0x110ac429ab4b0924118bc78872,0,0x107a671a9240686a0b8250780f,0,0,0,0,0,0,0,0,0,0,0x13db3e40abe47a5e25257a4e3f8a0c883f,0x11bac52c0b4a681da5c1fe8b9fc1e717bbb9609b95c13a0f0,0x133c3343223203163aaea2d216a680ea6698a5c5ba4e24a14924848bc,0,0,0x102a6e39a66212c29b00d9252686b458243780e,0x134ed2b4413b2491afa27afca6e3c9b0048b72886d05f1f80e,0,0,0,0,0x161b2eb1b2af89220b872,0,0,0,0x120b3e31a5e27a4e218febf8a0,0,0x12ab42340c4aea22a684e9fc43960,0x134a21ae448a5c1aa4e098bc,0x1dab264da66d0a64] ![-497929289397208840000,1894422985142976360000,-14628897329004361440000,565242471437905580000,-4029144022249115340000]),[![0,0,1,0,0],![0,0,1,0,1],![0,0,1,1,1],![0,1,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact h.elim
def c55 : CaseData := (![2,1,0,4,3],.fixed 1 0 [])
def tree55 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order55 : ∀ x, Spans (orderRays c55.1) x → 0 ≤ signedEval (raw features 0 c55.1) x :=
  covered_order _ _ _ _ _ tree55 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c58 : CaseData := (![3,1,0,4,2],.fixed 1 0 [])
def tree58 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order58 : ∀ x, Spans (orderRays c58.1) x → 0 ≤ signedEval (raw features 0 c58.1) x :=
  covered_order _ _ _ _ _ tree58 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c59 : CaseData := (![4,1,0,3,2],.fixed 1 0 [])
def tree59 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order59 : ∀ x, Spans (orderRays c59.1) x → 0 ≤ signedEval (raw features 0 c59.1) x :=
  covered_order _ _ _ _ _ tree59 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c68 : CaseData := (![3,2,0,4,1],.fixed 1 0 [])
def tree68 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order68 : ∀ x, Spans (orderRays c68.1) x → 0 ≤ signedEval (raw features 0 c68.1) x :=
  covered_order _ _ _ _ _ tree68 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c69 : CaseData := (![4,2,0,3,1],.fixed 1 0 [])
def tree69 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order69 : ∀ x, Spans (orderRays c69.1) x → 0 ≤ signedEval (raw features 0 c69.1) x :=
  covered_order _ _ _ _ _ tree69 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c71 : CaseData := (![4,3,0,2,1],.fixed 1 0 [])
def tree71 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order71 : ∀ x, Spans (orderRays c71.1) x → 0 ≤ signedEval (raw features 0 c71.1) x :=
  covered_order _ _ _ _ _ tree71 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c110 : CaseData := (![3,2,1,4,0],.fixed 1 0 [])
def tree110 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order110 : ∀ x, Spans (orderRays c110.1) x → 0 ≤ signedEval (raw features 0 c110.1) x :=
  covered_order _ _ _ _ _ tree110 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c111 : CaseData := (![4,2,1,3,0],.fixed 1 0 [])
def tree111 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order111 : ∀ x, Spans (orderRays c111.1) x → 0 ≤ signedEval (raw features 0 c111.1) x :=
  covered_order _ _ _ _ _ tree111 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c113 : CaseData := (![4,3,1,2,0],.fixed 1 0 [])
def tree113 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order113 : ∀ x, Spans (orderRays c113.1) x → 0 ≤ signedEval (raw features 0 c113.1) x :=
  covered_order _ _ _ _ _ tree113 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c55,c58,c59,c68,c69,c71,c110,c111,c113])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c55,c58,c59,c68,c69,c71,c110,c111,c113] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact order55
  · exact order58
  · exact order59
  · exact order68
  · exact order69
  · exact order71
  · exact order110
  · exact order111
  · exact order113
  · exact h.elim
end SharedK0S4

namespace SharedK0S5
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![0,2,1,4,3]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 498 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x6a3a9e3f5d4cabaea407e75180239db091ced42ae75a0373a4,0xf3ac2011d60834eb02eb757a0bbabc9f9d582baeaad917544,0x12bacd83dd65402eb280c75930fbac6d4dd63032eb14117589,0x2baf22cdd76b14eba80875d3673ae1159d6d840eb3eeb759e,0xbd3b0e3cdd869c8ebfcce75f8083af7831d7b6feebcc0d75e5,0x9c3b31519d9719eec8026763eb33b1701dd8b6c0ec58007624,0xb7bb43461da0050ecec087675c5bb3a039d9b81eecda1d766a,0x23b6304ddafc48ed7a8d76bc44bb524e1da6034ed1e12768e,0x40bb8f575dc59faee085276fa46bb703c9db3828ed9a1076c7,0x9bc3b895e1d41cf0dc24785b093c2d149dd09faee74987728,0x3441af05de67c3af33c20799708bc8b87de3d428f1e61e78a4,0x3441ca3220e208307055d83804fc1bb2b20dc1fb06dc4e8364,0x7cc2042a61018df07b90283d86b41e820a0ef97707709c83b4,0x80422411e1110b90858a9842a674211312106a2b0831388410,0x7ac27c3d2133ab70978f484aa73c24811e1232a108d8758468,0x8343681a61b316f0d68eb86aa91c3512361a616f0d2156851c,0xf43825661bf2d50de80486f26f43782561ba8350dd2f986d8,0xa0c3a109a1ce87b0e6411873168c39841a1c622d0e28f9870e,0x8843c53d21de9530ef03687560fc3aab461d52f50e984f8744,0x2cc3d82a61eb9210f3c0f879d33c3ce0261e51210f180c878b,0x6444281e620faa3106930882c64440d3a62040410fee2587d3,0x18c49a3f624c8c112506889224c44900de2458831220e98858,0x2344c7272262905130453897037c4b517a259883128c79893a,0x33c4ee62a2750ed13981589cb57c4e55be27092b13746789b8,0x45c5210d228f9dd143d938a1c24c50d26a27e86913ec3c89de,0x48c55535a2a89211500288a767dc53706229b40b14c8908a5c,0x79462548e3109ad15b0f58ace084563a0a2b1819156b3f8ab4,0x5946511da3271891914c98c822a463f48e319aa718b97e8c54,0x27c6725063389931994de8cc66246604ae32ba6b194c038ca4,0x8ac6950ce3422831a0d668cfe26c67b00a33d71d19e9608cec,0xcc6c725a358a2b1ac0fb8d5057c6a73ee34fae31a795b8d2c,0x5647612da38293f1c04608df09146f341e37793f1b98b68dc2,0x56477c4c23bb0d11dcd918ee483c76d44e3b52bb1da4798ec8,0x7479f5863cf01f1e6b3f8f346b47914863c703b1e35028f18,0xbfc7c34ae3df8171efb718f7cc5c7ba5663db2211ed4bb8f40,0x3847f844a3f42dd1f9cc38fcc87c7d61c23ea12b1f21108f8e,0x6b483304a41792320b88290544848193ee408121201c9a8ff4,0x75c90748e48191b23f8b791f44148453d64200a720f01a9067,0x52492c152495079249c5c923c2fc91a0ca48c16f2430139217,0x1b494b0524a55a325285f927c34c93c17249c92b24c010925f,0x7a496f2a64b70572574d192b867c9580ce4aa283254cf3929e,0x2749bf15e4dd0b32628a9931248498119e4c012125e11092ee,0x7eca4213a51e8d128e85793bc2749da0de4e891f2730799390,0x5dca672725328d12954c8949e20ca4c57652593f2918ac9486,0x8aca974e25499f32a3ca9951c37ca7940a53b9ad29cc8294d4,0x55cac11d655f9512abc47955a2e4aa12a655019d2a70c49530,0x2bcd1624658c8b52c1c5995e44b4ae91665700bb2b4c4795a2,0x23cd8b17e6bd19335c5069ad074cd281fa69216d347c529a36,0x34cdb82a26d388f36990f9b3c1a4d9d26a6ca8e13651009b18,0x344e9a2b27488833a20689cfe8b4dca51a6e31bd3704e49b7a,0x5dd02f55a8172434098f5a04a37d01d3d680e177405091a026,0x9d0c7a7286384b42fb61a17c8150b503a84f849412612a08a,0x40d2cd23e96403d4648aca2e689d16a1a28b0959456102a1a0,0x52532c4d6991ad54c681fa5fd0a52f5d4696d1a94b5922a5a2,0x55d3591d69ac2254d4049a69e77534730e9a32a14cf875a67a,0x18d43a106a188234e5edea6f88c53782ca9b99674dbc54a6d4,0x1055d7a46aeb88d573c91ab9c37d5c616aae2883513068a886,0x2f567940ab38139599c16abf70ed5f71beaf09eb5780bbabb0,0x5b588314ac3f8af61e868ae4a56571c106b898d15c289cad04,0x3858f839ec7808f63bc5fb1bc64d8d541ac661d362307eb110,0x2a592515ac9086564705db21623d90a26ac8106964048bb1f2,0xd364b889b254]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 128 128 0x7fff83beab3ffdc01d0010a0807d56d1003bffffddc0f7dab68801fbfbfae8059ec480000f9f1622001a0000001f349d00002 0x2a002800001f000000000000000000000001556c000000115000024bab600000011500048756c0000009459 0x1035d0f6a69e54ba4a9455517c29f8ed3769a1d23433328316ce8209ccd733e7664ef4954b8b11715d622b3c4431e871ef08c3e0d19413e4813 [0,0,0x4768ac9b87e91892084080950552a098c4108881d,0,0x38a6b1b49bb6892110697e0c804151581d,0,0x2c2607749985834,0xef9e20925e1ea6a25019ff42fb9859,0x5aca408933,0x25468a5efd4979092a1180e11f147e60e9641c2e81d01b005,0,0,0,0x44c1a9f81c,0,0,0x13935a5a601fc9281893a7112160d45c100d81c,0,0,0x564c50c33f925df1e0862541140c1aba80e,0,0x43c1aa5820,0,0,0x455823ea7d8b45d528b13cae9e80e,0x4251761992292902771648c445246285b888b008d024,0x91211018a1aa5315422d44c19b1820,0,0,0x88883,0x8e90d40b93711210e11068ce0a80c1301180821,0,0,0,0,0x21e605a4a4149010e7df1474220c241d0583400b,0xbf838,0,0,0,0,0x8d92f981b92f63e4a8941c27834,0,0,0x4258218017f66a1a873993234c31c644a80b0e80e,0x1c34de6a86094580280e,0x18f60860546740d4e61b94d651a61861e255a4498080e80e,0x4bd08507202fd5c448381c,0x24844646a8b88a889885b9c5783f83783195832,0,0x249448c47cda8e07cf13c9a40a70a54b106821cf3c298083a,0,0x92b32a0c1be2f163821c40f86c1a1a813,0,0x10152c5042a408fc5c2e8b4096250e80e1ca2c2c17852,0x1475d2bea58a18a1044844d902bf1701340f40f1b21d25c390085e,0x94908,0x5a574b6a7c27827026c314d44d1e29899ca60e872,0x44d3e06a62,0x1275d152a2c9d1345613894,0xaca9a2352f6aa50753f13d37a642733e2d8e6488352d46219894,0,0,0x41d7414a9a2b43a1a2183c230480f,0,0x4948424902,0,0,0,0,0,0,0,0,0x326ac0ab2950c00902,0x25c826aed555318a2e55458168899d0f079080ec09e,0x25510ea98a23cd1133a1e85348064d804840f8f0,0,0,0,0x14f6082eba3ad5dc8a382f43c39c924d83c9901820,0,0,0x7bd465ca6aaf2b83e531849e2e908,0xc7a64,0,0,0,0x94908,0x12fc2e02dc2d62d46b56042a98a90a403d4609a6a1ca3f2993a4f00c846a900,0,0,0,0,0] ![-3220517322297659780000,436658013207033340000,-5711360106033382380000,1998614584252644480000,-1732929957715166580000]),[![1,0,0,0,0],![1,0,0,0,1],![1,0,1,0,0],![1,0,1,0,1],![1,1,1,0,0],![1,1,1,0,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 128 128 0x7ffe003c003ffc001c0018a000fd5241003fffffddc0ffda928001fbfbfaa8079ec000000f9f100000520000001fbfdd00002 0x40014c0003ee0abe0001f000002858000000223000001756c000000117800036baff00000511f8156d77fe000000967d 0x1f560d1aae2ad5b6fab4d3460368bde5118aa15b733e5a67644c768981e32f7e2510cc5e168b9c1165f62ab3c47558861d0e76a19e7c15a1827 [0,0,0x25e6a11c5c048b3d115ebe0aaec1327821,0,0x12ba2b31fea62d749b892078cd8c65915a520c80410b9817,0,0,0,0x11f31e5a4edf48c0b8a3,0,0,0,0,0xa981c,0,0,0x554199d81c,0,0,0x4d40e4c80e,0,0x1533999261904198e820,0,0,0x2b69f4d537cea2c2d43ce252048c2dc34418980e,0x6fd172399ea12da22352314bc47d988d024,0x4bd4890e4e847820,0,0,0x3066ca048c05883,0x8d6679a80d28a22421c21a20e1fa5a2bcb456818ab023,0,0,0,0,0x199522365edfc9ee893b1010f52f15a14e22295bc51b687301b,0,0,0,0,0,0,0,0,0x14f608c29f4ed0f5ba1a5726c1a6c631fb4619481c,0x91a2e25444aa3140c43a4866,0x316c10c08bf8bd9053e92a3822047435d285024c51a9865b2ba2230c24cf419c5816010,0x24ea2e6700cc705f8781c,0x12672422326f298ae2f4cc59fa87f,0,0x52d3597a6324a246c7470f66c9dc51b9873,0,0,0,0,0,0,0xb1a7827026cb34d44d1369888fdbd1ec794c,0x66d3c06a62,0x9e8bc,0x129aaf4f5929b97d11a496c0d43517817496230e4430b80f,0,0,0x14f4f45a6044cb60a886,0,0,0,0,0,0,0,0,0,0,0,0x14343c8e67234a41c80e,0xc7b00835d0550a6a51851627a1e1e2e13494657434560487e06e045,0x4be8be06d7408a38c53a062688f4ce0e98e,0,0,0x242c10dd7416d16c14c00a1e1ceab39816671249b72883,0x18f478328da04d1448b9,0,0x10d528caa437d464fa64254c4fe4f0e456768a4078,0x22ea507d462fa64,0,0,0,0,0,0xb7b00275d05c90aa5074d20199c,0,0x52cd10799c,0xa9b080960ce2ae07d5a2ea36,0xd5b082ea2e62e22de5356d0e8d8ad180999d] ![-1372849464362660560000,-129727488931178160000,-8542140051606898240000,1853943663875024080000,-734860002554501280000]),[![0,0,1,0,0],![1,0,1,0,0],![1,0,1,0,1],![1,1,1,0,0],![1,1,1,0,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 128 128 0x7ffb803ea13ffdc01d4018e0803d1650003b7f7f5d40f3dab08001dbfbfae8079ec584000f9f1e2e001a8800000d348d00002 0x4000400002a000a000007000000858000000020000001656c00000011500000098b600000000500109356c0000289459 0x18555002a98154d00a6ebd4c31295add2262a433d46dca8cf6d1439a0cb135bb267ce4cd609918531dee5c81ca6e593653162e2286444a7986dd108d160c16c09ca80b [0,0,0x25f2f2aa4a2476934d608908207d6c8a809fed108161b03c1a44832,0,0x14f39a625313c1a28821,0,0x35a606fc998a834,0x4b55241c1181d,0x9ca460533aea4ec0c1a04824,0x254650625e12e0eb6e0e9b41c1a81d,0,0,0,0x4b584c1a9f81c,0,0,0x97b3c98e05301025b4494dc4984480835,0,0,0x84a1e09300fa5b4c40e3f80e,0,0x33e73184a687835,0,0,0x4053e9ca6b554588287848d3c120880e,0x91758a22111751aa18a8a2c20c46a3831,0x97d16d1120e80c51b94d1926cce3c02d44c1981108820,0,0,0x434d2088a3,0x2328c86a0649b887079468a0111080de2a0d1841910831,0,0,0,0,0x38a91be49ec493b1010f5b51463e20c19c2c1a0581d,0x438414d1c1d1783801b,0,0,0,0,0x17d42a826045ec39c1645c1c1d834,0,0,0xa2a204b43c4341a78e24c6c0e0c80e,0x4554d94a6f1948b968a9351104831,0xdca203d43c30cea57430d1c100e80e,0x4bd2050a0e40581c,0,0x96a443346c468a07599458928a9,0x123e51471aa690294d451ed873,0,0xa0a61754ac727d86f8128b42301f3480b,0,0x48cce1b902,0x5ed4b14814646a86284614c57640a2c5c04d03e03d03c11872,0,0x7355d1341099c892b8fa318245c66882,0x1494f04e00a990145c05b03882,0,0x77d58caa9aa34f84f51e9ba75320999f73334da251ec4652825,0,0,0xa5a9a434dc0a8d83ccf83972,0,0xa1aa62a445524e2a182cce1e8b80a605e,0,0,0,0,0,0,0,0,0x4b804d581561ca42334543947a640aca6028d1812004,0x98017f18abb0b5600e8e2a51613a1e1e711339b6520149e9c93210a,0x13045552c828e2bcf10e70299d232900a4ca5c7807603102292820016010,0,0,0,0x26045d05c8494c68e13cf1079cc1b21b34806670460b4101980e,0,0x98616f12f92a43a368b41840d8a7d86f13ccd448d4,0x5055316a96b54f04d98a9a90d3229a622b33902318645c04882,0x12554cb29f05d320199c,0,0,0,0,0x545535ca92494c4a66702c81058b8,0,0,0,0,0] ![-3287070972026975720000,1995314443811073660000,-5725215816891511900000,604854380163814840000,-1669168490215113200000]),[![1,0,0,0,0],![1,0,0,0,1],![1,0,1,0,0],![1,0,1,0,1],![1,0,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t3 : Tile := ⟨(fromBlocks 256 256 0x7ff8803c003ffd801c0018e000bd0010003f7fff5400f3d8900001fbfbfac0079ec400000f9f1e2a005a8000001f3f8c00002 0x44014c0003e60aee0001f00002285c00000022300000d757e000000117800026baff0000011178044d777e000028f67d 0x153b0a58b08d7ab45baa7e5a98a0a9474a6650a6429a5422a2fefa06219ad6d9aabe96c0394d7e942438b9a88acaf8a5bd86ecb84661834958304082845820 [0,0,0x119a99519ac1979094c809430fd328320b821,0,0x1d89372c83442821,0,0,0,0x10499b0998f0c93d5b93b938f505f,0,0,0,0,0,0,0,0x11ca7d2469b98e4096d4095d108c70583516816,0,0,0x178a7d2fa1e458355080e,0,0x1108354b820,0,0,0x103a7d1ca6f49a6b49a1e1e9231110b73680e,0x137a7d8ca6f9fa2e2220da1e0e923dc8c569831024,0x1a0afa2241c9a25c8b9988330221e820,0,0,0x19b9e21a93b,0x18aa672428b9ac1a811210e518b8568ad08007f33832,0,0,0,0,0x129a635f99ba793d0393b1016b8f50a74f8a507353867,0,0,0,0,0,0,0,0,0x12fe2f627148a3818a2819a1e21a699ce5998ea9923ee8c793893468163080e,0x155a6f34a453ca2e33847,0x171b043022ba36220bd98a125269230d3ba8c36b893010,0,0,0x13d828,0x124a1b28493b118788b5e88a370883,0,0,0,0,0,0x12ea9413f1c9080884186e06829,0x12ba27826c89a6a2686a94c058b8868b4168a28e882,0x111a6a068b8,0,0x129a2da7c27ad5a547da44189e71be1bc689aa0d4228c408c,0,0,0x140a440fa06e69e7289aa1780f,0,0,0,0,0,0,0,0,0,0,0,0x130002aa6a3a2c5da1e2a90813835,0x18cb042e441ade2881d6639ccda9a41499a186148269360f009e045a18162e80e,0x10bae2bdadea8ad82a8d3a36e6a28959ce22908,0,0,0x100b04a3ae823eb6a385ba2c639e29b9cc1598abe95d17908448c3,0x1e29a232909,0x130c0aa4479828,0x12903aa64d5a623899a4a93c07a078ab866,0x12fa9419a6a,0,0,0,0x19faa614908,0,0x15bae85ea653499a34908,0,0x15eafa2f8d1ae22da56ad814a651d0249a41299a2b98a,0x1abb0a20ae216ab4b4a3cc2a341d80499a106,0x1a6b082ea2e610ab42404aa3c23a3ca341de1d4] ![-3092959374386161920000,3634227546676926720000,-17124713938401591360000,-266582309215010840000,-1046710915094752760000]),[![0,0,1,0,0],![1,0,1,0,0],![1,0,1,0,1],![1,0,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g3 : t3.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t3.rays.all (fun r => decide (costOnRay (colList t3.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2,t3]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact h.elim
def c7 : CaseData := (![0,2,1,4,3],.fixed 1 0 [])
def tree7 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order7 : ∀ x, Spans (orderRays c7.1) x → 0 ≤ signedEval (raw features 0 c7.1) x :=
  covered_order _ _ _ _ _ tree7 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c10 : CaseData := (![0,3,1,4,2],.fixed 1 0 [])
def tree10 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order10 : ∀ x, Spans (orderRays c10.1) x → 0 ≤ signedEval (raw features 0 c10.1) x :=
  covered_order _ _ _ _ _ tree10 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c11 : CaseData := (![0,4,1,3,2],.fixed 1 0 [])
def tree11 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order11 : ∀ x, Spans (orderRays c11.1) x → 0 ≤ signedEval (raw features 0 c11.1) x :=
  covered_order _ _ _ _ _ tree11 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c20 : CaseData := (![0,3,2,4,1],.fixed 1 0 [])
def tree20 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order20 : ∀ x, Spans (orderRays c20.1) x → 0 ≤ signedEval (raw features 0 c20.1) x :=
  covered_order _ _ _ _ _ tree20 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c21 : CaseData := (![0,4,2,3,1],.fixed 1 0 [])
def tree21 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order21 : ∀ x, Spans (orderRays c21.1) x → 0 ≤ signedEval (raw features 0 c21.1) x :=
  covered_order _ _ _ _ _ tree21 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c49 : CaseData := (![1,2,0,4,3],.fixed 1 0 [])
def tree49 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order49 : ∀ x, Spans (orderRays c49.1) x → 0 ≤ signedEval (raw features 0 c49.1) x :=
  covered_order _ _ _ _ _ tree49 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c52 : CaseData := (![1,3,0,4,2],.fixed 1 0 [])
def tree52 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order52 : ∀ x, Spans (orderRays c52.1) x → 0 ≤ signedEval (raw features 0 c52.1) x :=
  covered_order _ _ _ _ _ tree52 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c53 : CaseData := (![1,4,0,3,2],.fixed 1 0 [])
def tree53 : CoverTree := (.use 3)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order53 : ∀ x, Spans (orderRays c53.1) x → 0 ≤ signedEval (raw features 0 c53.1) x :=
  covered_order _ _ _ _ _ tree53 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c7,c10,c11,c20,c21,c49,c52,c53])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c7,c10,c11,c20,c21,c49,c52,c53] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact order7
  · exact order10
  · exact order11
  · exact order20
  · exact order21
  · exact order49
  · exact order52
  · exact order53
  · exact h.elim
end SharedK0S5

namespace SharedK0S6
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![1,0,2,4,3]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 557 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x8c3a9c339d4ca70ea408975140239db091ced42ae75a0373a4,0x23ac1069d605c0eaf41775795f3abc519d57270eaad877544,0x7baca805d65018eb261f758da53ac6375d62822eb121e7584,0x43ae9db1d7499ceb845675b6103acfb81d67af2eb3825759b,0x673afc041d7bc18ebdb3775e606baf2dc1d79166ebb40a75d4,0x13bb1f3a1d8b80eec5b65762c003b1221dd871f4ec34e475fe,0x43b3ae49d9d01cecdc0f766d0ebb35575d988fcecb0877640,0x46bb5e1f9da82baed301a768f093b475c9da19a8ecf8287676,0x293b7d235db81e4ed9c1476cd083b63811db1826ed7e2476bd,0x123c2d849e168a4ee84fd773a4c3b94205dc7abaee2cfd7704,0x103ccb845e45c3ef1ea1478f30f3c5204de1dc4af0ea0e786e,0x44422224210a9f7083090840648c1ee3d60ee02ef33e1d799e,0x71c2c43d215bab70ab8f4854a7ac29055a13f1110918ec8468,0x3cc3363221969e10ca44e86483cc31b23218b9c70ba14e85ac,0x98437e5461bd0090de47986ea0d4374b221b61d30da08c8676,0x5f43a60da1d08470e7411873116c3983a61c61910e1c1e8704,0x85c3c90321e2df30f149587785843b92761db83f0eaa2d8754,0x1ac3e910a1ee93b0f6c9587ae07c3ce9721e710d0f2c098794,0x8b440a41a2040410fee3587f692c3f71321f92f30fb82587d3,0x34c42e41a2161f310a095883e6f441c5aa20d2b31058f9881a,0x3cc49d0c624d1fb126460892834449126224806f122c418910,0x9fc4c220a26090512e453897037c4b517a2599ad12c0418946,0xac4e5abe27299d13849589ba33c4dc35a26588d131c9c898a,0xc9c50e1262868c313f43489f61e44ef19e27701513a87689cc,0x4fc5362b2299aed14c84e8a5a34452a0c2290869147c508a1e,0x41455a2ee2ab9391554688a8a64453f10629e30b14ec188a6d,0x9c45833e62bf95315f86f8ad28145670422b1dad158c0c8ab5,0x3ac5af2862cf88f16745c8b2254c59033a2c61891621158b0e,0x7a46052a62fe9e917f1108be84845f30fe2e188f17047b8b62,0xc6c62a0f63149d518953e8c4216c620442307aab18396d8c0c,0x1c65219e3271211934a98c8a2cc6444fa31989718c94c8c5c,0xc0c67a57a33b20b19c9288ce254c6603d232fa21195c908cac,0x54c69e24234b0cf1a55048d089546834da33fad319ec028cf5,0x10c6c70d6361a071b083b8d6233c6b01663540811a9c598d3e,0x8846ef3d23739531b982a8daa81c6d42d236805f1b31688d96,0x6547441c239a0c31cc8598e0454c70124237c8cf1be0908de0,0xb8c76e4ae3b6a711da5108eca4ac7641c23ac2111d58c38e8c,0x7c79acfe3c92c31e381d8f1a5dc78c4423bbab31dd9878ee4,0xc947ba1a23dca611ed8ac8f608147a003a3cfa431e78d68f36,0x23c7d60fe3ea1591f2c798f90c2c7c344e3e120f1efc0b8f7d,0x67480b2a64038b92018478ff450c7f81d63f42dd1f9c7b8fcc,0x9482f1be41710520a8a990327cc8184e240a22b2040c4901e,0x4e48422ee42010520f45390786b483406a419dad20cd029060,0x7ec8652b243213f21855d90b820c85b32242c0d1214882908a,0x85c8db21a46c8b9235895919a4ec8c910a4638d121b44e90d4,0x92c9070da48197d23f82d91f44ec8ed2c247592b23a0f991be,0x52492c152495079249c5c923c2fc91a0ca48c05b2430139217,0x38c94f0aa4a5829252a5f927c34c93c17249c92b24c010925f,0x2749803c24bd99125dc7992dc4649690aa4ae97d25602e92a8,0x2749da0de4e891f27307993902749bf15e4dd1192634799312,0x48ca652425281f7291c90947c444a313b250f91128345793bc,0x2d4b0716657912d2ba45995c02acad323a5608ab2abcf594ee,0x50cd941866c588535e8899aea434d713926b616135a0919632,0x50ce2d1a670e1c9385cde9c26a34e0e45a7050c336983f9b3a,0x9504540a817ac340989ca03a8150142867240c338fd089c6c,0x37d0c73d685f84b42fb21a17cab50b62ee85a81d427c24a093,0x34520b44e90115947e41ea32448d0d12ee8681eb432013a18f,0x71d2a41c294e1114a6c68a4ca20d25c2b29298d14928aca428,0x9a52d10e29669454b2070a56ea2d2b62f29571c74ab447a54a,0x3f532749e99199b4c7957a6340fd2fe85297aecf4b6852a5ac,0x72d3581f69a81154d3c5ba68e49d34624e99f0b74cf492a658,0x96d3bc0469cbe5b4df07ea6f07f537314a9b78ef4da851a6b2,0x4453e91c29f41c74f8047a7be3bd3ce14a9e49fd4f147ea780,0x20d44c1a2a2186350e841a8622ad3fb11e9fd1114fc834a7e2,0x2355cf246ae70df57185aab8a34549d2b2a4a083522c68a904,0x4e566705aafdc3b57dc6fabc27ad5e02eeaec041575e91abae,0x21587a186c3494361803fb0ae30d84e272b410bd59e502ace0,0x1fd90b186c8106163e43fb1e058588c392c4410d620c89b0fe,0x69b25c44d92a152c928ad648432b238]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 1024 1024 0xfffbffabd3ffffba00001000000000ff3efdfff7c7c60ff7ffff69b050001fdffeac8000003a36000000000000000000000000001fbfcf300002 0x7dfc0001cc1ff000000000000000000000000000000a0000000055fdfc000000835f9feff06042ef9f7e59fe00000000101 0x1f92da14cb1630ebdadbac5e72b0ed1a9e662a724ba5899e92a07a3e5b289b559e455a783e39da0d6740ca9ceb8e70c9193e5ea30752887f7e1ddc986b36a0eb5b80b [0,0,0x135b320c1ec7578b1bcb6798788714630b998273e5f025979177140124111,0,0x4f7b1d1f4932705d09823d25e45acf6931038,0,0,0,0x107ec641eb1716a6085cf9b96f,0,0x198e728b391d,0x112ec5ddb9d66c67303691d0b1016012,0x1238062778519d20c27319b9ca1c8f6e7186f22f97c7d2476438221fa068c580c28a022b2806,0x642818,0x4c7cfeb1b88e75aa79d217b12f85a49c48c47c33dfd8c702401e146034a380a004,0x4739ceb4646c455778bd,0x61c9cc08e718f993d102474466dd81a49203f5c808,0x15e6b860badf7de7430e8265ba061c780c,0x55baf628eb86c3add47e7391b9c36823040711a80e,0x4459d258e49c44c1f81a0ca03c0280d,0x7ecaedaa27809280e,0x13643562feb4c9008f08eb709ec0bb1962e41e41cc8c86d2ee0eb3a820,0,0,0x136ab74eb9dec726202796f1070a15561afde82c14e098f980e,0,0,0,0,0x1e3ac90c8a9c2563467981a98234e56c4342a4bf89502e,0,0,0,0,0,0,0,0,0,0,0,0x4729de29a740438cd0c952a2fcb58b9c2e1b5d583a022088c4820,0x4b446dac955aa71aca900ee7b01b9da,0,0x100ab0ce3a827de8fabb9f81fe2f470826,0,0,0x470b2454ab6df1ac92e6b171ba82a4a898009aa190180b4656cdf86b,0,0,0,0,0,0,0,0,0,0,0x562ada1deb2069ac46ce967fe9ab4b64682d82ca188ae0ac,0,0,0x4e15e1ae0526b6927ac82c611aa7652a9125b2a6794381e68ae0922b22181f87604d,0x104abb060adc17eb09439f90ee5b8e38c0,0x40cade2caa0e328ca8b829e2506686c,0,0,0x5a6aeea9ab890f8cc1962f8b8894,0x647b162f22f0942b98bf9d378e4d84a80991c20a06ce380d,0x587b1a2fa2ea6bab9b6d93ec164f21b93621249a018c606a0354c807,0,0,0,0x1a1e77c719d03f2608e7822014,0x5dfaf64b6a789207c8c19d4682738e29881449624c07d8bd0820b04d818,0x136c06ada0cb0bd099997a4a2461fe14a7b33d9d4286740af9306262f42b826,0,0,0,0,0,0,0,0,0x1962bb8b91c1adecfeb488192c12010e1020f40f299a332188b852a2509283b,0x423ade128012470278be24e2501d80d,0x4ba158ae2df64b0cf91c1123317b8ca89a2f8ca823,0,0,0x1354f7ec60c28169d16ca70001982b925e05995a,0,0,0,0] ![4665459694224362780000,-50282215072507609600000,-23979210661973827580000,5900249351262361960000,-4613646077517421600000]),[![0,1,0,0,0],![0,1,1,0,0],![0,1,1,0,1],![0,1,1,1,1],![1,1,1,0,0],![1,1,1,0,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 1024 1024 0x7fbffeabc3ffeaa8a8000000000000ff3ffe5bf7776e07deeb6f69b5640117dfaa2ca800000210001200000000000000000000000d3b4d305002 0x7dfc0c15cc1ea00000000000000000000000000000a00000002455b5540001424357954b6074aaef907ad9fe00000000121 0x797b9e712e33b1ac55aead669ab1a0a9e9a5a4e8f277ffb9d8eb274f969ce866737589bff466ab9999c3fe602b99576b653e689327aa4b618917f8a38fc18b5eaa23f7484ebe20388380c [0,0,0,0,0,0,0,0x4bc9369ec91a6f46425096f1de5943e95a,0x4e69ec072595fb821,0x4bdb3832c3281f20f67b1b89bd198194188a625e1ae96f54a59457c522899442e24b04a84e8cc02c,0x150208a63806,0x55381a012,0x1732b9c409d01cab627217993520647432d4f8c71fa1b66b822f3e05002127806,0,0x13233200aa7b0798789c29de1d61c529a6f86e85199d56263c6300d96b14b14713f65a4cc4bc49c48c47c4444340900784081a004,0,0x54d9cc0cfabe31e6a81a016,0x1592b7df29d030e4c4e88bf9021ae5580c,0,0x100e764529d225e7301399da9a63c21965,0,0x13a6b1ca709d0fea3c0ea743a6879c2e0e90280c,0,0,0x412b38d3e9207f8f28bf18a1aee0826,0,0,0,0x119e8800b86b,0x1ca2cc0902a39f85e27b28495b0f30e11162fc1304483aea60e019822,0,0,0,0,0x725b3856e7e0b69650ca53c41c568bf0a11d21ac1128183e0860c8a2826,0x467b9e002ac438a7a20e0b66a85c8d594f08dc822250e87d,0,0,0,0,0x404b3833425e20a881459571ea53c39c37435c3457d83e7ba0c87b826,0x104ab8cb2cec9d007e2fcf58b90a9fd2255f586d0861acad83a,0x407ac90dab0f00a3c022738588791220c80080c,0,0x470b702be9204d86b,0,0,0x4f9adbddab24852c598009306a23c21da4832,0,0x18eae3290ac3652ac70ea8027e25a9e88d88ab14a202081b6136590cc94f08b058052,0,0x1a4ead4aba7a21826659054e6b8ef0ebbc21f46b84e,0,0,0,0,0,0,0x7c0a3b1724b03f9938ee0f62d02b17f821,0,0,0x1c16b68b4080ac8136b1137ac22b855293c8fc3ea3b3fa4b04382e83988e07207a13c83821,0x4f0a8141293c500669160723881780f,0x10b2471338cc3722e00a89462a1b02f815,0,0,0x12f0332b785291c446330368b8,0x4d6b302f62f4c2eb88baade5d65104d941934cee4c1668be,0x100ace225b1c2fa2f82ea8cab984f04e9429341224702c073807,0,0,0,0x1364354072c609588e07d1269c80e6600569641560e00b838822,0x1552dc0da0d68d60d59d9b1c1ea7405f9ce1aa1aced80e,0x639b7036c29e2660a2743f196a37a2242180c,0,0,0,0,0,0,0,0,0x12e837eb8848ade2d2c56b183e91c3024584083d16a8ccf96321f18b8,0x1026c6001ade07e4707c916066320038b8,0x4b90c7ade12095647041916,0,0,0x4c93d8b1830a59a5e13b95a,0,0,0,0] ![4098608423977432920000,-48235197829112475640000,-8448660281477484780000,7955059904102100080000,-20107907108496406100000]),[![0,0,0,0,1],![0,1,0,0,0],![0,1,0,0,1],![0,1,1,0,1],![0,1,1,1,1],![1,1,1,0,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 1024 1024 0xfffbfeabfbffeaaaf8000000000000ffbefdbbf777eeafffeffd69b574851dd7aaadaa24000a10000000000000000000000000000d324d305002 0x505400048c1fe00000000000000000000000000000200000000010255000004243569d6b6074e2ef82aed9fa00000000121 0x1592dc0dfb684c6cd139b0dfaac273fae1d6eb662aad5d7eb1661a902da77d869b2e6669b7d99c47a5856593438a4caf292675a2461688f866204ee87355e1aec784eec21016583283606fc280e94e03308805 [0,0,0,0,0,0,0,0x1522c1cc0d50aff1f556e7786344f9821aa55c41d03807,0x4bf9de3b67242b982,0x52b9de1bd1884a66085e04b96f15f61255eb894f75a4b00e40b0cd807,0x19860883a806,0x11e218a748479c621e56f6693b0aa06baa816012,0x13120f2b8c9008e07335a9caede71858956b7e4ace991d39633432c324368b906dc0e021f1806,0,0x6c5b0c30b1be1ba9e26cc9e9823f65b24b95b14c14b13fc724cc4bc48c47c467d98243ea068f6804,0,0x401b2d9be748659a711110d0cf0c7cea2fc258240ba08807854816,0x427ac74b274a079d0141129b5245d3386b33a099ab80c,0,0x41db3519e5f05a03092c43249c44c3b81a,0,0x4d9211ad353ab0c77a9c2da740af9c81ba2bff48790d21ce3383a020,0,0,0x12487627b0489831165f428730826,0,0,0,0x174a99837889,0x47988998220a55c3cc385c98950be0e8a8822,0,0,0,0,0x416b2c1fe1f21fa7b0b798205e55c54d4694f0ff0f90e70d70d18c22244b86b04403e,0x5ffb3825e7865f43acf48897962046186b058052,0,0,0,0,0x7e6b2c3283241f82066706506400398246a55c375e888f04c,0x16b6b1da79ec202742af8b92860e80b8c4822,0x1126b459da9003e740cc92d02a1e492832,0,0x10badc005ac58b2998119d0c065b44286b,0,0,0x138409ada0d50cc131ac928227423c2727406a82a98317584259c8f8933e60ea06832,0,0x19aedc1bcb687fece1d4ad5ac2b0c59ab127c2181d708d17e1ac48840,0,0x136c4eeda2aeb34e96ac480a288912822248f81b,0,0,0,0,0,0,0x1652bb01eada7b6b4bb5ad00ceb1043b908ae9ce2493784f047,0,0,0x111ab62cdac88a6b1839ac443a4b02e82b0fb892084b6e1c80186a05c,0x50aaec0aab101f86a0161043c80f,0x46aade47e4a83e8cc8d6250054fb809,0,0,0x1412bba2eae41fab781a92c1964709a8cc0a8,0x1836bd8bd2f1ae23e6b78513329367b24d04c0c48be,0x4be8be1f1af68a2bc8ba8b98d0ae2198b825845204f09893a3324d8ab934,0,0,0,0x1e1ea70958a49ca9867212b95b,0,0,0,0,0,0,0,0,0,0,0x12f0a32bb8ba1d0ae422ab7b31ada2ca2b24712a9160f44b2331188b8,0x1162bb864ade072b68718cc,0x175abc814aee4aeb781aada12080a470408a08cc0b0,0x1052c215eaec2feb8076ada172b61ee966,0x132030eadac1aaeafe5ba5f3b396e,0,0,0,0,0] ![-5882975778758030680000,-49525861317236889460000,3887240406891457280000,5754062156730084380000,-20489379415199817960000]),[![0,0,0,0,1],![0,1,0,0,0],![0,1,0,0,1],![1,1,0,0,0],![1,1,0,0,1],![1,1,1,0,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t3 : Tile := ⟨(fromBlocks 1024 1024 0xfffffffbfbfffffef8003b28000000ffbefffbfff7ee8ffffffff9b570001fffffbfaa00003efeaad000000000000000000000001fbfcf304002 0x1700001cc5ff00000000000000000000000000000080000000000349c000000035f9feff00082ef9f7ec9fe00000000001 0x653b156dac4797aff15abf6d1ae1972b77a6ac39ce743b99ce9d670f8e967aca597c695f4fe567f6955c42314d98c390a2f7d88b5ba61c59586bb4a0639a8113820399a80b [0,0,0x1ee6c308e07585c2a496b0964a04904680908280f,0,0x4c3adf1f41e217c0de594bb95b0383ba0b8db80d,0,0,0,0x4f292c113107,0,0x10e25782c53882200603221806,0x158ac40c39ba9cc0a60685580d,0x4c2e449cc1caa367186f1a18cd0cb80a0887f81a126030021dd806,0x1422751829c013e314ea879,0x1086c4045b0c17416c11411110d0cf0c78a62fc0787681a016012,0x146675043c518bd0b3f6a2bce680e,0x12f2c50c3b105c6719b995baee0682280f,0x5a2add0eab1c9a9ded3e748129d0c9630c4f8b9c8a09a0a80c,0x132e7508c9d01c45da70cf396a1c259c9e8c5bfa304ba8bd,0x43eb1419a5acc08bf,0x7a8afd1b67527c9c01bb4b20608e80e005,0x4b4e71a3a3127408e8f530a1e41cd4086d02e1add283a020,0,0,0x49207c80e9d41782be2f78c8a15e21ac0b01580e,0,0,0,0,0x5a3b540f6bb81195b140f664a03cd9086d16a0eb1082e,0,0,0,0,0,0,0,0,0,0,0,0x7dfa40cbe778269d0ebe2e5aa8791a21b56483a,0x41fa400fa7382ee858871ca1e42586b,0,0x108ec54929d401a738ab826,0,0,0x13642f4072bb8b2e46ac729ce7a9d09588f18da3a1ec7fa565798871e21ac1301f83a,0,0,0,0,0,0,0,0,0,0,0x15f6b18a44c0958022552ad89204e1c04586a,0,0,0x4f7ada2d02c8dc23d0380268b40ac546248338784061c024827,0x458ac204a709008c01ca2800b827,0x43996446a3303202a03e86c0ca08c2181b015,0,0,0x136ab791095a56a4b02680d,0x4b89cfade1829d054c4c0ec92c1920466480b,0,0,0,0,0x196ed50c8025aee1e60ce77b189c818c2161b44c83a,0,0,0,0,0,0,0,0,0,0,0x4ba0b912dae0362b68482e8916102406331148bf094,0x452ade19a5688292c0a64580e80d,0x43dade1064b0ec9161023300680c,0x122ec50c1867afe8bab685a0119640922b8eb80f,0x4c4b7eaee2ec2be748e69c816e32259090822,0,0,0,0,0] ![-8271957735890648620000,-48716675424139191200000,-16706827300224544280000,731511738623125260000,-4180009630501487120000]),[![1,1,0,0,0],![1,1,1,0,0],![1,1,1,0,1],![1,1,1,1,1],![1,2,1,0,0],![1,2,1,0,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g3 : t3.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t3.rays.all (fun r => decide (costOnRay (colList t3.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t4 : Tile := ⟨(fromBlocks 256 256 0xfffffffbfbfffffef8002000000000ffbefffbfff7fe8ffffffffbf575801fffffbfaa000028b2080000000000000000000000001fbfcf385002 0x1780015cc7ff00000000000000000000000000000000000000000bc34000002c35f9feff074e2ff9f7edbfe00000000021 0x1e7b1510b07caafdedaf63c9c46c9bf809653195991957bf955d494fc09429c9348292e3e82ca6811a980e2280c [0,0,0x180b10a49bae696b12412301e,0,0x132007b142ec18c17c17016c1896b329654895b140111,0,0,0,0x102b10659781740d965,0,0x1009cc019c80b14c8220480895806,0x102b1034aeb0d9d6279ccc79c6988c7016012,0x107ade238d69cc1ca479c81bc0096e0e964c092d8791d248cba38220f80cfa80819806,0,0x169b1030c3c9d61c18c9be5a9ba0c9651b91f10d0cf668c70bf024,0,0x105b1030e379c60491df581a5580f4e806,0,0,0x10fb1426ae701ae309adf0981a0680d,0,0x135429023c23a639d2c48b90af038799b8736a83ab082006811,0,0,0,0,0,0,0,0x11e60a9c80f3628950583a02e,0,0,0,0,0,0,0,0,0,0,0,0x12d32cb4dac92562408c9de0bb0ad0a90b895068790f873d386d04c1983a4e820,0x189a9c1b9c4538731482c02811,0,0,0,0,0x136489ac975a9c274729de9b9d2a69c4bd9c3849596b83aab82c,0,0,0,0,0,0,0,0,0,0,0x14caef169586d9561130f40883b5080d,0,0,0x12f5bdada2d027ac82c6359c23f9543e9430e00920864080d,0,0x10eade1f5099642e8cc0c82b86c5c8390e823015,0,0,0x1c1ae840ade3e92c488ca0680c,0x12f811af6b2aee0caeafdae20a9c31441361307e92a128e391e1184e811,0x12f22f0bdaead8ae6059bf2a94f14813c629347c92e8092a005,0,0,0,0x1aa9c890895,0,0,0,0,0,0,0,0,0,0,0x130a2eadeb695aa2920102d08cc3a8b8f4878a28392b80c,0x12e414ade4a920,0x13dae859ade99978109207191c918ca,0x108b10eeb0634afc41ada1683195810e106,0x13121e2b49d6fe96e15964,0,0,0,0,0] ![-1177110919026232780000,-14764257363958703400000,-4412376968839380000,-1373656142904503380000,-1120127106746850500000]),[![0,1,0,0,0],![1,1,0,0,0],![1,1,1,1,1],![1,2,1,0,0],![1,2,1,0,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g4 : t4.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t4.rays.all (fun r => decide (costOnRay (colList t4.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2,t3,t4]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact h.elim
def c25 : CaseData := (![1,0,2,4,3],.fixed 1 0 [])
def tree25 : CoverTree := (.split 0 2 1 1 1 (.use 3) (.split 0 3 1 1 1 (.use 3) (.use 4)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order25 : ∀ x, Spans (orderRays c25.1) x → 0 ≤ signedEval (raw features 0 c25.1) x :=
  covered_order _ _ _ _ _ tree25 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c28 : CaseData := (![1,0,3,4,2],.fixed 1 0 [])
def tree28 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order28 : ∀ x, Spans (orderRays c28.1) x → 0 ≤ signedEval (raw features 0 c28.1) x :=
  covered_order _ _ _ _ _ tree28 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c31 : CaseData := (![2,0,1,4,3],.fixed 1 0 [])
def tree31 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order31 : ∀ x, Spans (orderRays c31.1) x → 0 ≤ signedEval (raw features 0 c31.1) x :=
  covered_order _ _ _ _ _ tree31 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c34 : CaseData := (![3,0,1,4,2],.fixed 1 0 [])
def tree34 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order34 : ∀ x, Spans (orderRays c34.1) x → 0 ≤ signedEval (raw features 0 c34.1) x :=
  covered_order _ _ _ _ _ tree34 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c35 : CaseData := (![4,0,1,3,2],.fixed 1 0 [])
def tree35 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order35 : ∀ x, Spans (orderRays c35.1) x → 0 ≤ signedEval (raw features 0 c35.1) x :=
  covered_order _ _ _ _ _ tree35 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c42 : CaseData := (![2,0,3,4,1],.fixed 1 0 [])
def tree42 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order42 : ∀ x, Spans (orderRays c42.1) x → 0 ≤ signedEval (raw features 0 c42.1) x :=
  covered_order _ _ _ _ _ tree42 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c44 : CaseData := (![3,0,2,4,1],.fixed 1 0 [])
def tree44 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order44 : ∀ x, Spans (orderRays c44.1) x → 0 ≤ signedEval (raw features 0 c44.1) x :=
  covered_order _ _ _ _ _ tree44 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c45 : CaseData := (![4,0,2,3,1],.fixed 1 0 [])
def tree45 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order45 : ∀ x, Spans (orderRays c45.1) x → 0 ≤ signedEval (raw features 0 c45.1) x :=
  covered_order _ _ _ _ _ tree45 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c102 : CaseData := (![2,1,3,4,0],.fixed 1 0 [])
def tree102 : CoverTree := (.use 2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order102 : ∀ x, Spans (orderRays c102.1) x → 0 ≤ signedEval (raw features 0 c102.1) x :=
  covered_order _ _ _ _ _ tree102 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c104 : CaseData := (![3,1,2,4,0],.fixed 1 0 [])
def tree104 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order104 : ∀ x, Spans (orderRays c104.1) x → 0 ≤ signedEval (raw features 0 c104.1) x :=
  covered_order _ _ _ _ _ tree104 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c105 : CaseData := (![4,1,2,3,0],.fixed 1 0 [])
def tree105 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order105 : ∀ x, Spans (orderRays c105.1) x → 0 ≤ signedEval (raw features 0 c105.1) x :=
  covered_order _ _ _ _ _ tree105 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c25,c28,c31,c34,c35,c42,c44,c45,c102,c104,c105])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c25,c28,c31,c34,c35,c42,c44,c45,c102,c104,c105] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact order25
  · exact order28
  · exact order31
  · exact order34
  · exact order35
  · exact order42
  · exact order44
  · exact order45
  · exact order102
  · exact order104
  · exact order105
  · exact h.elim
end SharedK0S6

namespace SharedK0S8
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![3,2,1,0,4]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 587 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x293a9e1f9d4e1faea655d75300239db091ced42ae75a0373a4,0xf3ac2011d60834eb02177579723ab0519d5730eea89387542,0x12bacd83dd65402eb280c75930fbac6d31d63042eb14117589,0x53aea021d74d9ceba48975ba2b3adb081d67e4aeb3d79759c,0x38bb0d041d7bc18ebdb8575e606baf2dd9d790fcebbc5275da,0xebb352f9d90046ec7d36762e03bb16d79d8b000ec48be761c,0x673b431f9da019aecf9857676043b3ae49d9d01cecdc0f766d,0x92bb5f091daf57ced788976a4723b50069da3c24ed1d387688,0x723b7f225dbe968eda0ea76ce0a3b66841db1c08ed8c1376bf,0x123c2d849e169faee54987728293b910e1dc799cee31387716,0x103ccb845e45c3ef1ea1478f30f3c5204de1dc4af0ea0e786e,0x48c1ee3d60f61e906f090837671c1942220c902ef33e1d799e,0x7cc25525612a12708d87d846850c2241861111210834598418,0x6442674c21333230988a984bc88425d44e12d2710964ac84b0,0xacc2a63e6152a050a4161851c6b428b4fe14524309f8bb84f8,0x3cc2b832215babb0acd10855eb6c2ae2b2155b0f0aa8688552,0x84c32931a19389d0c907986463842d82f216b2110b18a18588,0x48436b4961aa86b0d442d86a034c33b2c219c9f30cb4958658,0x8c3988b61cc03d0e080486f254c37506a1ba6210dd0f486d8,0x643c5b221e283f0eab5a874cbe43a258e1d08370e74358732,0x34c3db2561e781f0f3a5c879c6343cb0261e51ed0f2479878c,0x75c3f758a1f9b130fc94487dc25c3ea0961f4c6b0fa44287ba,0x30c47d11e23686911ad10882eb6c4165562071e910342087f7,0x67449910624c15312546789284c449013a24606f122c3f88fe,0x37c4c52b625c9bf12e09c896a2f44b317224f12b1274318934,0x3444e919e27302b13964089ca7ec4e11e626e89d137046898e,0x1fc51f16e287b2714388a8a1a1e44ef17227708313ad8a89d4,0x7ac5572462aaad714ec598a6e0c4536a4229b00b14c8308a42,0x4445b138e2d79211620f48b0e084563b5a2ad819156b3f8ab4,0x2cc60f2423072bf1818ff8c0ab3c6024b63000f317f4c88bf8,0x1546330b63192f518b8dc8c545046291623129611851168c24,0x1c65231a3288f91938cb8c9a4846451663220d31904428c7e,0x1467ac6633d1db19d82d8ce415467132232b8f31958f68ca6,0x96c6a455e3511911a7d308d3c14c6840aa341a7519fd2f8cf6,0x1ac6c30b63610d31ad8b08d681dc6b11663581ff1aa0998d4e,0x7a46e72423731611b8c698dc246c6d04163662811b2c268d8e,0xa2c74638e3a20f31be44e8df06346f54263799971bc1338dde,0x7479f55a3cf1ad1e6c0f8f3541479a0763c6aab1db8f48eda,0x30c7d60fe3ea0511f0cf48f7e05c7bea423df21d1ee8f58f40,0x56480c5be4058d1202895900e2e48063963f42dd1f9c938fcc,0x5dc83004a4178df20b879903264481857640a0cf2040a9901e,0x20c85b3e642c12b215c9c90848148402b641e9bf20f01a9067,0x30c87613a4350f321a4fd90ca54c8614424300d121753890b8,0x46c8fe2424741e9239d1091be54c8de11e4450e12220a190f0,0x21491a0ca48c05b24301392171ac90b382483a7d240d039204,0xa494a9e649802124be4e925e49492c1de495079249c5c924c,0x54c98119e4c005525742d92b843c9584124aa251254cfa929e,0x4ac9c81a64de08526e82a934a16c9a42fa4d00b32628909312,0x50ca2f1c250f88f28744e93a41bc9d11de4e714527305c9392,0x9c4a4b1a2525221291ca9948c7eca421e651f09d28f4619462,0x5dca7735a53590529a90294ce4e4a652565281f3293c419498,0x674a9c2b254d9532a6067952eaeca933225478f32a386f94f2,0x2ccae80fe5698c32b445195822dcabf17255092b2a8068953a,0x30ccfb1565b19112d84599674484b392465848b52c1c3b95d2,0x444d8b10a6bd0d335e4899aea34cd292c26941c93490a199f8,0x66cdc641a6dc93b36e0619b3c1fcd9d11e6ca8e13650e39b18,0x71ce2d23270e1d3386c7e9c2eb24e0a41a7049d3372d4b9b94,0x81501c2b27c20d13e0d139dc4564ee11c271b97938d9459c5c,0x7509f092824c254114f5a05eab502e48681317740949ca03a,0x48d0d13d6868177432013a18f37d0c740a85f84b42fb61a17c,0x4452b642a9571474ab468a4ba20d25c2b28dd8d146e81ea324,0xa52f5b0296da4d4b6946a5ac1c52cd15e9648754b2055a56e,0x2ad33d1ce9961814cace4a64e29531e23298d0af4c641fa5fd,0x35536a0e69ac8ab4d60a3a6a031534f1129a38d74d1888a67c,0x8bd3bc2c69dd8234e5e8ca6fa74d37c1fa9bc1134dbcb1a6d6,0x35d3e92d69f41c74f8088a7be2bd3ce2329e68a54f24e4a780,0x2355cf1beae712357185aab8a20d4dc1a2a6d86350e841a872,0x5dd6703d6b34123599c16abf70ed5f740aaec041575e9cabae,0x23d85f1a2bda9595ed041ae26345712272b3d0bd59e46face2,0x4ed88d41ac460a561fc8cb0f62bd87a222c349c761a070b0c0,0x1a59010c2c7c87f63e05fb1bc4ed8dd1fac681d363308cb196,0x34d96e10acb68ad648442b23a19591c156c85911642847b204,0xfeccd8c3666889b2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 1024 1024 0x1e6218184001e71e1c411de6191cc4101c5de841c06706ff2838ccfa3cf03128380e7f1e14041e0786e5010401018740004047e1c600001f19f18a1303 0x20208e600020e38e0008606319e0a080008a0788080005c3010001014ec1405080a1e3f8e0b829181e78fe661829fd8f980e085ee9e0220a71e05c 0x190eec37fba4a7ad9d77b39646b37eeaa184ea6802a8aa6a8abf19d3f7e73e289c477270abf95dc763e2b98f7e563ae378d4436229fc889ff62036d816a42056a380e [0,0,0,0,0,0x1442cec5fa8a2067652894811f29e1e8df863,0,0,0,0,0,0,0,0x44ca942421567142095c0df2f62ad6e814,0,0,0,0x123acea87b383192881f51d418614d2da4b0a18f916a34e7787b66e1c54e862,0x53aaff3da581fa92e88e265ed8896a20915b80e,0,0x114a7613f949,0,0,0,0,0,0,0,0,0,0,0x148acbdd4b051b6a8a0ea9492e7b86e8360438d5052220130cd825,0x1374862cec8d088a2280e764518998fa1110f825,0x7eebb6b72cbd0fb1119ac15bdaeb268d6a93376a224667c9d39610bb,0,0,0x1192bf810aa2042a811f9be01e584444318d300620419817,0x13232c020241a7646711f94874218d28834,0x13d698ef50e00ddb2ab68062cecb9b2d26e26049e8396d9c4d7a7014b97122e3b430c2e4078994a61394b834,0x4f619bbd439437832b30f39eb34b089b0852229c2d224b43f8f8c321f92d834,0x139e2a820e9387d8129c447a5744ac2d8ec2ba34f418aa00b,0,0,0,0x11fee90edaff04aba9eba9a2481a63ac4d88a,0,0,0,0x18babac63aa268aa50a19ee1333ca1fc77817,0,0x4f38f30f0032b682e32d72d5bfab4c7694870211024834,0x13d0392bbec4500ad306e938159c0,0x13d23a03032d12ba26a06959213837834,0,0,0x12064b8b78f772222a63870,0,0,0,0,0x173a3b2c28d2,0,0,0,0,0,0,0x19da7c95f898,0,0,0,0x10b6cec229c0,0,0x1e72a28d692e,0,0x13be3b83a238a3882b22a402ea88a60a189e08a01f9ce1863b0df87b,0,0x4e4160b6635c70ac143aaa22929308306e9f287e6f85cc8d8f6,0x1412bfd85acdb5e83844d7084e,0,0,0x4ed0eb8eb0dc909aa24427b8ab92f60e354da88b065,0,0,0,0x4a2b7e35e350102cb06bafe2101b000a5c021898,0,0x704b2c2065c0548ec,0,0x107a760bf9be0c25c12b9600ff0b63b078824,0x4a1b6819e701fc971,0x16eeec164a2a,0x13ca042ed8e735cb7e72ea880d9d2,0x1d7e938918ed] ![-352201342608160180000,-8045056424595510520000,-9353021863709487120000,-53681985858647160400000,-4645638849654941500000]),[![0,0,0,1,0],![0,0,0,1,1],![0,0,1,1,1],![0,1,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 1024 1024 0x1c1e6018180019c71e1c411de4191cc4101e7de0614067c6ff2030ccfe3cf830203e0e7f1e10061e0786e70100010187c4004067e16500041f19f1881b03 0xe0200e600020638e2008604319e0e000018a0388080004c3010001014e43c0500020e3f8e0f808183e78fe6e1809fd8f8806181ef9e0220031e47c 0x1b8aeca7bbb096ece70eb2d50ac493bafb0d6a8f4aa8e5ae8d8959bb92a52e6c92e1d63e19a8ece9e2a473899f3e23bd0882f661efe0870ba60cce8824 [0,0,0,0,0,0x1402cef67a0207676480984afe5200b899,0,0,0,0,0,0,0,0,0,0,0x423aff2424d28d0bb99f0463b6b2837,0x4c64f8afe1d47765c05344b28e8f91120d71e82c,0x133ec48cf9d85d24ba7989949a091a480e,0x13c2cb4f1affa4e8d88a8339d64be611b494b0b23ac25c59833,0x114a7613f949,0,0,0,0,0,0,0,0,0,0,0x177ed70eab13066c157daa20b6a602b9d9d2213131825,0x1a0aed80db6878acef12a224da7ca0a9e048e7649c99f141044,0x1702dd0cbd01b11cc6c149a174a4c3b2889eb9f21ee71a6f86c03fc628d364a2ecb684c,0,0,0x115aa881d92f0be0942180f,0x11eeda003b3b25e808d89e042e76467061c47e04834,0x4f4827b9439238036a27ada0cfb11feeb00980838869c03e25c444c30e948b974218c138a8834,0x1372e50dab3930f26a94a7d1a79c0a9a67d6e9613ea3e33a87d,0,0,0,0x1472ec983bb0f72e30d3decafb2468c6612d98eb0db69a1f8e082d,0x422b8c2d2a389207e8eb08a2382587b,0,0,0,0x18d2ed0abb13f46a6030a940d815e2a00c88f,0,0x4f30ee061b6845ececb8cb5cb4c5a9f246e7803f834,0x4f41eda4e072610898d31a20d06080f,0x13ce3c03a066ae50b54b4403ac02a60ee939ac9f47427004d9615aa2e4c487d022,0,0,0x10eac48ba82e8821320cc8d824,0,0,0,0,0x173a3b2c28d2,0,0,0,0,0,0,0x1796e423eb74126d791da34416260aa80f,0,0,0,0x10320d00c80f,0,0x106ac4b13a8a166760758ec9621f8b480e,0,0x4ef97cbb63a28c2e28ac8a9001aa2288286278228de66403c8d2,0,0x4f2a19b9037e3723662cec14afa8aa4c21020c2067ca389be1151111e63aa6c8bb,0x157ee50c0c15a4e55e5862e863,0,0,0x172aed0e70e38e2178b5c35abebcea942842401deda66e86b8859900363b46e832,0,0,0,0x1ed6d78a6b5c3507c2bf8118d2,0,0x4c7b38322786c40549705320d81e80f,0,0x5ceb8a12ec40d3970,0x19d2da0ea96115a0d04b80f,0x13a42a8156a28089d8f2e7581e870,0x5f2aa2,0x4e7895a8a6fe939aca34] ![-1561268895897715720000,-4496535236619363760000,-20175459393217551840000,-52109884347869550960000,4332613684928387800000]),[![0,0,0,1,0],![0,0,1,1,0],![0,0,1,1,1],![0,1,1,1,0],![0,1,1,1,1],![1,1,1,1,0],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | h
  · exact g0
  · exact g1
  · exact h.elim
def c86 : CaseData := (![3,2,1,0,4],.fixed 1 0 [])
def tree86 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order86 : ∀ x, Spans (orderRays c86.1) x → 0 ≤ signedEval (raw features 0 c86.1) x :=
  covered_order _ _ _ _ _ tree86 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c87 : CaseData := (![4,2,1,0,3],.fixed 1 0 [])
def tree87 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order87 : ∀ x, Spans (orderRays c87.1) x → 0 ≤ signedEval (raw features 0 c87.1) x :=
  covered_order _ _ _ _ _ tree87 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c89 : CaseData := (![4,3,1,0,2],.fixed 1 0 [])
def tree89 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order89 : ∀ x, Spans (orderRays c89.1) x → 0 ≤ signedEval (raw features 0 c89.1) x :=
  covered_order _ _ _ _ _ tree89 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c95 : CaseData := (![4,3,2,0,1],.fixed 1 0 [])
def tree95 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order95 : ∀ x, Spans (orderRays c95.1) x → 0 ≤ signedEval (raw features 0 c95.1) x :=
  covered_order _ _ _ _ _ tree95 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c86,c87,c89,c95])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c86,c87,c89,c95] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h
  · exact order86
  · exact order87
  · exact order89
  · exact order95
  · exact h.elim
end SharedK0S8

namespace SharedK0S10
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![1,0,3,2,4]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 563 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x673a994e1d4c1c8ea308975140239db091ced42ae75a0373a4,0xd3ac0c95d5e82eeaf2be7578c8baa2575d5099aea787e7538,0xbaca031d64c3eeb1b52758c10bac5045d6243ceb08047582,0xc53aea021d74edeeba48975ba2b3adb081d67c4aeb360f7595,0x963b0d041d7bc18ebdb5c75e606baf2819d790fcebbc5275da,0xa33b2e391d96032ec7d36762e03bb16d61d8b000ec4980761c,0x3f3b40149d9f2feecec087675c5bb3a039d9b81eecda1d766a,0x9bb5fc95daf848ed7abe76bc0d3b47849da3abaed10fd7686,0x9c3b8b391dbf912edf4b476d0753b67051db3420ed8e0476c6,0x73c37091e16c24f0b4fd772a4c3b94149dc8870ee3cce7718,0xebccf081e65c22f22e1f78f50a3c79879e29026f0ee257875,0x2cc20c2460f71eb07b0f483784841bb38e0ca111064817799f,0x4842ae3d61482ad0a395584bc7a425d53a11b1d908d090841a,0x4ac32c42619498d0c9c4e86483cc32338e16c1110b58f4855e,0xd4374b221ba24b0d543586a216c3501a619d9610ce4f9865a,0x8b438a07a1c12b30df8f986fab3c37a0121bca5b0de07986ea,0x6443c507e1d57010e984c87441b43a10661ce8230e62b08718,0x4ac3cf03e1e74b90f38c6879604c3ca3da1e48f30f180c878b,0x9844160821fde4b0fdc3587e616c3f20961f4c850f746987b6,0x1a446b1a621716110b0f988404ac41f4b620e2af1068c8882e,0x54c49519e24a13112404e89181bc48b0fe23f8c311f44788da,0x6fc4b827225a8bd12cc5c893c4ac49d0c624d19d1264418930,0xac4e59022729fb13847989ba2744dc11a2638df1314ad8972,0xc9c50e12628687913bc5c89dc20c4eb62a2750d113a46789cc,0xc4536aa629b00d14c8798a5c27452d19629094f147c758a1e,0x8145572722aa92b1500f98a7e20c53c5fe29d8d114e9108a6e,0x64457f1e62bf0df15a4bb8ace084563c522ad819156b438ab4,0x2e45912562c80d11634ce8b1856458b2a62c40cf161d5d8b06,0x54c5fd4422fe1e917d0908be61fc5c31862e088f16c4348b5e,0xb446293aa31286b18842d8c402cc60f2423071531818678c0a,0x33c64e2a63269211914598c881546330b63192a518b9848c54,0xac467613233906d19c4908cc07a465f44232b9531958038ca4,0xaac6963d234a85d1a10368d069b467f61a33d80519eb908cf4,0x1ac6c30b63610771ac4598d6033c6a8102353a211a7d6d8d3c,0x7a46e72423730551b542d8da85a46d04c63662d11b2c218d8e,0x50c7341863990b31c08908e0254c6f919e37c1531bc1108dde,0x88476d44e3b52711da4ac8ed07cc7652563b208f1d18708e88,0xa1c79a4863c703b1e34bb8f186447774c23bb3231dc8a98edc,0x3447b95663db1f31ed5028f4007479f5863cf2291e6c0f8f35,0x3cc7c83223e3ab91f0d108f7e05c7bedb63df1591eed8b8f74,0x34480a2564038b92018758fd0b747e730e3f321b1f58a78fa8,0x37c82e1e640c99120615d902833c8102a640795920316f9016,0x4ac8572724212052100ad907a6fc83c06a419d7720c012905e,0x3cc8693f643295321851090c034485d4e242e083216cf990b0,0x4ac8d51a6464885231c47911438488828643c0c321d84e90d4,0x1549030b648117d23f8c891be3cc8de3da46d98d23645c91ac,0x27492f24a4960ef24a83c924e2e492610a48d0652460139217,0x58496b1a64b485d25503692a696494f0524a54f324c010925f,0x16c9a42fa4d00f326044e930063497d4264bd92b25e0f992ee,0x1bc9d11de4e714527305c93924ac9c81a64de08526e82a934a,0x7a4a973d6533923299459948e484a4615650f91128744e93a4,0x484b392465848b52c1c3b95d22ccae823a5609d92afc909530,0x34cd292c26941c93490a199f830ccfb1565b19112d84599674,0x584dcb45a6e528d37190d9b3c53cd9d10a6bd0d335e4899aea,0x5dd02527280ea054070a19c8030ce3f1a670e161386ce49c2e,0x12d0bed8685f01d427c24a0930950453d6817aad40b921a04c,0x89d16a2b28b49234344f5a1a05dd0c804e863cdf431d02a17e,0x44529b1a292e8834970aca41834520b2b28dd8d146e81ea324,0x5152c815695b9114ad847a55c1a52ad11e9528e14a90e3a538,0x84d31907e97f4294bd6f6a5b6abd2da33696b0714b3509a592,0x61d34653a99f1d94cf492a6587b532b1fa9938a54c7967a634,0x29536f31a9b58ef4da88ea6b27653581d69a80934d3c75a68e,0x2953c91fa9e025b4ef0c6a77608d397b1a9bea5b4df07ea6f0,0x23d3f20d29f888f4fa470a7d071d3e02229ef8ef4f38c6a79a,0x20d4dc1a2a6d883522c68a91418d43a106a1c8ab4fec88a7f4,0x1055d7a72aeb88d573c6fab9c48d5c616aae28d154b4acaa58,0x2f56791beb3897759c0f5acd048d66705aafdc3b57dd02abb0,0x5858cc1a6c6591361fc69b0f621587a0fec2b8c361589cacf4,0x34d96e10acb68ad648442b23a19591c196c7c94f63e0e4b1a0,0xfeccd8c3666889b2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 8192 8192 0x3fffff3cf0f0e38f0e10c00000000003ffeffcff9fb3f467f9e7f18f028f023c3e78787860606000020118000004200400000000000fccfccc1203 0x30c3070004b03ffc000000000000018800000030000000c00081838783878002281c60f9e0f982917e7fcfd4fff01001006c0c 0x1d7dd8d4106c5893b5bb2baa46f4ecf748fe7aba1f3c1b6a9dc4684d7b21e6b479f2cb49a924b36c8955a230422d1415e689e2eac3bf31e1c4851097d90833 [0,0,0,0,0,0x2c15b52961d9d0d00a8261434d1b109427a811,0,0,0,0,0x1e47ce30e20a0a59051450c4c44bd6c924a19a16fee88a1,0x33e9b53f6d57792a0e8a79afcd3c83049d8ae8ce404720a078303c1f8808,0x13084b34f3777a73072945b3903802ad35f91fe91464927a07b4f1015a52808,0x444139823a4b8820,0x138bcf2617a73a9d918a37f810,0x9b11b01e82738cfd18a041810,0x12d7d8b4f4eb747b03893262b020202487100e,0x982ab9cb3c971a8948c3f82ef9e0abacb4094e8222be5fb0961b3810,0,0,0x21619ee00dcc22a5a304bed15e26e833,0,0x4d2b3cc3ae8c54c645e83e60a94a504179e81e,0,0,0,0,0,0,0,0x49a82013c81ea1177d4828,0x78075e24ac470804a2448ecf3079874873b5e638eb0911262882a,0x11a85a34a1638c38539308539682a,0,0,0,0xd54a88823f2ca21e82a,0x25044d97faa24218399cb2a86227d4f51128fe842,0,0,0,0xb42edc8dc30455aeaaca982422014f50f4087882b5362cfded0f773f873,0x156756682fe7a81e50401a0810,0,0,0,0x9b202f67a82972061ca836820,0x1c6ed71969a0fa7a82093cc2ac903072462cac62cc2110f68bf873022,0,0,0,0,0,0,0,0x481cb212040f5821,0,0,0x1979db99c86b887495c07dcad6aa954c8542408ce5178024821,0,0,0x2067ad0033d66355e4082e8d5d043301811,0,0x43973ce24052691e16e4641af22f02fb05615182900d,0,0,0x169dd9d451ab411f326c324902,0x26a06710c0ae6184d6a5322b309293bb72e9ae7ae4c909a68a61d86230e036b811,0x173457f0492bb8bb00e13ce88d9dbfebcca0a40a009f0db6478b0d0163b3809,0x6313309e6b966,0,0x8cead1995168890d9b0,0x2dc19dae7d4ec13ea59034f0545bb828,0,0,0,0x4df8df004968cd74b4433c5b7d971402ab2888858810809b9b360d36842040,0,0,0,0,0,0,0x18cb57f17e491abe8be0bda3015c087f93c6ed49b096233246872320418c9428bc,0x1499d731e36b739eb5a93779ac,0x12f0da236e2be8ba8ba11575c0e50ad0146bbfc9e09d09c24aa4d881523d73291a,0x5fb96585e9328af2116d7003226100512cc115902,0x181159619018a183335abc87f75e09af9da1b7ce33b766482d52ccaae964,0x26cc503b1a506d8b18505226115132d0991912,0x4d58d50d2329b68d48fb2e1b2491cd8009e65134d3081ae965,0,0,0] ![6966164180860420320000,-444394000046659772720000,58333802291466062280000,-218548453480619326540000,32615952666284305620000]),[![0,1,0,0,0],![0,1,0,1,0],![0,1,1,1,0],![0,1,1,1,1],![1,1,0,0,0],![1,1,0,1,0],![1,1,1,1,0],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 256 256 0x3fffffbcfaf0e38f0e38e00000000003ffeffcff9ff3fe67f9e7f98fe3cfc23c3c78787878706400040310000002400801002000000fccf8cd1383 0x10304103000c3dbdfc00000000000400080000003000000040c08383838383881e781c60f9e2f98bf17e7fcffdfdf0010310600c 0x107b7cb5b1f41b133cafa7baf1a0ae246adf33addb6a3f479fcfd9bf66930e192289903ef8af17863b084b52849 [0,0,0,0,0,0x1b3b3a309f8a38b79fd1a00a9851574e84a,0,0,0,0,0x126af22ef48a3ed29e41c4019be099a31431d9230e40cbe18b5014,0x107aed1fa23049644581e7a808,0x13643601e85b9e6c59ca1c61c01499193f7391f7d8c5022aa81e00c46808,0,0x139b5329b470bafb1e9846396414112111b10f105648c5148340381e,0,0,0,0,0,0,0,0x137237019af2adad32988da40c09da399ca1c82d9030c90b30f8af18873108340a81e00a,0,0,0,0,0,0,0,0x159ae326ae8a162c9e41d8989310f50e90d5ac848,0x12f61aae1256dfa240d9e606984f589f25842,0x128226c34a182045a9e640965fd92ffd8f3089d9842,0,0,0,0x103ae328006a38c8a22202107978e71d8b50589f,0x11fa24caa1808985018f37382a,0,0,0x1bdb1330574af1b8adfcbadd69984939010e1,0,0,0,0,0,0,0x11daf238a400f9e63e9dad993dc68735b834,0,0,0,0,0,0,0,0x1f7b7d2f429ae0b0acc2c211c6b900e7862,0,0,0x12f853aec51ad24bacc0e90222835,0,0,0,0,0x12ea02acc299e72593c2191e018c41f872,0,0,0,0,0x13542fe2fcb6afaa3aec6d93e13a3891e678e73d809,0,0,0x133b46479b0,0x137a4021984039640192f0389f016,0,0,0,0x1dd9a28b82a,0,0,0,0,0,0,0x1c5b523441eb2c2e855ae03790235835,0,0x135016b4607b2c44ae0b79b02f91e1a8c423835,0x1d8b2ca0af20eaf01fae016a2216a1600902,0x14bb3a32049b1e3143060998417451964154,0,0x13563488ab4633c32e1b2179a21942f984,0,0,0] ![284346178536641020000,-15753982323702371480000,7414254618307516460000,-6979640288651175040000,-644728514839430280000]),[![0,1,0,0,0],![0,1,0,1,0],![0,1,0,1,1],![1,1,0,1,0],![1,1,0,1,1],![1,3,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t2 : Tile := ⟨(fromBlocks 32 32 0x3fffff3caaf0e38f0e38e0a8c0000003ffeefcff9ff3f447f1e7f18fe3cf423c3c78787878706781078314040004600801000000000eccf8cd1283 0x1030450f0004303dfc000000000004008000000030041004c04083838783878002281c6079e2f982917e2fcfd5fff0100110ec1c 0x6d63f2b13e56fdeb76b47529a204b28a40eb13d789df44c860d15066d82b [0,0,0,0,0,0xb6ce9739e34021c1a7584a,0,0,0,0,0,0,0,0,0x4568e5aeb1e84ce7027287207003308196415614913b8c8d9a325318a484b00c,0x5139c58c5,0,0x495c052048c3f829373c9ad64a441871fe1820eea833,0,0,0x10d71264a771fe1d0489e,0,0x6b6e1dae324224084ed6672831f517a2834,0,0,0,0,0,0,0,0,0x576e56b5244f31240c3cc22490949842,0x8adfa747040939e674ed02616b2ca1ce1c35842,0,0,0,0xa6d1136741903,0xf2df8bc734d8ba382d1210c0ca1661452ca0903101,0,0,0x26d86d0cb132fc2574d1d1131271c2d014170686833,0x1950302738525b082a010,0x26c82937,0,0,0,0,0x28ae129865030261051f30e65834022,0,0,0,0,0,0,0,0x492044835,0,0,0x4d84c24ba0b5c16acc04c2aa4f090e4082b,0,0,0x25e81ade4d6b16822b31326c23817598ae,0,0x735d42ae0,0,0,0x8e611726c3835,0x26a00b1e2e62d42ce0d3511b0d75e4d0f1381160802832,0,0,0,0x105a956d10965c36409b0,0,0,0,0,0x4df276e47b522822d366689088853cdd9b0,0,0,0,0,0,0,0xa6dc695ac5a442e4066984a49e724b1720588c83c62122f02c810e4e80b,0x20ade3d6e161140769a8726c0898,0x97c56bc815ac698413812e6c8d1e310b15c0f5080b,0x13204d791eb8013081c8389f,0x4cb0f63c49cad4e30661072c82902,0,0x1356354348e5a319e1aceb565cc9a2,0,0,0] ![-104613051342547180000,-1643768746895483080000,418291066731885780000,-990221665071762720000,-179229999896893800000]),[![0,1,0,1,0],![0,1,0,1,1],![1,1,0,1,0],![1,1,0,1,1],![1,1,1,1,1],![1,3,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g2 : t2.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t2.rays.all (fun r => decide (costOnRay (colList t2.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t3 : Tile := ⟨(fromBlocks 1024 1024 0x3fffff34a0f0e38f0e00a00000000003ffcffcff9ff3f467f9e7f18f02cf023c3c78787070504000820100000004000c00000000000fcce8cc0203 0x31c70f0100f03ffc000000000008010000000030002000400001838787878000280c63f9e3f882817e7fcfd4fff00003002804 0x64ab68aaec6bd6b18666b9f1eae5c86b3fe3a9a4ee7f2279ee7f27a8909e5ffa780049c7dae64dcc924eea4492b8ca0da27bab87123a0d02f82bb9e0a44f820e7a06200807 [0,0,0,0,0,0x126ed48d10ce8680bb9852661281f811,0x18c2613cc967,0,0,0,0x762a3e0de79b6e9e45de718a09a31451431318ca4943343982a014,0x7d8b70b5abbc0a9e6d16720448c520207993808,0x4dc8d88bf43baef2ede3abaded9e61d2730728b69a314713d04647c3255481e34204002a6b808,0x6809cc0f26144744b820,0x4bab531e874e7387006547f98439655b9890f1056123140894181e,0x405b473627384846690f01e3151b87b00c,0x4dd8d981ba9a1ec016733dd9190c21c41274c80e,0x4c3145ae775e7b8bf9af15264f9a95a133fba4a430547810,0,0,0x1066b9c1fae5b0e7f06495a0d10b941a12c14810,0,0x426b702981aa9097c9ea13e798489cca5647c108bd,0,0,0,0,0,0,0,0x126a5f2858549841090f50e90a108b11e10117828,0x6f2b6c74a8e1d689fb62108d682a,0x424b7e432db062a38224c6655e5882a,0,0,0,0x1a0a858479a203659cc589f,0x154edf8d58c246bae12827268e08606c841c3cc39c22526842,0,0,0x46fe3a97601259c528109290d203866e0d0075fe807,0x56da46e52908599ea54a73a388bd0b3b8e1ec2387312a0d08481e,0x5afad10ae7a87292d,0,0,0,0x114a0d0fd820,0x4d90bc9e6f6e1cd0e83406a0a826820,0,0,0,0,0,0,0,0,0,0,0x47dae21b6b83aaad62d209e0d44a82b,0,0,0x437af4d0abca4fad02cca4691cda9360e40ba0ae47208409811,0,0x12fa3aebb870aea2e67343186b8c437a2786281f,0,0,0x122e0858d811,0x135033832c1f6b90b50ddace236cfe6b86b06783e9921347364b02191807608a1c060819066044b280f,0x4d84d50d20bf8b99c923271c109a214814013e13a51647ad38ca,0,0,0x1252d4893b463366c0189a2,0x49509ca3e306798761f59c61c4,0,0,0,0x1a1adf8df1b4b6828026c2222062042024566880098497a12bb7840,0,0,0,0,0,0,0x1596bd8bcaf2e06b8a15ae0c924d9be92c042479b58bc,0x1416b9842ae4,0x184ed4830b4633c32e2f8a66bdbc7af42e843eb8054ad62f26884e0469c08c413227895821,0,0,0x553b1a0a2c60c58009e07125d844912,0x734b46cc66c0629a2,0,0,0] ![5617427493298223660000,-55670799405891970320000,7196247102911258880000,-27224263933529902840000,-75490733681897220000]),[![0,1,0,0,0],![0,1,0,1,0],![0,1,0,1,1],![0,1,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g3 : t3.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t3.rays.all (fun r => decide (costOnRay (colList t3.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t4 : Tile := ⟨(fromBlocks 128 128 0x3ffffffefefcfbefcf38e0f880000003ffeefcff9ff3f467f5f7f5cfe3cf023e3e7c7e7870606601860310000004400801000000000e8ce8cc1203 0x3041030004301ffc000000000000000000000010000000c00000018382838002280c6079e07880907e6fcfd4fff0100300600c 0x129627e6bb1ad717aacbf13f68e79b84c8e998f6d2cc7e503a461aa899ed0e376132d41a44820 [0,0,0,0,0,0,0x99c0c90ba8c967,0,0,0,0xc8b12cb60816bb4acd8809641540d2822426647cbc65d6828,0x24a847c96790f4ec229642d23e4e3142c398d828,0x4f58f18a183169829e45739438c389c27011cb23f9370c90c79918bbe27f940b44808,0x4769948e8780e,0x49a99d0b0f4609d81c83f2524e46c43cac628112681e00c,0x46c0f13810,0x14362782730acc78a8c3,0x25210e918b4d78d6a4966158bf252c63056c4ca4810,0,0,0x2ee91ba5030e991,0,0x9b816bd2ad15959a4ac1a7e814f34a9ca8d0f6361015c152581e,0,0,0,0,0,0,0,0xafaf3935c646c20a1ea1d21ca117aa12d4c201a828,0x8fb520963c5041ce1127e1304c212c82a,0x635a93db1e2f1af5bb22889648188087083871,0,0,0,0x22ed10057092add47470061323c200082a,0x94add28026cb7470da8883cc38ca42575842,0,0,0x79da21134ba161540d1680a64d80b087f86f868a6899050038,0x2530484e6808d4f33d9ce1d38015e0a1ee8c3bf9873,0x454f32d877,0,0,0,0x44c1a1f820,0x1360135ce72b7c94f3569e48339c1e40c2ec2ccd41a0782a,0,0,0,0,0,0,0,0x30ab78fcf38a902,0,0,0xa0ae6095c07eb789c158c81f,0,0,0x4e57352acc4d2041a6d21e8d410a2811,0,0x25d026b80518ac9e4c91c391782a2782c0fa1809,0,0,0x9a836ae61d5c0b2b406c9b088c4,0x4b50b38f4e6e89ae19e0526c268230363002c11408f780f,0x545a919b0537360340291625004f95c8f678ca015,0,0,0,0x4658f120089ca232c8220a88c0f0c816,0,0,0,0,0,0,0,0,0,0,0x1a55c0274270ba4d84b0148f0d91a1b204862f0244f18809,0x212b29fc6003870,0x9756993c3f23d764685481408bc0b400b,0x4bd27d790dae0106,0x242c78c20b4b325964156,0,0,0,0,0] ![-1409222183455175460000,-6953400913640776480000,1546442067772320700000,-2592209363248002660000,709015676444260000]),[![0,1,0,0,0],![1,1,0,0,0],![1,1,0,1,0],![1,1,0,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g4 : t4.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t4.rays.all (fun r => decide (costOnRay (colList t4.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1,t2,t3,t4]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | h
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact h.elim
def c26 : CaseData := (![1,0,3,2,4],.fixed 1 0 [])
def tree26 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order26 : ∀ x, Spans (orderRays c26.1) x → 0 ≤ signedEval (raw features 0 c26.1) x :=
  covered_order _ _ _ _ _ tree26 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c27 : CaseData := (![1,0,4,2,3],.fixed 1 0 [])
def tree27 : CoverTree := (.use 4)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order27 : ∀ x, Spans (orderRays c27.1) x → 0 ≤ signedEval (raw features 0 c27.1) x :=
  covered_order _ _ _ _ _ tree27 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c36 : CaseData := (![2,0,3,1,4],.fixed 1 0 [])
def tree36 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order36 : ∀ x, Spans (orderRays c36.1) x → 0 ≤ signedEval (raw features 0 c36.1) x :=
  covered_order _ _ _ _ _ tree36 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c37 : CaseData := (![2,0,4,1,3],.fixed 1 0 [])
def tree37 : CoverTree := (.split 0 4 2 1 1 (.use 2) (.use 1))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order37 : ∀ x, Spans (orderRays c37.1) x → 0 ≤ signedEval (raw features 0 c37.1) x :=
  covered_order _ _ _ _ _ tree37 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c38 : CaseData := (![3,0,2,1,4],.fixed 1 0 [])
def tree38 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order38 : ∀ x, Spans (orderRays c38.1) x → 0 ≤ signedEval (raw features 0 c38.1) x :=
  covered_order _ _ _ _ _ tree38 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c39 : CaseData := (![4,0,2,1,3],.fixed 1 0 [])
def tree39 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order39 : ∀ x, Spans (orderRays c39.1) x → 0 ≤ signedEval (raw features 0 c39.1) x :=
  covered_order _ _ _ _ _ tree39 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c40 : CaseData := (![3,0,4,1,2],.fixed 1 0 [])
def tree40 : CoverTree := (.split 0 4 2 1 1 (.use 2) (.use 1))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order40 : ∀ x, Spans (orderRays c40.1) x → 0 ≤ signedEval (raw features 0 c40.1) x :=
  covered_order _ _ _ _ _ tree40 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c41 : CaseData := (![4,0,3,1,2],.fixed 1 0 [])
def tree41 : CoverTree := (.use 3)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order41 : ∀ x, Spans (orderRays c41.1) x → 0 ≤ signedEval (raw features 0 c41.1) x :=
  covered_order _ _ _ _ _ tree41 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c26,c27,c36,c37,c38,c39,c40,c41])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c26,c27,c36,c37,c38,c39,c40,c41] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact order26
  · exact order27
  · exact order36
  · exact order37
  · exact order38
  · exact order39
  · exact order40
  · exact order41
  · exact h.elim
end SharedK0S10

namespace SharedK0S12
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
open PascalColumn
def ref : Rank := ![2,1,0,3,4]
def data : List Entry := literalRecords PortableWeights0.ws 49 20000 33554432 557 [0xc39ce82dce6c12e728167391b739af01dcd7726e6b8027355,0x293a9e1f9d4e1faea655d75300239db091ced42ae75a0373a4,0xf3ac2011d60834eb021775793f3ab0335d572baeaad917554,0x12bacd83dd65402eb280c75930fbac6a35d63038eb14117589,0x53aea021d74d9ceba48975ba2b3adb081d67dd6eb3d4d759c,0x9c3afb041d7bc18ebdb6b75e606baf2dc1d791c8ebbc8975da,0x133b1f599d8b80eec5b82762c003b12551d871e6ec34ce75f8,0x43b3ac39d9d01cecdc0f766d0ebb3561dd99270ecc4cf7640,0x723b50069da3c24ed1d387688673b43391da028cecf96b7676,0xa3b66841db1c08ed8c1376bf75bb5f091daf51aed788976a4,0x293b910e1dc7abaee0cfd77043f3b7f149dbe91aeda05876ce,0xf3c5204de1dc4af0ea0e786e123c2d849e169faee54987728,0x48c1ee3d60f602ef33e1d799e103ccb845e45c3ef1ea1478f3,0x88c23630611a20108909a844448420d1661061e90810908406,0xc3c26257e12f26709753884b27cc25525612a0e10920bc848c,0x8142905861471ad0a2d3f851490c27e2ee13e221099d6d84cc,0xaec2b3322157a610ab8ac8556c8c2aa1a2154a270a88ac8540,0x3cc33632219a8af0ca48c864e2743241e61918f30ae0c8856e,0x243792a61ba8350dd31086e87a436c2421b59190cece98672,0x1ec3990461cc45f0e6110870eb6c38607a1c12ab0df8f486fa,0x4ec3b74ee1d583f0eab888754aa43a63661d127b0e8426873a,0x2e43ce2c61e58130f28c087920643c5be61de92b0ef1068772,0xa6c3ee5d21f504b0fa71c87d22143dd1a61ed92b0f3c0f879d,0x27449426224809d12303789161043fbbae1fba390fccb787e4,0x4e44b517a259883128c68894218c49a3f624c883126079892a,0x54c4dd19e26e1ad132d3f89942344c71be26295b12e4df8970,0x1a44fb0f22778b913b80a89d43e44e6056272d331394ce89c2,0x4845365c22991171484e78a3e31c50f64e28713714344789fa,0x6455abd62ab9231554908a807a453f5ae29d8b314dc188a6d,0xa5c612322307a6118388c8c0474c6001e62fe99117f0108ac7,0x21463f1b631996f18c88d8c5c22c62a1b63148b11894e98c28,0x60465300e32916319447c8c9c65c64d2423228b31910698c82,0x6cc67221233893b1995068cc665c6604ce32f9e9195c908cac,0x83469034e34227b1a0d668cfe57467b00a33d5b719e9828cec,0x4cc6a745e35224d1a88598d3e48469e57e34b1ff1a55648d24,0xe46c747236196f1b08698d6c5846b40ee3588b31ac0ff8d50,0x2bc6f33223738f31b98e98dc64646e123636816f1b306d8d96,0x7ac7a003a3cfaad1e780f8f350ec78d1e637c89d1be08c8dea,0x73c7d45ae3e19e91efc0b8f7d4847be43a3dd2ab1ed8f48f6a,0x4ac80717240308f1fe8708ff080c7e85ba3f394b1f99498fac,0x6b482b20a41515320651090309c48143fe408197203cce9016,0x4e484240a42015b20f4df90780d4833aee41802520bc6f905c,0x7ec8651e643099121806890baaec85c10642d95921506890a4,0x9c90bc724859d7241c6d92065bc90223647f09d21a87990d2,0x8492f9ce4960d524a83c924e2e492610a48d0652460b79218,0x79c94f4ee4a5829252ad192942fc93e27649e0b924e4959270,0x7a49774424b795325b82b92ba17c95c33e4ac1a725508492a6,0x2749bf2324de0af26e85993144849892a64c08cf26009092f0,0x7eca421e651f09d28f44e93a41bc9d115e4e70752730799380,0x4e4a651a252a959294c419498aeca4b1a2525191291c79948c,0x9c4a934425479532a386f94f25dca7735a53590529a90294ce,0x554abf1c255788f2ab45c95424acaa033a54e1972a60ff952e,0x2d4b071665791212bc43b95d22ccae81765699352b44749582,0x4d4d8b10a6bd0d335e4899aea34cd712c26b81c935b0919612,0x4ecdb81c26d39793699499b3c73cd9d11e6ca8e13651009b18,0x74ce1b1fa70b9d3384d4b9c2466ce0e5926e120d3705069b72,0xb0d02e27280ea054070ac9f08344f8344e7b91593dc48c9c38,0x12d0bed5a85f24342d8bba16a07509f092824c25411502a05e,0x34524a07a8c91234344f5a1a05dd0c804e863cdf431cf5a17e,0x4652d215e9688714b3457a5921d52c81a292e8834970aca496,0x60532b3929939814c8d26a644a3531e07e97f4294bd652a5ac,0x60d3584069a81374d3c63a68e52d34644699f1554cf473a658,0x8d397b929bc22f4dd0b1a6e644d36f2c69b58d54da874a6b2,0x18d43a106a1c8af4f388ca79a2953c92329e29d34f107ea780,0x1055d7a46aeb88d573c6fab9c48d5c616aae2883513068a896,0x2f567940ab34139599c16abf70ed5f71beaf09775780f5abb0,0x29587f232c3d8af61e868ae4a565724106b898d15c489cacf4,0x23d8ef17ec6f13b63749db1aa8358d41fac441d362108cb106,0x19591c176c85935642847b2041a590122ec7c9cf63e070b1e0,0x89b25434d92610ac928ad648442b23a]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 0 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 0 ref=data := by decide +kernel
def t0 : Tile := ⟨(fromBlocks 1024 1024 0xffff000f000ffcf0000ff40ce00000ffcf80000fffefe7000ffffffbc007f7ffb0f00000000bc00000000e000000001fd2000001fdfff7300003 0x330000307f0007001cfff0000004270000000001000000000e00000000701fdf5f001efd7fff000c3efefe00002c7fe00000041ed7c 0x4f5b7c8e6d7013b1cb72b8953ad8dc2b5b2fad3c0eb2686a8475e9204fa2eed686fc69d9afe75f919c709e6712c997ab664d6297eb225f131938c7e4d3a78f0e6e36fd1894ff62428c88e82e2187b885d261ed3680f [0,0,0x7798ec79e382758d7,0x1c3e3b9e18d5,0x133acc2f7acb89e92241a381da1b639265d8698617334e55c510298c909a1b20d80382f32a0659280f,0,0,0,0,0,0,0,0,0,0,0,0x104ec59d9a7e1e50e27619d99d2b2548578f10b8053,0,0,0x15febb89c01c9c68e66749599613b37e468698ef20223d3580e,0x571b3323a6586f8ef5c638c368d4,0x430a740b66584b8ed85e385258379f208a03818,0,0,0x19ee09a13824,0x528b5c1e6b4d1c9d702a65d3697c178f2a2344682f,0x4d7815ad32cea30a1978a84ebe8b86b995fd26469c97e17a08b,0,0,0,0x1cc2cc191a385c26184cc188d4f563241d8b4836,0,0,0,0,0,0,0,0,0,0,0,0,0x1bf6b84e6a7421c23a6585db2b956128422215b783760a08930818012,0x10ee09895824,0x1856db2eab5a382bced0af1286720659959be25c0c88551e09920824,0x40bac8e26a005ca7e08e3502d89535a23de982e,0x141eb2ca602ba38,0,0,0,0,0,0,0,0,0,0,0x151e358548d4,0x1272d743fad2cb6651519922ca210200b587a,0x1672bca7193820e219b4884,0x11babd88ead62d4376a328d8e2006240221ca82f,0x11babc901ae00629d4398ec,0,0,0,0,0,0,0,0,0,0,0x13683563b6ccf10b1648ab8c75a807229f8b8a74174162d4a54b1f91a116,0x134e44abcc9d9c1a7421ef3a74b5d9c8106358d28d463e25c33824,0x1742de0dd8dd213b5834c536c98c9326b1a31829ea20a0853a7422a2280c2748740509c6,0,0,0x4db9e9b6c25ad68c792eaf127a2782222201ce75005885,0x137ec26df0efac92368ce7500a99118e36c3641488d,0,0,0,0x1e42bdaabad808675c4d8df9340a23a83996f886078,0x59fb3216e4e0158eef5a3a9fc8e80e406a2381f88d,0,0,0,0x4dc8dc0da8d50dab169febb89b889889049a1a80a3a4208d4,0,0x4dea2eb781f6d69ebb58faec70d8b1a,0x6b1b2629a28ad5ea208b00e9d441e618608d4,0x19b6a31489d4] ![526342893114492380000,-16156873954575613800000,-62983414682357251680000,4706514140757911500000,-2230592558061381280000]),[![0,0,1,0,0],![0,1,1,0,0],![0,1,1,1,0],![0,1,1,1,1],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g0 : t0.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t0.rays.all (fun r => decide (costOnRay (colList t0.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def t1 : Tile := ⟨(fromBlocks 8192 8192 0xfffe400f000ffcf0000ff00eec0000ffcc80000fffffff000fffffffe007f7fff0f800000003e40000000f380000001fc7000001fdffe7100003 0x1100730000107f0007003cfff00000142f0000000043000000010600000000301fdf1f001efc7dff000f3efefe00000e7fe00000001ed7c 0xa0bae039d962f659af4d6e564cf0ea489874ffadf9d7979ce3aa0665c02f32ae91993c164c2e96a5e22d92ebe9895584a4a3037a4da0b1233c00898c51c4743662354c110c6c28834fc440fb560e31a705e8f580f [0,0,0x205baf0016ce4bd0a3b07251aa12c4bf836,0x1c39c773c1e354033130003838,0x28a5b192805778c2265c5cc58c51046cec11921349f280f,0,0,0,0,0,0,0,0,0,0,0,0x1a85591125ebd46654fc36e22c0a63e180e,0,0,0x2b53aee2266bb4e73dc265854acc52722141ca17093480e,0x23f79940b34aa15aa51c05b1a83e3899,0x62495c21e3a7421c0994cb0992ece38556706f67e822,0,0,0xeaeadb09a76b4787af3e0657893c5e5e72022510a22b824,0xb0eea48a112c13a807b99562acc9ce0a5f1c1111a497881,0x135e28616a4ea6dce6545e8b492f0c3e88102a,0,0,0,0x47716321d099746ecab837635313d19238d836,0,0,0,0,0,0,0,0,0,0,0,0,0x45d75e471fae1b36d4113b161e9d20812ed7219561287d2476cafa3848ad10a980822018012,0x2643824,0x2396af12d1d11071e72002910a04cdaf824,0x22f3b223c1d3f147e758eb711e72b82e,0x2596531e9da88133c6b95e235441d106799836,0,0,0,0,0,0,0,0,0,0,0x547d1ac2a38d4,0x128b4c90c8075a610228bc91091f6882,0x2b08af24ce49c1a923b81bd10cd41884076,0x31cbaf6286d7a071449621811510a50d883,0x47795e47baae006bd3a845e3b03191c0023836,0,0,0,0,0,0,0,0,0,0,0x9b91b50c4ac58e595dd084a7e4b353a1aa69c01c338cfa6918,0x9a71a636469d0878ce339049b9c67df4bb4d5e358a7f06e9de824,0x9bc1bb1ba1b86c90a776353a0b184c8d411140e90e81e36718bf7308034884,0,0,0x26dc544b6c6855ad1b16bcc9eb4b74444409599d4,0x6fa17006fc6b9480b1c2905cf5460bf31f25f005110652e881,0,0,0,0x99938cebd8b63e4126c11024b88607802d,0x13304ffca3039a3b823911a14d886,0,0,0,0x26ac800b2243ed77148ab201854e9955a709444e73a4a5d039d1a8125839,0,0x137a7105ad1ac2dfac73587634112885,0x264d91db2429a28a0b0d4411611506e67504d91a8041885,0x98f5182a308b916b3a803c884] ![-6057486366471068200000,-120642015139273241780000,-503819471012074084180000,29920158619315447680000,-7232952758404388640000]),[![0,0,1,0,0],![0,1,1,0,0],![0,1,1,1,0],![1,1,1,0,0],![1,1,1,1,0],![1,1,1,1,1]]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem g1 : t1.Good data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have passed : t1.rays.all (fun r => decide (costOnRay (colList t1.w data) r ≤ 0))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp passed r hr)
def tiles : List Tile := [t0,t1]
private theorem goodTiles : ∀ t ∈ tiles, t.Good data := by
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff] at ht
  rcases ht with rfl | rfl | h
  · exact g0
  · exact g1
  · exact h.elim
def c54 : CaseData := (![2,1,0,3,4],.fixed 1 0 [])
def tree54 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order54 : ∀ x, Spans (orderRays c54.1) x → 0 ≤ signedEval (raw features 0 c54.1) x :=
  covered_order _ _ _ _ _ tree54 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c56 : CaseData := (![3,1,0,2,4],.fixed 1 0 [])
def tree56 : CoverTree := (.use 1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order56 : ∀ x, Spans (orderRays c56.1) x → 0 ≤ signedEval (raw features 0 c56.1) x :=
  covered_order _ _ _ _ _ tree56 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def c57 : CaseData := (![4,1,0,2,3],.fixed 1 0 [])
def tree57 : CoverTree := (.use 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem order57 : ∀ x, Spans (orderRays c57.1) x → 0 ≤ signedEval (raw features 0 c57.1) x :=
  covered_order _ _ _ _ _ tree57 aligned table_eq goodTiles (by decide +kernel) (by decide +kernel)
def group : Group := (ref,[c54,c56,c57])
theorem good : GoodGroup features 0 group := by
  intro c hc
  change c ∈ ([c54,c56,c57] : List CaseData) at hc
  simp only [List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h
  · exact order54
  · exact order56
  · exact order57
  · exact h.elim
end SharedK0S12

namespace PascalMirror
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem coefficient0 : CoefficientLaw (energy features) (flow features) 0 := by
  let gs : List Group := [SharedK0S0.group,SharedK0S1.group,SharedK0S2.group,SharedK0S3.group,SharedK0S4.group,SharedK0S5.group,SharedK0S6.group,SharedK0S8.group,SharedK0S10.group,SharedK0S12.group]
  apply byMirror 0 gs (by decide +kernel)
  intro g hg
  simp only [gs,List.mem_cons,List.mem_nil_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact SharedK0S0.good
  · exact SharedK0S1.good
  · exact SharedK0S2.good
  · exact SharedK0S3.good
  · exact SharedK0S4.good
  · exact SharedK0S5.good
  · exact SharedK0S6.good
  · exact SharedK0S8.good
  · exact SharedK0S10.good
  · exact SharedK0S12.good
  · exact h.elim
end PascalMirror

namespace PortableWeights1
def ws : ℕ := 0x482899fa2803f581bc542c39c419c712036b3a2a054631ff387961430dcb366d802deb4135eda25e75f3d74025b716628c02437a8fbcc0234f6489860219d53847141dd9936e4781ce6e3b05541ce20ce38901be9a50d89a19a10562b6c1970bc87cec18d63d54bb01816cf724d61814640be74159afd4ce5812b5af3e08c125f6de3fee125306b7c881252f67625012372a138401230e8b35cc11f815d412c11e4b285a701186146534c1139f47e60c1124bd36508110fc731f0810ff7a4926010fc8c3dc8610e8a3f395410cc4362e0610cae90edda10bec7f3a4410b4af90dc01068ea59ba01003dcc99b00ef975527440ef709ec0e20ef0cdb9dc00eeae8d0d4c0e488921fa40dfccd115500d7d8b879100d7320093b00d0bfb372380cffc6d7d2a0cdf09ee7da0c74b94a6300c71600a84c0c6bf39ff400c6b1eaa5d80c2f660b1e20c25b0564ae0c17d93bed40be2b0927280ba542ff34c0b34f57cada0b2e90df3740b25f6c43680b1aec323340b11065c6500b10bdac4dc0afd5a5de200afcfe675300ae474c7fda0acef3ed0f60aacf00bf320a9c08440700a7e2e37c480a78b2895c60a475e463c40a1419a4ac009acb6a764009797e780d4094c96658b8094917b088609463ab7686093807bcb2009359c564be092be6a178a09297b3b12809292e8fbbc09041ec064408d06fbbec808ca2e5bc5408b76a3b4f808a0492c2b808921974968085cf5c55c208589e0b57c08525cab308080ba8718c40803e1f879a07d76aeef5807c0afbbf0607be02deb9007b8967428407b7c17e91c07b1801e6a807acfd9961a077866dcee00758986df280744729137c07244490fd2071eae6260006ed406b4e006cafdc57d606c146afce406b7306808806b4363f00c068f3a768a4066e451f114066c7fc28a0064eaa30a9c06478a181a8063a5ca53180628c61f61c0626af6e606061d55ed89a06190217ec8061432496280610ac6ce380609b14085a0607fcdecbc060246e5d5e05f50b07ff805e5dbe08f805d85cfd65805d2a17f9a605cc0b6926805b15d68240059e125d7ac059bb51a4580592fb621b40592e11a7f20580feb4794057e7f33a98057954e31c0056953686f00560bc78e04055a7b18b90054e0422038053f171be24053b5b4b760052a561255405113af1ada05019294c9004f76c25b1604d9c9f2db204d8b98b75804d65b53b2004d27fa46e004c6214c41804c136e471a04c0b4e1b0c04b99e8bf3004b97701ac804b1de14c8404afabb5a8604949747dde0490a61d5c0048857767ec0487aa78e3c047d670ad18046792d3430045c9dca3b80458abdc47c0450249615c044541e24a0044532405540407f76c5ac03ff8c8ac9403f8ad0188003f6e13b38203c4d748de003ad629642e03a398b9ef00386ab86998037ff3daf4803775e26c580376a035a70037108db488036869a61ec0360a357e720356be29208033d0ba5630033cc7a252003363fe1450033101d46e0032e78b15cc03278af58480323c50c0d4031c453a8c803120beb450030c810bf640308ccdbcac0308563671c0305ead00ba02fb9f811ac02f9c9b4d2402e6e69e6dc02d5d7dbb4202ca145980402b4a9b437802ad27262ac02aae5d660c02a1479a66e0297d15bfde0294a1144d0028fb3bfb74028c7254530028a1c95cac0280c94a648027c146f790026ff35746c025d2cfb380025cbb80d64024fbb30224024b232e8900248530eae0023fdd739100233c969a18022c3c3c4ee0227f2238820226a3c0cc0022299202aa021a1c7ee280217d564c580210a8a291802009f5f1d001f7cd1571401e0003e08e01d3df22cf801d3cfd797401cc285526401b8cf8df7001ab5f1490401ab12fb426019e85d2b18018be6a99b201873d8d7ac0183199ccc8017dc048798016a505a254016851b24940156f0af5180154c70c5d401533b8f838014c972a628014630919480140ab25678013e0a37bc80133fdcbc7401312b67b780128fca7bd8012040fd0dc0119e4b4d0c0110a44085001100cd729e010beab262c00ff86c1d0800fd9ee24e200fc595c0b200f9b74ea2800f02b9bd3800e9e7ebcba00e7ad81f3800debd813a800dc67c6fb800db021472000da11870bc00c5255c28000be2d002e400ad5f4d14800aa809519800a71deced400a45c1b92000a158817e000a0dc8cc6000a05592b3c00881dee1a80088039166400870cb662c0076098b22c006d58d8aa0006d08c385e006974a9dc80060095bb40005c1d2b9f0005732deb680055404a8cc0054c3a0bc000506ba5548004c94e0c20003a32067e00037201ad300032fa9275c0026ceb812400257cd7598002441df2a00020c940960001d4f87a700018423672c001399160c40012c42075c000e8c819f8000c82c04e8000c211b396000b45baf8000071655bdc000641602740004d6cccc400026b666620000d4f5968003048dae8100d1aa360d9018e989381d01f7239babb028e493780102f50dfff01048c6cab26d06a54963701072179ae00f078a04b62ad07d58a0930108387e28a01087fe8041810c7fa8aa3010cb45ac88010d90e9f2d010dcfa097e010e0d9dbbe010ea37af58810fc80c95b8110a445e7141115d0b2a201123bde38c81134b18a7a0113c54c4ce8114e2982af0118cadc40a011b21d3e5a011edcab9f2811f3728c7a012177defad3b2c9ccbbd5812ddaa3bd2812f4a865d62d312dee4b0813b625f99501434f84b830143a27f13f0147da78350815939977ab018744fe27e01
end PortableWeights1

namespace PortableK1S0
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![4,3,2,1,0]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 583 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x5c3a9e4b5d4cab2ea406375180239db08dced42ce75a0373a4,0xebac2011d60836eb02dc757a0c3abcb55d58254eaa9467542,0x123acd83dd65402eb280c75930f3ac6c75d6303eeb14117589,0x4fbaed459d75010eba70675c22d3adb085d67e58eb3cac759c,0x403b0d18dd7fab2ebec1075ef063af6d85d7981aebca0775e4,0x293b2e379d9004aec7d52762e033b16c81d8b000ec48ec761c,0x79bb40561d9d810eceb417674073b3703dd9b438ecd5457664,0x693b5f08ddaf5bced788e76a4a33b4c06dda3c24ed1d637686,0x473b7d251db8118eda13476ce0abb66841db1c08ed8c1376bf,0x11bc2d849e16892ee852d773a60bb9436ddc7a0cee31467706,0x10bccb845e45c3cf1ea1578f30ebc5204de1dc48f0ea0e786e,0x4cc1ee39a0ee19f07109183765ec1a421a0c9030f33e1c799e,0x4bc25421a12307f08d88f846827422415a11112308545d8418,0x4e427c28e133a8b0988b784bc6a425d51a12c8fd09610484aa,0x9542aa1861549a90a94fd85203e428e33214594d0a08cd84fc,0x3a431b22a18b89d0b607685883f42bb1d215c2b30acd22855e,0x16435018a19d9df0ce4d4866a4bc32c28219494f0c9c4b8648,0x243792de1ba8370dd2cf86e882436c2461b585f0d652c86aa,0x8bc3a64021d122b0e841f873a9dc3990461cc4590e601d8704,0x4c3ca19e1e48e90f180c878b51c3bd30e1dc83d0eaa2c8754,0x1243e98be1f488b0f74a787b64bc3d703e1e74bf0f38ae8796,0x82441733e2068430fef1287f66e43f74ee1f998f0fc8ac87dc,0x424494306248077122c44891020447f0fe23e8ad11b43688d6,0x3744b51aa25999912c05f893c5bc49d0de24d20d126497892a,0x96c4e112e26e0c3136448898e57c4c521e26090f12e4558970,0x4344fd10a2778e713b84489d68b44ea17e27302d13968289ca,0xcc53681629912314b8358a421b451f19a287ad314382e8a1a,0x7345670422b1d99156c0c8ab54cc55529a2a92c314ec5d8a6e,0x77c6001d22fe94717d0c38be04345b12f62cf9231620cf8afe,0x2e46251ea31090318505d8c1e5bc60e2463031f118148a8c04,0x2ec64429e32088b18fc2a8c6680463247231709f18a89d8c52,0x51c65f1d232b0cf194c038ca457465124e3271231934f58c8a,0xa9467f32e33d80519eae18cf49046764ca33905519c4c38cc6,0x7c46b01763541511a9cf68d4853c6a228e34f8531a112f8d06,0x80c6cc1ee3659791b1d3d8d861646c218a35b1df1ad0418d62,0x7ac6f033e377a6b1b9c918dcc77c6e318a37098f1b50948da0,0xe478d33e3b697b1d108a8e0a3a470112e37c14f1bd4a08de6,0x48c7be5063dd1991e8ce68f4007479f03e3cd50f1e68b58f1c,0x1b47e85923f39451f983f8fac2047d433e3e38511f0c0b8f7d,0xacc81431240812f203d63901630c80a2de4038bf2018bd8ff0,0x2ac83c33241a03720cefd906009482f1ba4170fd2070749032,0xa3485c11242da0921609790ae43c8452be421139210087907a,0x3b488813a43c0ad21d86190da25c86a4b64329bf2184d490c0,0x80490225247f18f23e89191d08248e733e46f96f23783f9114,0x2fc91e19e48d07124602c921809c90bcee4859a5241c7b9206,0xac94aa2a49e0e924e010925f25c92f11a4960db24a842924e,0x39c9800aa4aea0125708c92b064495426e4a99ff253d139296,0x53c9bc1164dd0552694de934016499c1764c516f2624919302,0x1fca1d1664ef09727683b93a233c9ce1be4e60bf2724979380,0x6a4a4737e52325b29084b947a30ca3a15a51889d28bc76943e,0x664a7321e535139299caf94ca4bca504125278892931469496,0x834a9c25e54c1892a5d5995263a4a8e1fa5458dd29e4fd94ee,0x204ad30fe5688c92b0436957e2bcaaf17e55096f2a8061953a,0x2bcb6321a5a88bb2ce89196624ccb191825838832ba45d95c0,0x22cd7a23a6ba8c535c4629a526acd242066900ed34105699f6,0x77cdc129e6dc0ad3698409b3a1fcd952f66ca09d3630869b16,0x274e372f67169153870639c2e61ce133be704987372c529b8c,0x3e502e2d68131394094afa03a7ed0141fa7c60c33e0c7e9dc2,0x3750c73f685f84942facda16c07509f08e824c254114e6a05e,0x22525c1fa8e18c346e81da3244cd0d12728681cd432013a18f,0x2cd2d10ea96687d4b2057a56e1fd2b621a9570f14ab461a4ca,0x45532212698f0b34c641ea5fd0ad2f5aae96d9614b58a7a5a4,0x2c534f11e9a390d4d1865a67c2bd33d1ca9961ab4c9caba646,0x31d37830e9ba1774dcc8ea6de3ad36a0f69ac8f14d6057a6a0,0x2cd3ce1269e49154f150aa7886ad3c02ee9dd8234e5e8aa6fa,0x2254dc186a6986f50e844a86232d3e92f69f41134f8086a7be,0xe55f73f6af0043575eafabae2455cf266ae70dd571860ab8a,0x30d70a2beb410d559e46eace2735670272b34133599c17abf7,0x2cd87a21ac3489d61a0bdb0c01fd85f186bda8fd5eb044ae26,0x53d8d530ec6a0c763408ab19653d88d3bec42115620c49b0fe,0x1c591c15ec8587f642886b2041b59010d6c7c88163c067b1bc,0x102ccd8ad664862b2ec475972116cb688b64945ab242]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c119 : CaseData := (![4,3,2,1,0],(.fixed 1 3034295564281113982092716690976521328098024292499629899785025789046706521878869828227921929061524297298334364131009215043502030619979103170701727154 [(39,0)]))
def cases : List CaseData := [c119]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S0

namespace PortableK1S1
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,4,3,2,1]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 548 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x5c3a9e4b5d4cab2ea406375180239db08dced42ce75a0373a4,0xebac2011d60836eb02dc757a0c3abcb55d58254eaa9467542,0x123acd83dd65402eb280c75930f3ac6c75d6303eeb14117589,0x4fbaed459d75010eba70675c22d3adb085d67e58eb3cac759c,0x403b0d18dd7fab2ebec1075ef063af6d85d7981aebca0775e4,0x293b2e379d9004aec7d52762e033b16c81d8b000ec48ec761c,0x79bb40561d9d810eceb417674073b3703dd9b438ecd5457664,0x693b5f08ddaf5bced788e76a4a33b4c06dda3c24ed1d637686,0x473b7d251db8118eda13476ce0abb66841db1c08ed8c1376bf,0x11bc2d849e16892ee852d773a60bb9436ddc7a0cee31467706,0x10bccb845e45c3cf1ea1578f30ebc5204de1dc48f0ea0e786e,0x25c1b21860d78ad06984e83483b41940fe0c9030f33e1c799e,0x57c1da25e0e2a090710448382a341c03520de1bf06ed2d836e,0xacc2081d21018fd08006e83dc7ec1ec3320f410f077c9c83b8,0x1b42342f61120bf0858b7842a30c21241a10892f0834c48418,0x67c2af2d61471cd09f09184bc67c25510212407f0918a2846c,0x8043502521a618f0d2091866c82433533e19696f0cb0bd85b0,0xdc374b521b61df0da06286cc16435a4ee1ac9a50d547b86a2,0x8a43990461cc43b0e08a386fa53c37a0121bc9ed0de09786ea,0x643c58aa1d583d0eab0087544643a632a1d11370e84c9873a,0x82c3ee0921f4cbb0f60b787ae48c3cf03e1e74e70f38098794,0x51c4281d220f9df10708a88346a44172062040430fee2f87e6,0x60c4900ee24588912204088fe1fc47d15a23686d11acc38858,0x3744b51aa2598bf1278b7893a1bc49a41a24c92f1254848928,0xb2c4e112e26e0c31364a689942444c72be2629f51304558970,0x4344fd10a2778e713b84489d60544ea17e27302d13968289ca,0xcc53685229912314b8358a421b451f19a287ad314382e8a1a,0x66456c39a2b3821158e878ac606455aa662aa85114ec5d8a6e,0x72c60f2de3071231819188c0a4345b12f62cf9231620cf8afe,0x2a463f0c6319a0118c8e38c5c6bc62a5323149e91895248c42,0x78465f2a632b11b194c038ca47cc6511fe3271b11914f28c82,0xa646833aa33fa4b19ec028cf586c67a52e33b19519c9118cc6,0x1846cc49a3638691b0c9a8d628c46b03963541811a9c2d8d08,0x54c7011a237c1e51bd4eb8de66c46f047a373a671b8c858dc2,0x95477248a3b6ab31da4748ec83f47611da3ac09d1d10c68e0a,0x7c79ab663cd1991e447c8f1c0e478d3f63c61a91ddc618ee6,0x5c7beade3df2bd1ee8a38f6a6647a32723d001d1e7ccd8f3c,0xb247e70fe3f310d1f58978f908247c71fa3e22891f0cd48f7e,0x9482f2664170bb204162901648c80715a3fd09d1fe08f8fd0,0x43488a2f643c1232184cf90b043c84539a4200ab20f01b9067,0x3dc90340248112923f8c791f448c8e841247399f237cb791bc,0x21492717e48f0cf246838923016490c04e485e77242cd2920e,0x89c94b0564a551524f074927008492f92e49788d24b06d9254,0x48c9811ce4c005525750092b84649583224aa137254cff929e,0x4bc9c029e4de08b26e82a934a6f49a00b24ce0bb2628b79312,0x3b4a1f0fe50e8b327784b93b41dc9d119e4e70df27305f9392,0xa34a4b3525239bf29192d948425ca3d18651d0ad28c44e945e,0x7eca7733253990f29a89c94ce57ca6525e528209293c449498,0x30ca9d41a54e12f2a60c4952eacca931d25470fd2a2c6e94f2,0x2ecae010256987f2b446495821b4abf15e5578bf2a84b79540,0x1fccfb15e5b190d2d445d967448cb3126658c8c12c1c4195d2,0x53cd293be690115347c499a362ccd1621a68289d3410bd99f8,0x1b4d9d15a6ca8ed3630679af453cd7130e6b80c735b08a9ace,0x584e0e2067049033704d59b7a314db815e6d387f3698869b3c,0x73501c27280a133404c619e543f4f211127440c339fc769c6e,0x3e50b639a85a81d427c23a0930950453368171fb40946ea03a,0x30d1611fa8ac1fb434013a18f57d0c727285f84942fab5a17c,0x35d2cd25a9641a74adc3fa56c4352ae14e9568fd480c1da324,0x4553221a698f1b54c641ea5fd0ad2f5bfa96d94f4b48daa5a2,0x48535914e9ac1a74d4043a69e2853471de99f1654cb0fea646,0x5553e02e69e223f4f0085a77608d397a169b99a14dbc54a6d4,0x4cd5ce1baae30c1571444a9b830d4d30dea1d08950c477a7d2,0x4e5668266b3382f57ee1cabee7ed5e0086aebd5f575c48ab9e,0x30d7b51fabd60895c4c61ae1457d6821aab3c8dd59c4e6ace0,0x77d88422ac4189361fc59b0f443586913ac3417b61803fb0be,0x1ad8f9102c780cf6378a7b1aa61d8d418ec68115632ca7b11a,0x22d96d116c928b5648438b2382bd90b0fec8510d640836b202,0x20599b15acc90c565d88eb2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c23 : CaseData := (![0,4,3,2,1],(.fixed 1 93035173713272967121110362312638732718342940900940153069588321569808316951541657900944474185143248613370846747506354459377533458018374946 [(7,0),(340,0)]))
def c101 : CaseData := (![1,4,3,2,0],(.fixed 1 89764377272585171526916273146054228936174364996148292115058635517174974574718402421321389118358855138100542091724764595421213515611280674 [(144,0)]))
def c115 : CaseData := (![2,4,3,1,0],(.fixed 1 89763667467789298279223748635317168927938102248227453341976031106558685627765089703634644339431632832727898160864900046683557720654517682 [(56,0),(159,0)]))
def c118 : CaseData := (![3,4,2,1,0],(.fixed 1 88303945230923151781698436862235900935151194381779133771352951075948564896297923949601927172197576929475493582962977439855220834357908898 [(54,0)]))
def cases : List CaseData := [c23,c101,c115,c118]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S1

namespace PortableK1S2
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,4,3,2]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 560 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x79ba9c419d4ca8cea408e75140239db08dced42ce75a0373a4,0x23ac106dd605a4eaf41875796f3abc149d5728aeaa9597542,0x7baca805d65018eb261e758d463ac6325d62822eb121d7584,0x53aea021d74ec4eba50675c22d3adb085d67d66eb3824759b,0x31baff565d7d820ebde0c75ed143af3035d79444ebc89f75da,0x6abb2c099d8f9d4ec5c06762da9bb16001d891c6ec3939761a,0x5c3b3e511d9d810eceb417674073b3703dd9b438ecd52a7664,0x693b5f08ddaf5bced786376a0acbb4c06dda3c24ed1d657686,0x473b7d251db8118eda13476ce0abb66841db1c08ed8c1376bf,0x11bc2d849e16892ee852d773a60bb9436ddc7a0cee31467706,0x10bccb845e45c3cf1ea1578f30ebc5204de1dc48f0ea0e786e,0x4cc1ee39a0ee19f07109183765ec1a421a0c9030f33e1c799e,0x48c2ae39a14816b09f8cf84ba43424634e11a12308545d8418,0x50432929e1938970c907486364543172f617410d0b58cf856e,0x61c3680be1aca590d542c86a031433b3be19c9a90cd4978658,0xec3823521be9150de80486f277c3781d21ba8370dd2a386d8,0x61c3b907a1d54590ea937874c18c3a106a1ce8230e62818718,0x7c3ce97e1e715d0f2c09879433c3c91d21e30190f16a3877a,0x10c3fb8be1fda590fdc2c87e41243e99161ee94f0f6c9787ae,0x1b446b18a2171df10b0d488504bc41f3da20e14f1068a3882e,0x4bc49521224a18312403b891622448810223f87f11f45688da,0x2ac4b81ba25a8d512cccc89602fc49e2de24e86f1269068932,0x4144e54b627089713706189b22444c72be26290f1304878972,0xb4c50e10e28688513bc7389dc2244eb45a2750bf13981689cb,0xcc536b7e29b00f14c84b8a5a30c52a16e2908a7147c7d8a1e,0x4e45572be2aa94d1548978a8082453f11229e2cd14ecd48a6e,0x3f457b1ba2b49fb159c108ac76645633322ad819156a878ab4,0x2fc5912de2c80c31635068b184bc5883122c3ab3160c748afc,0x5bc5fd33e2fe20917d0918be62045c30fe2e08ad16c4368b5e,0x97c6293b6312a8518842c8c402ec60f2de3071231818738c0a,0x39c64e24632696f19145d8c881546334023191d918b9098c54,0x93c67652633906319c4918cc082465f33e32b96f1958038ca4,0x82469f33e34a85b1a11608d06a5467f55233d80519eb4e8cf4,0x6746cb096363aab1b0c2c8d8420c6b11ce3580bb1aa04a8d4e,0x5bc6f033e377a091b9c918dcc1546d54c236a1a31b41328d98,0x1fc7461da3a209d1cd0568e642ec7022de3809231be4738df0,0x51c7775163b916f1db8d48edaa347691fa3b42091d94978ec8,0x3e479e3323cd81f1e6a878f345347923363c70391e349c8f18,0x9147bf02e3df6b51ee8618f726a47b53323d19fb1e800e8f3e,0x29c7e85923f38ad1f983f8fac3ec7d41fa3e58e91f21588f86,0x3a481956640a189204097901eb1c80b18640516f201c5f900c,0x43c83d15641e19920d01b90677ec83004a4178dd20b87e9038,0x6a486051a42e089216d0490b04bc85721e42295f21089c9080,0x1fc88a1da44409d21e05690ec30c86d12e43525b2194df90c2,0x51c8e71d246f0cf236cae91b22fc8d625e46694f232445918e,0x2fc91e19e48d071246013921715490337a47f05923e8c391d6,0xac94aa2a49e0e924e010925f25c92f11a4960db24a842924e,0x50497b25e4bc1a925bcef92d63149690b64aa273253c319296,0x22c9ba0aa4d29bd26802c933845498d1d24c48972600a792fa,0x2cc9de12e4ed077274467939c37c9cc17e4e492f2700a79378,0x48ca9833e5479cd29dc9994ca2eca4724651f0af287c86941a,0x2ecb3a2465989332c6460960e20cae91765701212b04d3955e,0x314d7118a6949ab3490819a403b4d0415a67d8af2d8c8696a2,0x6ace17206709903372cb09b8c2b4da61f66ce88b35e88e9aea,0x3e502e2d68131394094afa03a7ed0141da7240ad38fc629c38,0x3750c73f685f84942facda16c07509f08e824c254114e6a05e,0x3f51c31868dd03b46487ea2d24cd0d12728681cd432013a18f,0x1fd2a52f695209d4a7086a53630d26511292e0fd485061a416,0x53d2d23ee9688754b34b1a5902bd2b70fe95b10d4ab836a55a,0x71532322a9910934c78fba6320f52fe85697adc54b6c52a5ac,0x69d35010e9a78a74d1c86a68c1fd33e34e99e9314cb063a64e,0x6ed37d18e9bc2434dd0dda6e624d36f20e9b51214d6453a6b0,0x4353df20e9e70934f24dda78a90d3c418e9e01bb4eec11a72f,0x22543115e9fd87f4fe886a7e41b53f10fe9f497b4fa04ea7c0,0x3055c5186a968fd549044a9b830d4d3112a458c3520837a874,0xbd5fb872afb9fb578021abaf57d5d7122ae793357386eab8c,0x20585715ac2715f5a086aacf237567139ab3813959a099acce,0x2dd8f91f6c781036350d5b1a03158cb18ac4191d61fc45b0f4,0x20599b15acc90c565d88eb2e422d96d116c928b5648438b238]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c29 : CaseData := (![1,0,4,3,2],(.fixed 1 190536410541744822059650036302359536295928203341338643107346013350560896908595698057321350163457252251309070304108912832413925801984636468698 [(5,0),(390,0)]))
def c43 : CaseData := (![2,0,4,3,1],(.split 1 4 2 1 1 (.fixed 1 190536410541744822049321036790011901937304526653326595610027190179244002857273060618604554708038849318274321803999759972991790097490653462010 [(212,0),(390,0)]) (.split 1 3 1 1 1 (.fixed 1 190536410541733991308330899075743612584525682689741143694535902182256329442610325633311203527349426124896275216243956361651471110375404977658 [(32,0)]) (.fixed 1 190536410541733988622627077426728346064685040814499605225097756491277419109069671417946589061677667406352161074488045869784018883161049907162 []))))
def c46 : CaseData := (![3,0,4,2,1],(.split 1 4 2 1 1 (.split 0 4 2 1 1 (.fixed 1 190536410363600794196650777189582209594371932193008902067976855921419076786365854576323307577371793886648845075013813602210853120208488116626 []) (.fixed 1 190536410541728319442708310467925286421586301959988480169209394377516166770845563037998607432263104955301765885902567129666630004623778233850 [(293,0),(410,0)])) (.split 1 3 1 1 1 (.fixed 1 190536410541728404057954271792634452783507270558089876921723379663194803334960690612220716781400084777592443843269188245874646993833479355898 [(293,0)]) (.split 1 2 1 1 1 (.fixed 1 190536410541684995115309696087752531568162219472295847297511100497313655580054654882156001270244448469045654828018497142556725076022763961850 []) (.fixed 1 190536410541511703094162995353441945365757600883541474093014662381378717060037581380024509970129959365855248226512164156170760135851087085530 [(239,0)])))))
def c47 : CaseData := (![4,0,3,2,1],(.split 1 4 2 1 1 (.split 0 4 2 1 1 (.fixed 1 190536410360828124502519717654479233276613414974488399608662897815493639707018817232804284685589459195919785341640953810221059713597820383618 []) (.fixed 2 190536410541035150697050978083046864500991269957496181769095968307244554376628539046805681180204443414267589955497788590285007483923938131418 [(20,-1)])) (.split 1 3 2 1 1 (.fixed 2 190536410541035150655734980033656327066496563205447991779820675621976978171337989342155319227934984300193264303015583287310556732359978237426 [(3,0),(20,-1)]) (.split 1 2 1 1 1 (.fixed 1 190536410541684995115309676386749433370922613332775797225704197957444020347331320908009298399094724407018055000598735349361998608871306804730 []) (.fixed 1 190536410541690496262972231573593614284093487245340106288952152612873695100595414415513650463860007784835000440590682428102266803366005685722 [])))))
def c103 : CaseData := (![2,1,4,3,0],(.fixed 1 190536410541733819392299067135261859123465735611428896006695768161266255651880340836770514006467007899779931617696524839164935060063829931226 [(110,0)]))
def c106 : CaseData := (![3,1,4,2,0],(.fixed 1 190536410364239550062073874801026575017547413140742387984128526828695873860758667801320733534423606443081944033281022050517211188144613668314 [(209,0),(212,0)]))
def c107 : CaseData := (![4,1,3,2,0],(.fixed 1 190536399007384482943216209967842076767476563865095872615286852405200417613457378743781659401516671549287139655338702417843842175009429435866 [(77,0),(209,0)]))
def c116 : CaseData := (![3,2,4,1,0],(.fixed 1 183811640934053171450930958853312348116137750176438969793456288665830645085826643564584008908252244571152325883355621119564477501688572032402 [(48,0)]))
def c117 : CaseData := (![4,2,3,1,0],(.fixed 1 183811640579151450603466656827275332545818661635125394464128761586864827635496595611517193588186549645314852603169185914992698979204354291090 [(205,0),(331,0)]))
def cases : List CaseData := [c29,c43,c46,c47,c103,c106,c107,c116,c117]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S2

namespace PortableK1S3
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,1,4,3,2]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 564 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x79ba9c419d4ca8cea408e75140239db08dced42ce75a0373a4,0x23ac106dd605a4eaf41875796f3abc149d5728aeaa9597542,0x7baca805d65018eb261e758d463ac6325d62822eb121d7584,0x53aea021d74ec4eba50675c22d3adb085d67d66eb3824759b,0x31baff565d7d820ebde0c75ed143af3035d79444ebc89f75da,0x6abb2c099d8f9d4ec5c06762da9bb16001d891c6ec3939761a,0x5c3b3e511d9d810eceb417674073b3703dd9b438ecd52a7664,0x693b5f08ddaf5bced786376a0acbb4c06dda3c24ed1d657686,0x473b7d251db8118eda13476ce0abb66841db1c08ed8c1376bf,0x11bc2d849e16892ee852d773a60bb9436ddc7a0cee31467706,0x10bccb845e45c3cf1ea1578f30ebc5204de1dc48f0ea0e786e,0x25c1b21860d78ad06984e83483b41940fe0c9030f33e1c799e,0x57c1da25e0e2a090710448382a341c03520de1bf06ed2d836e,0xacc2081d21018fd08006e83dc7ec1ec3320f410f077c9c83b8,0x2b423614e11a0bf0858b7842a30c21241a10892f0834c48418,0x30c2634aa13124509755984b23a42541fa1288fb09203f848c,0x51c2a527214819b0a38a685146642811f213f1fb09f0d484ce,0x1fc2d625e15c2090adc7e8568a342b335215796f0ab9458554,0x63c34824619b2090cd4cf865a5bc32c15a17509d0ba07685b0,0x2437906e1ba4590d693b86b26943551ee1a8a010d40948698,0x8cc3a25321d084d0e7550873208c398b3e1c383b0e090486fa,0x7c3ce9ce1e70130f280c878b18c3ab07a1d56010ea8e3874c,0x6943f74521f9a010fc8b387dc1243e99761ec16f0f5c91879e,0x1b446b246214a0910a0cf88405bc41f0b21fe0430fef3b87f6,0x4bc49521224a18312403b891622448810223f87f11f45688da,0x7d44c115625c0dd12d46a89662fc49e2de24e86f1269068932,0xb44e5a0a272acb13844b89b830c4d929a265091131caf898a,0x3ec50f5a628708714344289de39c4ee11227581513a85f89cc,0x6a453706629b5bf14d8228a6425c52d1862950b71484538a3e,0x6455aa1e2ad139155caf8aaa4bc54041229f88914f1448a76,0xacc5831d22bf0fd15eccc8ad83745693f62b3821158efa8ac6,0x2b45b10da2d78bf1644b78b2030c58d41a2c612f1620c48b0e,0x53c6023da30012f17f4d48be877c5f018a2f7081170c3f8b82,0x28c62a26e314a6918947b8c422ec60f2de3071231818c48c0a,0x57465117e32712f1914a78c8222c63f0aa319a0118c88c8c5c,0x8cc67230e3319231981228cbe67c65737e32b0cf194c038ca4,0x40c6900b63422991a0cea8cfe5a467b00a33d61b19e9538cec,0x61c6b41063589891ac05d8d504146a73be3521151a88d48d3e,0x3146e10aa36aa011b508c8da06546cc26e3659931b1d148d86,0x6fc70124637c9091be0a78dea5046f325e3781a91b9cef8dc6,0xe478d39a3c61231db8cf8eca4347462f639a1151c145d8e04,0x67c7bf02e3df6831ee8cc8f4607479f2d63cf01f1e6a878f34,0x4cc82e1764082c5202c91900e69c7e85923f390d1f58288f86,0x5ec87824643099f216087908a73484015641e03720ce12905e,0x3a48de19e46d95d23645f91ac4bc8cd29e46488b231c869114,0x33c91a0e248c027242e2a92066f48fe0b247d18723aca391ce,0x45493c1d249c02124be4b925e23492c1b6495085249c5f923c,0x4bc9783524b79df25ac6292d216c9544e64a7863252c159295,0x1549a537a4d005926708a931a3a498912e4c014f25f4a092f6,0x25c9da0ee4e88cf27386f93982fc9c925e4e014f26f0459374,0x67ca8f39a53b93329945d948e48ca3e15e50f90d28345993bc,0x48cb3126658c8c12c1c4195d22ecae02425609a72abc919530,0x2ccd1621a68289d3410bd99f81fccfb15e5b190d2d445d9674,0x53cd7130e6b80c735b08a9ace53cd293be690115347c499a36,0x61cdc118e6de91536e0d39b4e1fcda621a6cf0a73674679af4,0x274e482f672007f38fca79c3877ce1314a7071873824ef9b96,0x3f4f7b1867950fd3c84619db23f4ed01127440c339fc869c92,0x11d04984a82299b40b8fda04a37501d39a80e139405099a026,0x9d0c7abe86393942fc24a17d5ad0be1f285b1cd42d40ea13e,0x2bd2b70fe95b10d4ab836a55a2b52a51da94e03b4648fda1a0,0x50531907a97f42b4bd667a5b653d2d22829689b74b346fa590,0x69d35010e9a78fb4d1c56a67c23532c19e9919154c88b8a63c,0x8d397a9e9be9df4dd0aea6e64fd36f1b69b51214d6453a6b0,0x1b53f115a9f48ed4f8067a79c53d3c53da9e21e74f00aea776,0x30d4d3112a458c3520837a87422543115e9fd87f4fe886a7e4,0x57d5d7122ae793357386eab8c3055c5186a968fd549044a9b8,0x37567139ab3813959a099acce0bd5fb872afb9fb578021abaf,0x3158cb18ac4191d61fc45b0f420585715ac2715f5a086aacf2,0x22d96d116c928b5648438b2382dd8f91f6c781036350d5b1a0,0x20599b15acc90c565d88eb2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c5 : CaseData := (![0,1,4,3,2],(.fixed 1 1524291284333980581729295517239378790902655308760055805186976356954706976437387723540092139605925013941791798890667618575053062641830043893210 []))
def c19 : CaseData := (![0,2,4,3,1],(.fixed 1 1524291284333980581729293921650518101423165919117179287778882347193580221757877445139543444337690607666659647675048335193889018925136573412762 [(29,0),(389,0)]))
def c22 : CaseData := (![0,3,4,2,1],(.fixed 1 1524291284333977789386274628652004485488946431977578192609404854680869385874394913563149500195973376870193546034081443805360618532219676013970 []))
def cases : List CaseData := [c5,c19,c22]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S3

namespace PortableK1S4
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![2,1,0,4,3]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 517 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x34ba9e4b5d4cab2ea406375180239db08dced42ce75a0373a4,0xebac2011d60836eb02dc757a0c3abc98dd582b2eaad457544,0x123acd83dd65402eb280c75930f3ac6bc5d63034eb14117589,0x2baf2341d76a2ceba80875d3833ae1169d6d842eb3edc759e,0x8e3b0e3f1d869aaebfd0675f8083af7831d7b6ccebcc0d75e5,0xa33b312c1d9720eec80bc763eaebb17019d8b690ec58007624,0xb1bb4347dda0050ecec087675ad3b3a039d9b81eecda1c766a,0x23b6304ddafc46ed7a9476bc473b52519da6036ed1e12768e,0x35bb8f565dc5a5aee084976fa4a3b703d1db382aed9a1076c7,0x9bc3b891e1d41cf0dc23785b093c2d125dd0a5aee74c17728,0x7341dc061e67c38f33c21799708bc8b879e3d42af1e61d78a4,0x1fc23642e11a09d0890a2844448c215396106123080c9983dc,0x9542622de12f23d09754684b282425525e12a09d092086848c,0x3f42a03f61480f90a38cc851653428233613f13909f10484ce,0x3a431b22a18b8fd0aec748570acc2b33c2157a8b0aa8618552,0x67c3744121b61230dac8a86763a433628e1969b50ca44b8648,0x8c3988c21cc2090e1c1d870467c37d0121bc96f0dd41b86e9,0x9dc3ab07a1d54590ea910874c8043a20e61d09790e753b8732,0x42c3cb0261e51fd0f240c878b6a43c525e1de1030ee4a7876e,0x59c3ee0921f4e250fa44587ba53c3db25e1eb81f0f3a5f879c,0x30c491306248077122c44891010c3fbc4a1fd9b90fdcc787e4,0x3744b51aa25999912c04489463a449d0de24d25b1264688928,0x39c4dc332265891131caf898a5344c221e26090f12e4558970,0x2144ef1ce27701513a87f89cc0b44e5b02272a0d13849789ba,0x48c52e22e29086d147ce48a1eb4c50e10e28694513f43689f6,0x845638322ad5331554918a80b0c53b39629b83314da148a64,0x3d462130e30a147183c8a8c043a45fd28e2fa18717c0e68ace,0x7ac64517632214f1904458c7e3d46332523171ad18a85c8c4a,0x67c65f4d632b9231958fe8ca601c6522163289271938918c9a,0x1467ac3a33d2a319d9038ce44f467129e332903198cf58cc0,0x5bc69e24634b1f11a54ef8d20814684286341abb19fd4d8cf6,0x77c6b41063589f11ac05d8d505446a72e635214f1a885d8d3e,0x3a46e622a37098f1b50948da09246cb08236398f1b08628d6c,0x7c79aad63c70391e348a8e0a3a470112e37c1b51bcca38dde,0x67c7c75863e18171efa918f7ca0c7ba33e3da9cd1e800e8f3e,0x2fc8060fe3fd1cf1fe0538fd0b247e72da3f307f1f58c58fa8,0x43c82a2de40c9a920614690288c4810362407a0d202cb7900e,0x43c83d15641e19920d01b90676648333f641802520bc6e905c,0x54c86156642e089216ca390b030c85221e42295f21089c9080,0x6e490749248192923f8c791f430c86d12e43525b21947e90c8,0x59492c152495085249c5f923c33c91a0e248c18f2430139217,0x18c94b0564a5601252867927c31493c17e49c92f24c010925f,0x67c96f2de4b705725750092b883c9580ce4aa299254cfc929e,0x25c9bf1664dd0bb2628b7931248c9811ce4c012325e10492ee,0x96ca4212e51e8c328e85993bc25c9da0ee4e892d2730749390,0x4e4a672be5328c32954a3949e224a4c56652595329187e9486,0x8c4a9751a5499a92a3cb7951c374a793f653b99929cc8794d4,0x5d4ac114e55f91f2abc3f955a2fcaa12de55020d2a70d89530,0x40cd6826658c8c12c1c5d95e44d4ae91765700cd2b4c3f95a2,0x1fcd9539e6ca09d3630a29b1622cd7a23a6ba90b35c4d59ad8,0x31ce174467098a53839339b8253cdb813a6d38ad3698c59b3a,0x7ed02f33681315f4074fda0283f4f8c1867c18fd3dc48a9c38,0x7350bf09285f4f942f8b5a16c4e50b503a84f847412612a08a,0x3f525318692503b464899a1a24e50d039a864027431e6ea18e,0xad2f5a2a96d0934b5879a5a21d52cd0fa9640c3499444a4b8,0x56d33e25699e8e54cb0d5a64e7bd3232c298f14f4c681ea5fd,0x47536f1d69b50e14d64eea6b052d3502929a78d94d1c92a68c,0x24d3c931a9e28c74f00c3a77808d397c2a9be1ab4de10ca6e6,0x4cd5ce1baae30c1571444a89830d4430dea1d08950c459a79c,0xbd5fb872afb8dd5784e6abc04e55d8086aebd33575c48ab9e,0x30d7251fab8e0895c4c61ae1457d6821aab3c9fb59c0afacce,0x33d8de3cac6a9df6330c3b11831d88831ac4189361fc59b0f4,0x33590b0fec85145640836b20245d8f913ac7c18b63c03fb1de,0x62b25c47592a152c928b5648438b238]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c55 : CaseData := (![2,1,0,4,3],(.fixed 1 43322304125118273175993699528479553595712329964103735887042892547044709239035209084252368677279478105722005271370217864683323394 [(17,0)]))
def c58 : CaseData := (![3,1,0,4,2],(.fixed 1 43322304125118266825534555708034505317371645003032859102607018032895021434691246992388175414631769813722132382404640724478853122 [(58,0),(371,0)]))
def c59 : CaseData := (![4,1,0,3,2],(.fixed 1 43322304125118266825534555708034505317371645003032859102607018032895021434643356506736116387808071469123685219547360398828109826 [(60,0),(371,0)]))
def c68 : CaseData := (![3,2,0,4,1],(.split 0 4 3 1 1 (.fixed 1 43322304125118266863111237032415831451415811277402652596854634475701457890832712079680565391158068597564500943399650344083611650 [(55,0),(168,0)]) (.split 0 2 1 1 1 (.fixed 1 43322304125118266825534555708034499805184121728773260158843713693168339965644542120952149578169481037477852229653978330250305538 [(58,0)]) (.fixed 1 43322304125118266874853949947549501916128393030156833358630175017962026447646152001163205434999032517812561161531027547401224194 [(261,0)]))))
def c69 : CaseData := (![4,2,0,3,1],(.split 0 3 2 1 1 (.fixed 1 43322304125118247623850398949174028580790762379153724335263193818745077032137254148317950891728448963938916797853006423611629570 [(55,0),(362,0)]) (.split 0 4 3 1 1 (.fixed 1 43322304125118266863111237032415831451415811277402652596854634475701457890784821594028506364334370252966058503778047616160587778 [(55,0)]) (.split 0 2 1 1 1 (.fixed 1 43322304125118266825534555708034499805184121728773260158843713693168339959466669471836535117912394584278168406977912538785865730 []) (.fixed 1 42872786066340897778247253299836719822824897631921553913117471478088537978512939001695676785019921437841726792237108448115818498 [(64,0)])))))
def c71 : CaseData := (![4,3,0,2,1],(.fixed 1 43317015677367949684134831231992352703224705341760586701381241419942930586298367830554477259118923843087958055388584715744313346 [(97,0),(252,0)]))
def c110 : CaseData := (![3,2,1,4,0],(.split 1 4 3 2 1 (.fixed 1 43322860653829522663468618242815099052989038658129543719088212814710378979797236196507563002185406443498499258218707380369321958 []) (.split 1 2 1 1 1 (.fixed 1 43322530125805643747324689020663696705097502680775278899519305095744583103676634931502400490668500504341687567930210350173220646 []) (.fixed 1 42872786119927626254663139266786712145250618829668601565697210791737607232017289855129502914661978789253186728100689899727052802 [(250,0)]))))
def c111 : CaseData := (![4,2,1,3,0],(.split 1 3 2 1 1 (.fixed 1 43322488809807594356783823789292607006413530429507125025603699331482421602365247876360800866524754011197695655428972378133327330 []) (.split 1 4 3 2 1 (.fixed 1 43322488809807594356783824078009702677770109800204598527219711627072519560962897687024417094578084358700628250102171425165241762 []) (.split 1 2 1 1 1 (.fixed 1 43322323545578676929285740901017093701198725792979482513354698759401903479302106002672510059431687058145214830690691809765715238 []) (.fixed 1 42872786066340493803089047790008956828352084768481308868480421191449825359673458142200058255508459514176629443621898618636820482 [(85,0)])))))
def c113 : CaseData := (![4,3,1,2,0],(.fixed 1 43211246772795976845310753233358626383026251225327749079388059792514760234857262233263649808510639312813082284243532771830751490 [(162,0)]))
def cases : List CaseData := [c55,c58,c59,c68,c69,c71,c110,c111,c113]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S4

namespace PortableK1S5
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,2,1,4,3]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 490 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x34ba9e4b5d4cab2ea406375180239db08dced42ce75a0373a4,0xebac2011d60836eb02dc757a0c3abc98dd582b2eaad457544,0x123acd83dd65402eb280c75930f3ac6bc5d63034eb14117589,0x2baf2341d76a2ceba80875d3833ae1169d6d842eb3edc759e,0x8e3b0e3f1d869aaebfd0675f8083af7831d7b6ccebcc0d75e5,0xa33b312c1d9720eec80bc763eaebb17019d8b690ec58007624,0xb1bb4347dda0050ecec087675ad3b3a039d9b81eecda1c766a,0x23b6304ddafc46ed7a9476bc473b52519da6036ed1e12768e,0x35bb8f565dc5a5aee084976fa4a3b703d1db382aed9a1076c7,0x9bc3b891e1d41cf0dc23785b093c2d125dd0a5aee74c17728,0x30c1af061e67c38f33c21799708bc8b879e3d42af1e61d78a4,0x30c1ca28e0e2089070559838054c1bb1fa0dc25b06dc4b8364,0x6a42042de1018dd07b8fd83d86641e821e0ef9390770af83b4,0x73c2240fe1110bf0858b7842a834211362106a310831468410,0x73427c33e1339230978cf84aa62c2480fe12316d08d8538468,0x77c36818a1b318f0d68dc86aa9243512521a618f0d20b5851c,0x6a43870761c114f0de80486f25cc37825e1ba8370dd2d486d8,0x8e43a60ca1d12990e84bc873a1a43990461cc6010e60ef8718,0x48c3c60321e2e090f14cf877a5bc3bc0c61d583d0eab008754,0x10c3fb8921f4cbb0f60b787ae48c3cf03e1e74e70f38098794,0x1dc48b11224418710b0a388503a441f22a20d1471034c38810,0x3544b31122518e9127437893496c4991a224a0c31244c18920,0xb1c4e125e26e8e7137048898e57c4c521e2608ab12e06e896a,0x5144fd0da27d88513bc7389dc8b44ea1fe27302d1396c089ca,0xcc53681629912314b88b8a421b451f392287ad31438438a1a,0x43c5630322ad54d1568998aaa6645512462a005114ece58a6e,0x9246333c631723718a8f48c4a9246213322b61cd159c108ac7,0x8f46574f23298071948be8ca23fc64e3623229e51904548c7e,0x1467ad0233d29119d8328ce4a646713ca332973198cd88cc0,0x72c69f2de34f1231a59188d2a19c684532341abb19fc3c8cf6,0x7846ef2a637318d1b841a8d8e4d46b14623581cb1aa0c08d4e,0x78476d5663b48e91d907e8ec26347052a63808d11be1238de6,0x53479a3323c88f91e381c8f1a7ec78c1fa3be0c31dcd458ee4,0x5c7beade3df2b51ee9048f6a4e47a003a3cf99b1e780f8f35,0xb247e70fe3f310d1f584e8fa84bc7c84123e3acd1f0d1e8f7e,0x4cc82e21e4151232064e5902048c80728a3fd09d1fe10b8fd0,0x4a48fe31e47d10f2114e690802ac83c06e419d9920cc12905e,0x21492717e48f0cf246838923063c90c04e485db9241d249206,0x80494a19e49f0c524f05f92724bc930042497d6524b0549254,0x15c95d4024ae20f25603392a8a649533f24a7863252c159295,0x2ec98a2de4c4923260473930048c9784124bb99f25bcb792dc,0x30ca3a1664ef09727683b93a24b49cc1d24e409726fc599374,0x30ca5528e527889293159949654ca461fa521a5b29084b947a,0x6a4a8f2de5470dd29e4fd94ee664a7321e535139299caf94ca,0x47caaf0fe5568bf2a84b79540834a9c36254c2312a5d469526,0x304b071765791352ba45d95c0334ad30fe5689752b0453957e,0x794d713be6b418734a0639a48634d1f12668d8b33458999632,0x1fcda621a6cf06d3674a29b2a274d9439e6c607f362c679af4,0x3f4e911127440c339fcb09b8c5ccdc13566de8c536e08f9b4e,0x5ad02e1f28131cd40946ea03a73501c27280a133404c619d34,0x57d0c709285f59b42f8fda16a07509f08e824c2541149ca05e,0x35d2cd25a96403b46487ea2e630d1611fa8ac1fb434013a18f,0x59532c4f299194f4c681ea5fd0ad2f5a2a96d0d34b5923a5a2,0x5d535914e9ac2174d4043a69e7253470fe9a316d4cf853a67a,0x1bd43a112a188234e5eb9a6f88fd3782fa9b99a14dbc54a6d4,0x10d5d7a66aeb891573c99ab9c3755c6182ae2889513061a886,0x3556793f6b3815f599c17abf70e55f71baaf09cd57809cabb0,0x635883126c3f8b361e861ae4a3f571c112b898c35c28afad04,0x2758f8316c7807f63bc67b1bc7958d53bec66187623063b110,0x2a592516ac90871647066b2161fd90a28ac8106d64048bb1f2,0xc564b88eb254]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c7 : CaseData := (![0,2,1,4,3],(.fixed 1 322781234760716788719436104845080631328841890091326369124854154742187994305788371770217562804064539471302677752448024578 [(62,0),(338,0)]))
def c10 : CaseData := (![0,3,1,4,2],(.split 1 4 3 2 1 (.fixed 1 322776463374856332654838008912936078142497140987127986340971894709387935478497169579146228817427991944720709861657214978 [(59,0)]) (.split 0 3 2 1 1 (.fixed 1 322776463224549607296067659546238810209909145311959875056124480004913764311742776789026361577857511857304009665613398018 [(128,0),(228,0)]) (.split 1 3 3 1 1 (.fixed 1 322776463224549607357312682328009319947979571235084303210839422591802454838768244232053680297838041289624362269920985090 []) (.split 0 1 1 1 1 (.fixed 1 322776463224549607357449385498308320356219285616627928001293136244100767780625460160214150759355222053458979582764908546 []) (.fixed 1 322776463226898149940088651542934721452413185053185225501023596844078757555227364486086480352819290033311590343154597890 [(326,0)]))))))
def c11 : CaseData := (![0,4,1,3,2],(.split 1 4 3 2 1 (.fixed 1 322777694537243244684788066048012449435910979976936505256047796368290195979241151259640298982523483768828793441293107202 [(366,0)]) (.split 1 3 2 1 1 (.fixed 1 322776463374856332654838008912936078142430444743727265252461250279064278114891051308587941929054284105610529035194073090 []) (.split 0 1 1 1 1 (.fixed 1 322776463224549607357449385498308569017837490509949005692417209654520818008701533954288842133255179341239331971459448834 []) (.fixed 1 322776463374856332654838008912936078141956160346211218116006265861858280124239474436494785433277054743268192714537041922 [(326,0)])))))
def c20 : CaseData := (![0,3,2,4,1],(.split 1 4 2 1 1 (.fixed 1 322776463374856332654838008912936078142497140987127986340971894709387935478497169579146228817428067502584435775846432770 []) (.split 1 3 2 1 1 (.fixed 1 322778002365416654016656911978013231807893832162399555767349889714332416648942491081600796805526913043364811354229923842 [(29,0),(59,0),(366,0)]) (.split 2 4 4 1 1 (.fixed 1 322780465190430048907474614683304164456072576651822047801194317300323833407171766426483241387913226617140668723530788646 [(7,0),(267,0)]) (.split 1 2 1 1 1 (.fixed 1 322776463224549607357312682328009319947979571235084303210839422984121313300435791971811288435751331601924053096486625282 []) (.fixed 1 322778002562694231669726518157949621956902486405945633065163906471253784783126159019467972338457032179418553698313529638 [(10,0)]))))))
def c21 : CaseData := (![0,4,2,3,1],(.split 1 4 2 1 1 (.fixed 1 322777694537243244684788066048012449435910979976936505256047796368290195979241151259640298983142453787895022826439245826 [(59,0),(366,0)]) (.split 1 3 2 1 1 (.fixed 1 322776463224549607357312682328009319947972160541373114974332314048761898812665634953032483153310248590433625765160615938 []) (.split 2 4 4 1 1 (.fixed 1 322781080846776867571212306543305729200038281021864725291409311827616625996202986812485302826999126509109114708631449382 [(7,0)]) (.split 1 2 1 1 1 (.fixed 1 322776463224549607357312682328009319947979571234200879678450230819329664550064332713897546487313522127474936014267695106 []) (.fixed 1 322778002553300061338665361038966434131063458642858192170975078095990678593799511712232871933506814573012943105233742630 []))))))
def c49 : CaseData := (![1,2,0,4,3],(.fixed 1 322776318904406137172302219229293436327458430706619431444941382298590846682338375458140267672091628408068001517605486594 [(160,0),(303,0)]))
def c52 : CaseData := (![1,3,0,4,2],(.split 0 4 3 1 1 (.fixed 1 322776395886109186624757797461850485951415381020197282419283659490105402028639444837092358350373536817058285516812845058 [(121,0)]) (.split 0 3 3 1 1 (.fixed 1 322776318927891563000399397391332712622052943730582493175332065279770897810346000774376275564634579027724255061875884034 [(95,0),(279,0),(321,0)]) (.split 2 3 3 1 1 (.fixed 1 322776318528639323928488902828087595847837936092734528190470966388733815223824807448637154785808319292241255324950986754 [(162,0)]) (.split 0 2 1 1 1 (.fixed 1 322776318927891563000313957909895868448081573959419427412900329804801005129920762946699053669606695543185886897129914370 [(325,0)]) (.fixed 1 322776318528639323928488902828086254920635077283067331499815222999855624428338045018997980023168224748512814656748781570 [(92,0)]))))))
def c53 : CaseData := (![1,4,0,3,2],(.split 0 4 3 1 1 (.fixed 1 322776395886109186624757797461850485951415381020197282419283659490105402028639444837092358350373536817058285516812845058 [(121,0)]) (.split 0 3 3 1 1 (.fixed 1 322776318923194477834856002909626580116847760029354740098278085246418068168719648018949479223913902744973355493528436738 [(26,0),(361,0)]) (.split 2 3 4 1 1 (.fixed 1 322776318528639323928488902828087284535147956919640560740318537524009386906177047644822247731281707941057034468180623362 []) (.split 0 2 1 1 1 (.fixed 1 322776318927891563000313957909895868448081573959419427412900329804801005129920762946699053669606695543185886897129914370 [(325,0)]) (.fixed 1 322776318528639323928488902828086254920635077283177759441363872020454539600088632160955488068499395034612385777814863874 [(165,0)]))))))
def cases : List CaseData := [c7,c10,c11,c20,c21,c49,c52,c53]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S5

namespace PortableK1S6
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,2,4,3]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 542 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x8fba9c419d4ca8cea408e75140239db08dced42ce75a0373a4,0x23ac106dd605a4eaf41875796f3abc2c1d5728ceaad2a7544,0x7baca805d65018eb261e758d71bac6499d62822eb121d7584,0x43ae9d89d74a0ceb845a75b610bacfb49d67a0aeb3824759b,0x833afc041d7bc18ebdb4475e606baf2851d791a0ebb40a75d4,0x64bb1f3a9d8b80cec5b4b762c003b12231d871feec34d575fe,0x43b3ad79d9d01cecdc0f766d0e3b35565d988c6ecb08c7640,0x4a3b5e18dda82b2ed301b768f093b47595da18d2ecf8287676,0x24bb7d251db81e8ed9c1576cd083b63811db1826ed7e2376bd,0x11bc2d849e16892ee852d773a60bb941addc7ab2ee2d2d7704,0x10bccb845e45c3cf1ea1578f30ebc5204de1dc48f0ea0e786e,0x43422224610a9cb08309184064cc1ee39a0ee030f33e1c799e,0x5ec2c433e15b9230ab8cf854a7342902d613f10d0918d38468,0x3a433628e1969b50ca44b86483a431b22a18b97b0ba08685ac,0xec38222a1bd0090de47486ea0dc374a8e1b61870da08a8676,0x1643aa37a1d30630e8427873a08c3988b21cc1870e30a3870e,0x4c3ca3fa1e48190f16d4878a4bc3bc2061dc94f0edc1e8755,0x1243e98be1f488b0f74a787b64bc3d703e1e74bf0f38858796,0x53c41a3522069df10202187f717c3fb4b21fb8590fc90587dc,0x60c4900ee245889122062885c77c42c35221412f107cb98838,0x3544b3332258089128c74893a1bc49a4b624c8d11250618922,0x6644cb12226395f1314a6898443c4c121e25c8ab12e06e896a,0x39c4ee02a2750ff13981689cb6044e541a27092f13747389b8,0x1ac5210da28f8a1143d698a1c21c50d15a27e86d13ec4289de,0x22453c5a229d83314daa98a6c3f453308a29909714b4618a54,0x84563b322b1819156a878ab44e45572be2aa8c31514a38a7e,0x83458c3622c4231161d468b066a457f2de2bf0dd15a4fd8ace,0x2045c30fe2e08ef16c4538b5e3b459f0fe2ce8bf1644b78b20,0xa146210b2310209183ccf8c0a5bc5fd33e2fe20917d0918be6,0x48c64d2de3228bb1911428c6674462e4da31506918a4ed8c4a,0x9946724ba33896f1980cf8cbe82465724632b0071948738c9c,0x39c6954c634225f1a0d4a8cfeae467b00a33d67119e9298cec,0x9846c21063588e71ac05d8d502546a717634f96f1a78918d2c,0x5bc6e60aa36aa611b50d18da01846cc56e36584b1b1c2f8d86,0x2b473217638116f1c04918df239c6f82463782091bbccf8dce,0x8f476d51a3b4a091d94978ec82747580fe3a31551d104e8e68,0x7c79aa9a3c919b1e381c8f1a4e478c4123bba551dc8b78edc,0x5c7bed7a3dd0c31ee47e8f607ec7a003a3cf8f91e78cc8f36,0xb247e71de3f307f1f58408fa83f47cb1d23e42d11f0cf08f7e,0x8c4810362407a0d202cb7900e2fc8060fe3fd0ed1fe0538fd0,0x6648333f641802520bc6e905c43c82a2de40c9a92061469028,0x30c85221e42295f21089c908043c83d15641e19920d01b9067,0x30c86d12e43525b21947e90c854c86156642e089216ca390b0,0x4bc8e835246f9fd236c8591b22fc8d625e46694f232445918e,0x16490c04e485e59241c3192066f48fe0b247d14f23b48191d6,0x4bc930042497d6524b054925421492717e48f0cf2468389230,0x6f49580b64aa101253c2a92960ac94a99e49f0c524f05f9272,0x45498d1d24c48972600da92f651c9771d24b711525a42a92ba,0x434a0d1664ef09727683b93a24b49cc1d24e409726fc599374,0x2bcaaf39a53b93329949194a072ca4724651f10d28c4d3943e,0x40cd6826658c8c12c1c5d95e44d4ae91765700af2b4c909582,0x2b4da61026ce8ed3650569b1622cd7a23a6ba90b35c4d59ad8,0x7ed0141da7240ad38fc769c5a314e1c35670b973384cb09c1c,0x5ad0b627285a81d427c23a0930950453f681799b4098afa03a,0x4cd0d12728681cd432013a18f3750c739a85f84942fa7ca17c,0x30d26511292e0fd494c61a4943f52141869058fd47e41da324,0x1d52cd2c696409d4adcbda55a1fd2a52f695209d4a7086a536,0x95d32314a98f14f4c681ea5fd0ad2f5a2a96d0934b593aa5a2,0x38d3502229a78bd4d1c92a68c49533e17a99e9314cb063a64e,0x8d397c869be0c74de128a6e624d36f20e9b509b4d64bfa6b0,0x2753e82f69f007f4f7c83a79c24d3c94a29e28c74f0121a778,0x30d4430dea1d08950c457a7f61fd3fa21a9f906d4fc486a7d2,0x4cd5ce1baae30c1571461a93a3f5494112a458c3520844a898,0xbd5fb872afb8dd5784e6abc04e55d8086aebd33575c48ab9e,0x2b58691dac30081615c56b09c57d6821aab3c9fb59c0afacce,0x2b59020d6c7c88163c081b1186ad888216c4191d61fc45b0f4,0xc564b88eb2542a592516ac90871647040b216]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c25 : CaseData := (![1,0,2,4,3],(.fixed 1 726838724295606890548093021267905765714906486191937648141593406422190307268664471668434374198138306512708348573349238309184405499772122 [(9,0)]))
def c28 : CaseData := (![1,0,3,4,2],(.fixed 1 726838724295606890548112260528743848956709356816986546390521668013631806723378654259553060105288005387429807677759729875302909957078234 [(9,0)]))
def c31 : CaseData := (![2,0,1,4,3],(.split 0 1 1 1 1 (.fixed 1 726838724255943532418215555060756237842992449951478825047595032987003304457603393129809267763749344398869246872950871182112998842499074 []) (.fixed 1 726838724295606890548093021267905765714906486191937648141593406422191149766997820125927957542446888162098659980759066601576972649725146 [(226,0)])))
def c34 : CaseData := (![3,0,1,4,2],(.split 0 1 1 1 1 (.fixed 1 726838724255943532210123695377259244647735442350077765785537504019614305506780180333016522906316919482735362052903824473640551302365186 []) (.split 0 2 1 1 1 (.fixed 1 726838724277097323212642943274745908402585398567131191570841393366664739433881699384298278641042723221183284076337910412669279624843266 []) (.fixed 1 726838724295606890548093021267905765714906486191937648141593406422191149766997722046213342125559953227888922360971315002273152899185882 []))))
def c35 : CaseData := (![4,0,1,3,2],(.split 0 1 1 1 1 (.fixed 1 726838720871336971920321605539418621337746615650079886580073454347290672092369803141562520546396900974891760339890499268828200909160450 []) (.split 0 2 1 1 1 (.fixed 1 726838723600176000452851398439909732673205328727134072048036196887639365278106399390413834022113079698115276279150619013716503797780610 []) (.fixed 1 726838724295606880181690467335995887413180773079690360083969385375664074581808758238618731058023871962241152510802564642676318813519314 []))))
def c42 : CaseData := (![2,0,3,4,1],(.split 1 4 2 1 1 (.fixed 1 726838724295606890548112260528743848956709356816986546390521668013739646510047158739017112748749148975914618635662140565923504647535834 []) (.split 0 3 1 1 1 (.fixed 1 726838724295606675373761911333124348121788975549600607644958838819605452297059299177881703959090194360751354042614970904561448392414426 []) (.fixed 1 726838724294728710415597144510244882692868108223091521750364757423918602507498272923986678347646993074237027529306734810894043056930522 [(104,0),(136,0)]))))
def c44 : CaseData := (![3,0,2,4,1],(.split 0 2 1 1 1 (.fixed 1 726838724295606675361423529747742971366588251896940711553781195343482249182403103730148249165212253893347110329885042210959383324087514 [(150,0),(360,0)]) (.split 1 4 2 1 1 (.fixed 1 726838724295606890548093021267905765714906486191937648141593406422191149766997722046213342125472840941957162114324691102770620237053146 []) (.split 0 3 1 1 1 (.fixed 1 726838724295606675373761911333124348121788975549600607615316063974852506268625127015657599548653078286347369648513829398535687204590810 []) (.fixed 1 726838724294728710402899232357109943102973495690818677457712106615736476034604295192184523755653580571353050431656695800043360011124442 [(143,0),(238,0)])))))
def c45 : CaseData := (![4,0,2,3,1],(.split 0 2 1 1 1 (.fixed 1 726838724295606675361423529747742971366588251896940711553781195343482248771026915359989432345274183492864496332593169452407643994412250 [(73,0),(208,0)]) (.split 1 4 2 1 1 (.fixed 1 726838724295606880181690467335995887413180773079690360083969385375664074581808758238618731058023871962241152510802564642676318813519314 [(28,0)]) (.split 1 3 2 1 1 (.fixed 1 726838724292952286319060639632183923638634172219919874510674401817084596861957910268255441668605279020677972228216013002021817550864338 []) (.fixed 1 726838724294728710402899232357109943102973495690818677457712105732312943645412081360678465508495266201526559622435453894725638194691802 [(238,0)])))))
def c102 : CaseData := (![2,1,3,4,0],(.fixed 1 726838724295606675373761911296428370265947831355870301626497186026633134482476149410569921140015438221865263955654162688862170058937562 []))
def c104 : CaseData := (![3,1,2,4,0],(.fixed 1 726838724295606675361423532096285554140421479786421307275978328308031780709049486627322053847498066658763533598382426307436227805664474 [(54,0),(101,0)]))
def c105 : CaseData := (![4,1,2,3,0],(.fixed 1 726838724295606675361423529747742971366588251896940710486641300932349231800729566880127006554450985183667703410142631066386625057084634 [(54,0),(165,0)]))
def cases : List CaseData := [c25,c28,c31,c34,c35,c42,c44,c45,c102,c104,c105]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S6

namespace PortableK1S8
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![3,2,1,0,4]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 569 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x24ba9e18dd4e25aea655975300239db08dced42ce75a0373a4,0xebac2011d60836eb021875796abab02c1d57254ea89467542,0x123acd83dd65402eb280c75930f3ac6ba1d6304aeb14117589,0x53aea021d74e0ceba48e75ba2d3adb085d67e58eb3d05759c,0x403b0d041d7bc18ebdb6875e606baf2889d790c6ebbc4975da,0xe3b35379d9004eec7d4a762e033b16ca5d8b000ec48de761c,0x833b4318dda00a4ecf9687676043b3ad79d9d01cecdc0f766d,0x963b5f08ddaf5bced788e76a46abb5006dda3c24ed1d467688,0x6abb7f239dbe9a2eda0ed76ce0abb66841db1c08ed8c1376bf,0x11bc2d849e16a5aee54c1772824bb910e9dc7a0cee31467716,0x10bccb845e45c3cf1ea1578f30ebc5204de1dc48f0ea0e786e,0x4cc1ee39a0f619f06f09183765ec19421a0c9030f33e1c799e,0x6a425525e12a12508d87184683b422415a11112308345d8418,0x3e427e27213e147099d4584c45bc25e41212ea8d09647e84b0,0x3f42ab4aa1550c30aa4d4854a7ec2903361471990a2ca68514,0x25c3241d219189d0b607685883a42b828e15bab30acd04855e,0x17c3510b21a80c50cec8186726a432d25e1961f70ca4dd864e,0xec3820121bc96f0dd41b86e982437433e1b61230dad2c86aa,0xf43aac5e1d32030e895687420fc39d0be1cc8230e622c8730,0x7c3ce97e1e71bb0f2c0987947143c91d21e30190f16a3878a,0xaac3f331e1f91590fb82487d317c3e91161ee8c50f6c97879e,0x20447f15a23e87f11b43688d682441733e2068430feedc87ee,0x1bc49a41a24c8891260b7892a39c49430624809712303b8916,0x2444c71ba26298512e4e0897057c4b51aa2598bf127897893a,0x8b44ea1862748e713981689cb2544e54b62708e913744b89b8,0x1ac52110228f8bd143d698a1c44450d10a2778bf13b84489d6,0x53455a39a2ab9331555618a762ec53706629b52314d8058a64,0x51c5fc21a2d897b16bc918b1067c5870422b1d99156c0c8ab5,0x40c6141763079231838b78c0c7c460522a3012431800748bfa,0x31464111631f85518cc2c8c648e462e42231519d18a45c8c4a,0x3a465638a3298071948dd8ca249c64e3d632692319145d8c88,0xa9467f51e33d80519eb4f8cf49046760b233905519c4a38cae,0x2ec6b03e23541511a9d218d4853c6a228e34f8531a102a8d06,0x9946cc50e3659791b1c2f8d861646c218a35b1031ad0418d62,0x7dc6f33d637826b1bbccf8dce48c6e62063718c51b84948da0,0x7c79aa1e3cd0391e34cf8eda5ec7441d237c8971be0dd8dea,0x67c7bf02e3df5231ef9418f747347a003a3cf96b1e78cc8f36,0x4bc80717e40317f1fa1648fce4947e615a3eb0811f50288f86,0x3a481928e40c2b320507390205bc80f1fa4062c7202c619014,0x57c8423f642018520f4e090780dc833a7241802520bc6e905c,0x96c8652de430a0921806190baa3485c11242d9a921609790ae,0x8248df2de46f07f22284e91103b487815a43b09721a87490d2,0x9c90b8be4859a5241d42920698490225247f12323a0cf91ce,0x25c92f26249610724a842924e2fc92611648d07124602c9218,0x16495c2324ac26325512e92a67fc94f0564a54e924c010925f,0x1549a50b24d21bd26805d931448c9892de4c08e726002a92ba,0x25c9d20ee4e89072738b193982fc9c925e4e40c526f0459374,0x5bca464b65210e928f84b947a2b4a311da51789d287c3f943a,0x7eca672be53292f2940d4949e224a4c51a5258c3292904948e,0x39ca975665499472a3c74951c374a7927253b99929ac8794d4,0x26cac117a55f8bf2a8497954030ca9d41a54e0fd2a6cb79530,0x2ecb3a24659c9332c2460960e20cae91765740812b4c5695a2,0x474d7518a69490334a0d59a483b4cfc15a67d8af2d8c8696c2,0x2b4d9e1026ce87f36544e9b285ecd8c21a6c588b35e8629af2,0x454e1c30e70d8c7385cef9c1261cdcb14a6e31df36e4a79b70,0x4e50252be80e9fb40707e9f0830cf831fa77089d38dcbd9c5a,0x1250beb3685f01d427c23a09309504539a81796b40b87ca04c,0x30d1ba0768c91334344e6a1a04e50c804e863cdd431cfda17e,0x1f52c815e95b90d4ad83fa55c3c52ad18692e88949707ea376,0x2cd31907a97f42b4bd6aba5b653d2da2c296b0754b3459a592,0x32d34621a99f0af4cf472a65855d32b3569938934c788aa634,0x47536f2ee9b58eb4da83da6b22bd3581e29a80b14d3c47a68e,0x24d3c93569e02154ef0bba77608d397a2a9be9874df063a6f0,0x1bd43a112a1c8cb4fa489a7d05ed3e021a9ef8b34f388aa79a,0x10d5d7abeaeb891573c6eab9c4cd5c6182ae2889537061a9b6,0x3556791bab3893959c0e6acd04cd66705eafdc3957dcfdabb0,0x5ed86813ac3007f617c61af6a3f57b4112b898c35c48afacf4,0x61d8cc22ac6594f6234efb11824d87f22ac3d8b361e886b0d2,0x43590a0fec8106d640435b1f22058f819ec6f14f637463b1a0,0x2b599a23acb90c565b845b2da2d5921116c8e871647057b216,0x40b336]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c86 : CaseData := (![3,2,1,0,4],(.split 0 1 1 1 1 (.fixed 1 97554042123427599225489604923986829213745474442989481552711800979935454818999918624706876924898747482131212322155929289827541098285888419666691 []) (.fixed 1 87258378496614485078745767979527981557867774291232286174605257180243749913906307720996065928367872207665818444600508173923605394057410629737411 [])))
def c87 : CaseData := (![4,2,1,0,3],(.split 0 1 1 1 1 (.fixed 1 97553297839864117082338591140865067877944907123293426404025769264776093627818274665860553693829988518723198361376422158250664539201058967526147 []) (.fixed 1 87264332759443914690393148040162200091013199321259036684155083147955437710954532676783169447738394418045758441996665342945801577268741723790275 [])))
def c89 : CaseData := (![4,3,1,0,2],(.split 0 1 1 1 1 (.fixed 1 97166270755861080560200122107629773663564568024132960735152054803862041426523603070919053035515784102992143876722667533687264346812668193413891 []) (.fixed 1 87258378405759644541794906345646456001858123038436159841723119147160662227553376270295456416624429834359353288771076037441199377881588394499011 [(165,0),(310,0)])))
def c95 : CaseData := (![4,3,2,0,1],(.fixed 1 85734087121425663960065610823286511516629306602587216189759740436712016601107257379155281333023327360954694813067593798802796183741359618137027 [(165,0),(469,0)]))
def cases : List CaseData := [c86,c87,c89,c95]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S8

namespace PortableK1S10
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,3,2,4]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 551 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x833a99519d4c1aaea308e75140239db08dced42ce75a0373a4,0xdbac0cb1d5e830eaf2de7578a2baa2565d508a4ea78637538,0xbaca031d64c3ceb1aec758c12bac5045d6243aeb08047582,0x8b3aea021d74ec6eba48e75ba2d3adb085d67c48eb360f7595,0x9cbb0d041d7bc18ebdb5875e606baf281dd790c6ebbc4975da,0x583b2e355d96034ec7d4a762e033b16c9dd8b000ec4937761c,0x31bb40125d9f2ccecec087675ad3b3a039d9b81eecda1c766a,0x9bb5fcb1daf846ed7ade76bc0dbb47849da3ab2ed112d7686,0xa33b8b355dbf91cedf4d176d076bb67055db3420ed8e0476c6,0x73c3708de16c24f0b52d772a60bb94125dc8874ee3d067718,0xe3ccf085e65c22f22e1e78f50abc79875e29026f0ee247875,0x2ec20c2660f71cd07b0cf837848c1bb2f60ca10d064818799f,0x67c2af2461571cd0a40b5851c67c25d21a11b1a708d091841a,0x6a432d25e1961f70ca4dd864e25c3241d219197b0b608685ac,0x3a437506e1ba5470dd12c86aa17c3510b21a80c50cec818672,0xd439d0461cc5030e301d87046a437d22a1bd0090de52186f0,0x7143c91d21e30190f16a3878a0f43aacde1d30590e88318742,0x1243e99161ee8c50f6c97879e07c3ce97e1e71bb0f2c098794,0x4bc41f48620e14f1068a3882e10c3fbcb21fb85f0fcc2c87e4,0x1dc48b10223f8ad11f43f88da1b446b18a21710310b0d48840,0x4bc49d0de24d20d12644489305bc4951ce24a18312404b8918,0x25c4dc1222638dd1314c289727044b82be25a8d512cc5f893c,0x2244eb45a2750c313a47389cc0b44e592a272a5b13847489ba,0x25c52d16e2908fb147c538a1eb4c50e10e28688513bc5f89dc,0x22453c59a29d8c314e9048a6e0cc536ade29b00f14c8748a5c,0x84563c6a2ad819156ad98ab47ec5572be2aa92f1500d48a7e,0x3f458b2de2c40e7161d598b0651c57f1d22bf0dd15a49c8ace,0x2045c315a2e087f16c4368b5e2fc59125e2c80c31635068b18,0x2ec60f24630716f1818738c0a5bc5fd4122fe19f17d0918be6,0x1546330b23191d918b93f8c54adc6293b631285f18842c8c40,0x67c65f41232b96f1958038ca439c64e2de32692319145d8c88,0xa5467f59e33d80519eb5f8cf493c6760b233906319c4918cc0,0x20c6b11763580e71aa04a8d4e82469f33e34a85b1a10318d06,0x1546d50b236a1a31b41578d98adc6cb09636385f1b0c2c8d84,0x2ec70224638096f1be4738df05bc6f041237799f1b9c918dcc,0xa347691fa3b41a91d94978ec81fc74613a3a20ed1cd0568e64,0x6cc79a1f23c70391e349c8f1851c7775163b916f1db9048eda,0xad47ba1863dc9a91ed4fd8f4007479f3363cf2351e6c0f8f35,0x2b47d61f63ea0e91f20a38f8eac47c34123df8171efa7e8f76,0x3f480c58e4058c3202897900e2fc80614e3f42c91f9c3f8fcc,0x4e483004a4178dd20b874903251c81856640a0e72040b7901e,0x22485b35242c12f215caf90847ec84030a41e9c120f01b9067,0x2b487612e4350e921a52d90ca5bc8614124300c321754690b8,0x6ec8d917e46b12f235462919222c8c70fe44509d22207690f0,0x1c491804e485c55240c2c92046f48fe28e46f8e92378e291b6,0x3a4930042497c9724bc98925841c92a10a4938bf2498459234,0x4bc9783524bb90325ac6292d216c9540c64a9a73253c159295,0x22c9ba0aa4d28592690de93403a498112e4c01bb25f4fb92f6,0x434a1d12e4e9077274483939c58c9cc17e4e492f2720629378,0x69cabf24654c19f2a5ce694ce4cca65176523923291857943e,0x434b6117659d1232ce4999612304b071065748bb2ba0909582,0x314d7923a6ba8c534a4819a506acd241da67e0ad33ec5796c6,0x314e1c20670d9ab385c819b96584dc615a6cf0fb3674459af4,0x73502f2d68170f940989ca04a57d01d3f680e0ed3900569c7e,0x9d0c79ba8639fb42fc24a17d66d0be03a84f847412612a08a,0x30d20b1fa8dd8c346e81da3243f51692668689cd43409ca190,0x1b52ad0fe95289d4a90bda53843529b18692e88949707ea418,0x53d2da14a96b0754b34fba59258d2c815e95b90d4ad83fa55c,0x71532b18e9938934c788aa6347dd31907a97f42b4bd6e2a5b6,0x69d35814e9a80874d3c53a68e1fd34621a99f1a74cf498a658,0x8d397b769bea434df063a6f024d36f3769b59074da890a6b2,0x5ed3e021a9ef9074f38dda79a24d3c918e9e02434ef0dda776,0x1bd43a112a1c8af4fec86a7f41fd3f20da9f887f4fa44ea7d0,0x4cd5c6182ae28c354b47eaa582254dc186a6d889522c61a914,0x4cd66705eafdc3957dcfdabb010d5d7abeaeb891573c6eab9c,0x22d87a102c2b8ad6158afacf43556791bab3893959c0e6acd0,0x1c591c16ec7c8fb63e0d5b1a040d8cc18ac6591d61fc62b0f6,0x102ccd8ad66688eb2e431596e116cb68b5648445b23a]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c26 : CaseData := (![1,0,3,2,4],(.split 0 3 2 1 1 (.fixed 1 744282853678701455912413133516605165353596062619262641391246771554877739621116010269678963333400744179701323775485204224907419640679863171 []) (.split 0 4 2 1 1 (.fixed 1 744282853678701455912413210398201587214953881655813273298052255667366747983347642888388790259028036061202228238656587627242398704070529923 []) (.split 0 2 1 1 1 (.fixed 1 744282853678701455912418174188853487666305415355688569880230788526364710976165705368418313681182161106306152709917221454451979928645639155 []) (.fixed 1 744282853678701455922505086590584309158096715304568559008709338604061368293811174826229845414425664119512506295673365543558549138531418107 [])))))
def c27 : CaseData := (![1,0,4,2,3],(.split 0 4 2 1 1 (.fixed 1 744282853678701455912418135724569850907888173558517950620521165696274667717959982492501677093718611670388562513179351028888879282432971683 []) (.split 0 2 1 1 1 (.fixed 1 744282853678701455912420636823781716563774880283995843765373186963269317054960991585304263516982627584769388005863411801792691458681052147 []) (.fixed 1 744282853678669557359342689642343921304847365211349381760607795125653798469945458190948167104004822841835537957984486767668173660570508283 [(32,0)]))))
def c36 : CaseData := (![2,0,3,1,4],(.split 0 3 2 1 1 (.fixed 1 744282718508186353775989784177359138586875552216700562590444389593445468892447309096683510081107478762133403866379021655266678288340161475 []) (.split 0 4 2 1 1 (.fixed 1 744282718508186353775989784177359138586875552216700562590444389593445468892447309096683510081107130312989676825392435159668668157691630531 []) (.split 0 2 1 1 1 (.fixed 1 744282718510894039024154642964739722229916425443081361852677579599843515504089251129347833509633517439789354412230871562170099931525649395 [(174,0)]) (.split 0 1 1 1 1 (.fixed 1 744282853678541627413879037810708417357276544896733551525129849863666929573825755250700176053362939199138471862003689438328007075853997043 []) (.fixed 1 744282853678541627413879037810708417357276551157565117487428059547610352950524149584472647905948366274824513293648618038927545305072115699 []))))))
def c37 : CaseData := (![2,0,4,1,3],(.split 0 4 2 1 1 (.fixed 1 744282718508186353775989784477972589181926205386554078979479529097532835152712252547264644900045981556258489566646394469558877144220636099 [(38,0)]) (.split 0 2 1 1 1 (.fixed 1 744282718510894039024154642739279634283628435565691224560901224971777990808890543541471845462531517543974026645317031652878076915062117363 []) (.split 0 1 1 1 1 (.fixed 1 744282853678541627413879037810708417357276544896733551525130313032024744926894131748919669240027993271300675845225197803560951383067694067 []) (.split 0 3 3 1 1 (.fixed 1 744282853678541627413879037810708417357276549070621262166661989652944140501366576636424719728853846319229128848993164813468282009867492339 []) (.fixed 1 744282853678541627413879037810708417357276551157565117487428059547610352950524149584472647905948366274824513293648618038927545305072115699 []))))))
def c38 : CaseData := (![3,0,2,1,4],(.split 0 3 2 1 1 (.fixed 1 744282718510894039024154642438666183688577782395837708171866085467690604328665599727886919400505669971714086544892118352162474157744821187 []) (.split 0 4 2 1 1 (.fixed 1 744282718510894039024154642438666183688577782395837708171866085467690604328665599727886919400505321522570359503905531856564464027096290243 []) (.split 0 2 2 1 1 (.fixed 1 744282718502770983279660065851064344813167172839305173093390160820596642370744040661975659446266774521805491257657981310110552287836345283 []) (.split 0 1 1 1 1 (.fixed 1 744282853678541627413879037810708417357276544896733551525129849863666929573825755250628340324884850658902924345106018695345878679501640691 []) (.fixed 1 744282853678541627413879037810708417357276551157565117487428059547610352950524149584400812177470277734588965776750947295945416908719759347 []))))))
def c39 : CaseData := (![4,0,2,1,3],(.split 0 4 2 1 1 (.fixed 1 744282718508186353775989784177359138586875552216700562590444389593445468892447307527408076234436939354042321023475831134079807041683002307 []) (.split 0 2 2 1 1 (.fixed 1 744282718502770983279660065851064344813167172839305173093390160820541428399969714582400747552698367359238526583964014192080390978037322691 [(235,0)]) (.split 0 3 2 1 1 (.fixed 1 744282718502770983279660065851064344813167172839305173093390160820541428399969714582400747552698367359238526583964014192080390978037322691 [(235,0)]) (.split 0 1 1 1 1 (.fixed 1 744282853678541627413879037810708417357276544896733551525129849863666929573825753681352906478214659699955568543189414669757017563493012467 []) (.fixed 1 744282853678541627413879037810708417357276551157565117487428059547610352950524148015125378330800086775641609974834343270356555792711131123 []))))))
def c40 : CaseData := (![3,0,4,1,2],(.split 0 4 2 1 1 (.fixed 1 744282718454032648812692616245697181197375070105276003460694215668235046074650717307929821661774458227719094796163493864113787573296370627 []) (.split 0 1 1 1 1 (.fixed 1 744282853678541627413879037810708417357276544896733551525130313032024744926881274675290163471153466615614590742488416154021827924376654835 []) (.split 0 3 3 1 1 (.fixed 1 744282853678541627413879037810708417357276549070621262166661989652944140501353719562795213777288827574179334548505378577829126975012183027 [(157,0)]) (.fixed 1 744282853678541627413879037810708417357276549070621262166661989652944140501353719562795210488904562438398923520194721251912889418338245619 [(20,0)])))))
def c41 : CaseData := (![4,0,3,1,2],(.split 0 4 2 1 1 (.fixed 1 744282718508186353775989783876745687991824899046847046201409250089358102632169508572568650418925944471232642937202669233518965984232149987 [(203,0)]) (.split 0 3 2 1 1 (.fixed 1 744282718454032648812692615945083730602324416935422487071599790614458173922316050008670166688973737073979932606395406144873322278221190115 [(203,0)]) (.split 0 1 1 1 1 (.fixed 1 744282853678541627413879037810708417357276544896733551525129849863666929573812898176998834556010323832569406838192859472763775523151123443 []) (.fixed 1 744282853678541627413879037810708417357276551156546102206378376574682085465637527351364113109851359117811562573282927936815512845334584307 [(132,0)])))))
def cases : List CaseData := [c26,c27,c36,c37,c38,c39,c40,c41]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S10

namespace PortableK1S12
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![2,1,0,3,4]
def data : List Entry := literalRecords PortableWeights1.ws 44 20000 33554432 541 [0xcb9ce82dce6c12e728177391b239af019cd76d2e6b8027355,0x24ba9e18dd4e25aea655975300239db08dced42ce75a0373a4,0xebac2011d60836eb0218757931bab0149d572b2eaad457554,0x123acd83dd65402eb280c75930f3ac6a51d63040eb14117589,0x53aea021d74e0ceba48e75ba2d3adb085d67db8eb3cb3759c,0xa33afb041d7bc18ebdb6175e606baf2851d791aaebbc8e75da,0x5e3b1f575d8b80cec5b51762c003b12441d871f8ec350675f8,0x43b3ad05d9d01cecdc0f766d0e3b354a9d9928cecc5077640,0x6abb5006dda3c24ed1d467688833b43355da0160ecf9617676,0xabb66841db1c08ed8c1376bf6e3b5f08ddaf528ed788e76a4,0x24bb910e9dc7ab2ee0d2d770431bb7f125dbe928eda05c76ce,0xebc5204de1dc48f0ea0e786e11bc2d849e16a5aee54c17728,0x4cc1ee39a0f6030f33e1c799e10bccb845e45c3cf1ea1578f3,0x49423629611a1cf0890a2844448c20d17610619f0810918406,0x8242674aa13116f09793584baa3425935212a92f09504e8490,0x30c2a91fa1501fb0a40cd851c66428b29a1450f909f89c84f8,0x25c3241d21918e90ae0a3856eacc2b328e1578fd0aad458554,0x67c36c2461b59150cecc386723a433628e19a8b30ca48a864e,0x1843984121c383b0e08cf86fa0243792de1ba8370dd30486e8,0x9dc3ab07a1d56210e990187449f43a12f21ce8690e64118731,0x5dc3cb0261e51570f240c878b6a43bd25e1de1df0ee4a7876e,0x59c3ee0921f4e250fa44587ba3143db25e1e781f0f3a5f879c,0x25c49430624809712303b891610c3fbb721fba250fccc787e4,0x57c4b51aa259889128c6189421bc49a4b624c889126074892a,0x5bc4dd1ce26e199132ca689942444c71ba26298512e4e08970,0x1b44fb10a2778bf13b80a89d449c4e605a272d5113950689c2,0x48c5360522991171484c58a3e36450f5a628714914343f89fa,0x6455ab9a2ab9331554918a8067c53f58629d8bb14dc198a6d,0x2e462530e30a147183c8a8c0461c6001d22fe94717f0108ac7,0x2ec64418a32088b18fc7a8c6663c63225231709918a87a8c52,0x67c65724632b157194c038ca45dc65124e3271eb1934918c8a,0x87c67a54633b20319c89e8ce253c6653be3319eb1981358cbe,0x5bc6963e234a9df1a41028d089f468357633f9d319ec028cf5,0x20c6b11763581f11aa0a88d4e8546a429e3510bb1a7c918d3c,0x4a46d031e3660f51b2c208d8e8946c331e3610c51ad8818d68,0x3a46f912e37c1151bd4598de651c6e71d23731871b8c8a8dc2,0x48c7be5063dd19f1ed4e68f4007479f2d63cf01f1e6a1c8f1a,0x7747e85923f395b1f98568fac62c7d45863e199f1efc0b8f7d,0xa348143e24081eb203d0690164bc80717e40307f1fe84e8ff0,0xdc833a7241802520bc6e905c66482b21e41516f2065049030,0xacc85c11242d8fd21506190a457c8423f642018520f4e09078,0x63c90225247f09721a87490d296c8651d243094721806190ba,0x2fc92611648d0712460c7921809c90bc4a4859b9241c7a9206,0x33c93e29e49e0bf24e497927008492f9ca4960eb24a842924e,0x18495c41e4ac20525509e92a67e494f4ee4a582b252b009294,0x48c9892de4c08e726009192f067c9774124b796f25b82b92ba,0x1dc9d11664e707d273074938025c9bf22a4de0b326e85d9314,0xacca4b186525147291c74948c96ca421d251f09728f44b93a4,0x4e4a7733253590f29a8fd94ce57ca6518652a8fd294c449498,0x4bcaa041a54e1eb2a60f8952ea34a9341254796f2a386e94f2,0x2ecae819a5699452b447095824acabf13a55787f2ab45f9542,0x314d712066b81ab35b0999612304b071765791232bc44195d2,0x62cd9d0fe6ca89d3650e79b18514d8b1166bd0c535e48e9aea,0x31ce1730e7098a53838ef9b8277cdb929e6dc09d369c569b3c,0x66d02e2be80e9fb40707e9f0830cf831fa7b89153870c39c36,0x1250bead685f0f942d89ca16a07509f08e824c254114fda05e,0x30d24a0768c91334344e6a1a04e50c804e863cdd431ce6a17e,0x4552d21669688754b3459a5921f52c818692e88949707ea496,0x55d32b3569939574c8ca7a64458531e07a97f42b4bd649a5ac,0x52d3583ba9a81494d3c6ca68e56d34624a99f12b4cf472a658,0x8d397b569bc2154dd0bba6e647536f2ee9b58eb4da870a6b2,0x1bd43a112a1c8b34f388aa79a24d3c922a9e29874f1063a780,0x10d5d7a66aeb891573c6eab9c4cd5c6182ae2889513061a896,0x3556793f6b3415f599c17abf70e55f71baaf09395780e6abb0,0x24d87f22ac3d8b361e861ae4a3f5724112b898c35c48afacf4,0x1fd8ef19ec6f14f6374a7b1aa77d8d418ec4418762108ab106,0x1c591c19ac8594564283fb2041b590122ec7c98b63e04eb1e0,0x8eb254315926116c928b5648445b23a]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 1 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 1 ref=data := by decide +kernel
def c54 : CaseData := (![2,1,0,3,4],(.fixed 1 726835954249024169754322656393196991286796514167817708768061177363778027920000432652224250948816487952514754172668969216596826391576579 [(62,0),(347,0)]))
def c56 : CaseData := (![3,1,0,2,4],(.fixed 1 726835954249024169596714631607905761764679112706194606159654981149515811871853269655779908613529277132897444987605727754378914208677891 [(103,0)]))
def c57 : CaseData := (![4,1,0,2,3],(.fixed 1 726835954249024169596714631607619074437680353767243245959191860025162057969059111946084673228260729258902075506018177433841269042315267 [(103,0),(347,0)]))
def cases : List CaseData := [c54,c56,c57]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 1 group :=
  literal_group features 1 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK1S12

namespace PascalMirror
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem coefficient1 : CoefficientLaw (energy features) (flow features) 1 := by
  let gs : List Group := [PortableK1S0.group,PortableK1S1.group,PortableK1S2.group,PortableK1S3.group,PortableK1S4.group,PortableK1S5.group,PortableK1S6.group,PortableK1S8.group,PortableK1S10.group,PortableK1S12.group]
  apply byMirror 1 gs (by decide +kernel)
  intro g hg
  simp only [gs,List.mem_cons,List.mem_nil_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact PortableK1S0.good
  · exact PortableK1S1.good
  · exact PortableK1S2.good
  · exact PortableK1S3.good
  · exact PortableK1S4.good
  · exact PortableK1S5.good
  · exact PortableK1S6.good
  · exact PortableK1S8.good
  · exact PortableK1S10.good
  · exact PortableK1S12.good
  · exact h.elim
end PascalMirror

namespace PortableWeights2
def ws : ℕ := 0xbaa98f8414b1579e226dff878047ea8a7f088fa954a0f97a05b31ec9a4af035ba5e5e86762d1820ca535c76192b849c42a2bb18a0543d593089ff4a9941334cea6024db4450848afecd208fca991411d724a4c206bac88c40ac3942080c21d6c0ee28ddb41cedd643038d510b706f9ce9d00dd21bd8219e5b952433bbcc2606762d1820c6d1756418c7d95802f2f225005ccfd46e0b4d48cdc168d8ca9c2cccfba9055a9967c0aaad9b0c1547ec69828fa349c0504ae75009ff4a99413fc8bbf427f398cd04fbe1b3609dc1761e124933540244c82d9047d06daa08f439c3c10a72b76420a5fa5304074a56c080aab0de10102469420063eef03f5d5f2e07a5a27dc0eed90ca01cd55714037cfd01906e87946e0dcf0130c1b83f87e0361ba82206be7bc8c0d5eb27e01aa694380342e11bd06409dfbe0c6d1756418c60a0b0309ad6400603bc1a20bc9aa4f417621ea882e90db3905ccfd46e0b43479d015966b0e8295efcd805111685009ef9ecc813cf971a82779f3b404eaca74809d5429d813009ea8025686764049cff650092ad1d901216c59a823e836d5047cc3ee608f38a650116cec6202295f1fe0449a1d48086ab667010a4a06f82124ec8f0422010c00813afc500fe4d91401ee71c7d03cdc8168079b508380f2ac3d181e30325e03c1b17d007752c7440ee2712001cd557140394d958c070022bc80de37aa481b83123d036cf48c006bfa97580d7afc7201ac296cc0357ac9f806a9a50e00d196eaa019f35354033ca39ec066ffa6ec0cc9d2f0018662fb40309ad64005a1a3ce80b270bf20162a159e02b2c7d90055ef7d700aa96d43814db42f40299e1b38052bdf9b00a041747013f536c7027aba88204f4ee9b009d5429d812c42d1202574631804a0ce084092ad1d9012374b0e0233cfef8045b3b18808b2a28101105633502206bdb60427a7930083f718181019c4e602022202003f96c47c07e4eb4180fb19d5801e6d420e03c1b17d0077e31d600ea3973201d4368dc039f2dcf0072aeb6a00e2eedba01b67a460035ebf1c806a3cd2d00b16eea40155604d0029b685e8051d2ccc00a06f8a6013d93274027a12718049568ec808fc9a1c011bb97f8022075d280439890900844744a00fb11a0401eb5798803bc55e40072aeb6a00e2eedba01bb7b0e0036df0b6005a82adc00b16eea40158329b001ed9b58003bd671e007508dec00e2631a00198428d002dc0d3c005835ba00092693e00110f3880011988e000162043e002849430004e1daa80068278e000a1250c001236a44001a09e3800284943000298d94003dcde52068af8e040f241eb881f2ebc43042fe00da0fb09a5242178613a8440d2cf108a820d3e140e2e2c42a1700d08570947d90c508def619352ce94395f579b87ffc81b110430390222baa8d4446b6697088fe796e112bcc65922866869e458e69f908bab6f80918b20b142329cec4a4665784e28d5dd20711fbbfb3424128ee1ac8aeaa35093c06dd6927f4af14257a504be4e46a798c9ce33449d3ab1756d27de639125300c26e8ab142bfb156928e2e2b7f1d7925c8d4f318d6928e2e1
end PortableWeights2

namespace PortableK2S0
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![4,3,2,1,0]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 487 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x20ba9e3b5d4c9a4ea403a75180239db0a5ced42ee75a0373a4,0x9bac4885d61008eb041c7581313abd065d5e4beeac0b87542,0x4fbacf0a9d66c20eb2a017594063ac9889d6351eeb181e758a,0x6baf2829d79136ebb41d75d403bae9b71d708d8eb6c24759f,0x3b12215d8715aec343a75fe693afb049d7bc18ebdaf875e6,0x7bb37041d9b440ecd4c7764011bb1f33dd8b80cec5aea762c,0x5c3b4c071da3c28ed1cff768636bb40341d9d80eeceafb7674,0xb3b66849db1c08ed8c1576bf2e3b5f0a5daf58eed788776a4,0x6dbb941c5dc79b8ee30b8770643bb7d23ddb810aeda0bd76ce,0x10bc52055e1dc54f0ea0f786e14bc2d851e16882ee84ed773a,0x3d41bb1c20c9032f33e20799e123ccb84de45c44f1ea1678f3,0x3842460e211b0b708d04584443d421519a10612b07b86983b8,0x6942b31321548f10a4058851625427c27a12f17109647f84a8,0x27433b1fe1960c10ca488864e29c32415e18d8e50c5c578570,0x1743980861c10090de49e86ea0e43749ea1b593f0d542e86a0,0x643c588a1d545d0ea8c7874c6543a20b61d083d0e74138731,0x4443db1fe1eb8210f3a6b879c48c3cb0261e50ef0f2457878c,0x1c447d11623686d11ac2487f73143f72b21f90550fa64487ba,0x1dc49a37224c8ff1254a689286dc4900fe24588512204088fe,0x4044c120225c8c912e05e896a40c4b31622580d712789e893a,0x35c4e605e272d131394ed89c229c4dc13226c89f131ca8898a,0x3b450f3f228706b14347089fa26c4ef20e27708513ac1d89d4,0x4ac5553e229d8cd14dc1a8a6d02c5321ea2970731484368a3e,0x39460215e2fe8e116c47a8b1034c56704a2b1cb1156c0c8ab5,0x31c62a2ea3148df1894988c4233460f27a3070f51818838c0a,0x3d464d3163228cd1910888c8222463f0b631999518c8858c5c,0x75467639e33905b19c4578cac3bc65300e3291231944b28c9c,0x51c6a72223510591a10ba8d0667c67f36633d80519eace8cf4,0x65c6cc26236584f1b1c2e8d842746b612e3589071ac0668d50,0x29c6f822237a8c11bccc58de03d46e613a3709591b508f8da0,0x2c47a31a63d001f1e7c108f3540479a0823c68e51c14578e02,0x8147e72123f30711f58408fa815c7c302e3df4f51ef8fb8f74,0x69481420e4080ff203cff901626480a27a4038d72018368fd0,0x40483d19241e0b120d01c90673c48300524178bd20b8579032,0x76c8652da43097121704290b63fc85720242295121084a9080,0x47c8fe2b247d0f523a09e91bc1c488a11643b09921b45390d4,0x35c91e1de48d07924602e92180ac90b972483931240cca9204,0xb494a9ca49e0af24e012925f29c92f1524960fd24a84d924e,0x41c9800b64ae99525708592b05749542ea4a9989253c2d9296,0x4449bc1124dd05b2694c7934017499c19a4c513d26247a9302,0x1c4a1d1824ef0a727683f93a23bc9ce1a24e60d727247f9380,0x3fca5010a526171292cb6948c76ca4214e51e89928e8459462,0x694a9315e5470bd29e47894ee2c4a73202535095299ca894ca,0x1b4abf16e5578d72a849e9540264a9d37254e0ff2a6083952e,0x3d4b3125658c8eb2c1c4b95d2334ae01025698712b445d9582,0x43cd7513a6b889d34a45f9a4822ccfb16e5b18e12d44669674,0x394e1c0ea70b91136e0459b4c204d9d0e26ca8e1362c449af4,0x7d09f0a6824c29411469a05e2550252a280e8f140504c9f06,0x10d192256868895434069a1900ad0c797a8638f142fc2aa17d,0x2452c816e95b8714ad870a55c1b52ad13293288549704ca374,0x20d31e18298c8454bfa16a5eb3bd2db2229690c14b443da59a,0x23d3471c29a30a14cf85ba67a3a532c17e9938ef4c8c72a644,0x1d53782969b990f4dbc8ea6d42353590da9ac0b74d4049a69e,0x3853df1829e70834f2472a78a2fd3c02969dd8274e5e72a6fa,0x4ad5ce17aae30eb571442a9b82654d30eea1d08550c450a7d2,0x255668256b3383157ee20abee3c55e0092aebd51575c4fab9e,0x1c585f132bda8855c4c4cae14545682206b3c8bd59c469ace0,0x4458d50eac680e5632c88b11a395883106c3f8c161e870b0d2,0x1e591c16ec85871642870b2041b59010e6c7c88163c077b1bc,0x102ccd88b66484eb2ec43d972112cb688964946cb242]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c119 : CaseData := (![4,3,2,1,0],(.fixed 1 4866119767478582477844252059355801922741201858780716333394207458731250265581041112760793691131351366797640677190911650 []))
def cases : List CaseData := [c119]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S0

namespace PortableK2S1
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,4,3,2,1]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 466 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x20ba9e3b5d4c9a4ea403a75180239db0a5ced42ee75a0373a4,0x9bac4885d61008eb041c7581313abd065d5e4beeac0b87542,0x4fbacf0a9d66c20eb2a017594063ac9889d6351eeb181e758a,0x6baf2829d79136ebb41d75d403bae9b71d708d8eb6c24759f,0x3b12215d8715aec343a75fe693afb049d7bc18ebdaf875e6,0x7bb37041d9b440ecd4c7764011bb1f33dd8b80cec5aea762c,0x5c3b4c071da3c28ed1cff768636bb40341d9d80eeceafb7674,0xb3b66849db1c08ed8c1576bf2e3b5f0a5daf58eed788776a4,0x6dbb941c5dc79b8ee30b8770643bb7d23ddb810aeda0bd76ce,0x10bc52055e1dc54f0ea0f786e14bc2d851e16882ee84ed773a,0x22c1a60e20c9032f33e20799e123ccb84de45c44f1ea1678f3,0x5441da1fe0e28850704b883805b41bb3b60db8a706c84c835e,0x41c20c34a1040af080c5e83dc3c41ec1620f4101077c4a83b8,0x1c424621211b06d08d06b842c4f42151321091b908447f841a,0x65435023e1a61590d207a866c4f432c1a613e0f50978408490,0x44437a0121bc8ff0dd41c86e92743660ba1ad0b90d549886a2,0x1143aab2a1d510b0e98af87445d43a10a21ce8270e62218704,0x3343d827a1eb8f50f3c10879d41c3ce0261e50190f162d8756,0x20447f0e223e88b11b43688d62bc41f1ca20d0490fee2a87d3,0x4f449d0ee24d1b912647f892a53449436e24807f122c428910,0x2644d913e2639511314aa89823244b817a25a90312cc6b893c,0x41c4ee10a27581d13a86b89cc0bc4e5a26272a0313845389b8,0x3d452e0e629086d147c768a1e7e450e0d62868e113f44d89de,0x94563a022b1819156a958aaa15c53b19a29b83514da088a64,0x33460f27a3070f51818838c0a3845b11ea2c40b115b0698ace,0x2cc63f0b631999518c8858c5c61c62a2ea3149411894988c42,0x57c67222a32b163194c038ca463465128a3271671914bf8c82,0x5ac6a70be3421751a0c9a8cfe4cc67b00a33d5bd19e8f38cec,0x4bc6f32ce3780dd1b84318d981bc6c724e3589071ac0668d50,0x3c478c1323b99a51da4578ec855c70522a3808f31be0bf8dea,0x7dc7ba1623d18951e800f8f3e08479aa023cd0b11e44208f1a,0x2dc7e840a3f38711f98708fac3fc7c82de3e18171efa9e8f7c,0x32483c072419c2920bc95905c3348103e64058f5201c458ff4,0x47c8fe2b247d0f523a09e91bc38488a1ea4309012114699080,0x35c91e1de48d07924602e92180ac90b972483931240cca9204,0xb494a9ca49e0af24e012925f29c92f1524960fd24a84d924e,0x41c9800b64ae99525708592b05749542ea4a9989253c2d9296,0x4449bc1124dd05b2694c7934017499c19a4c513d26247a9302,0x1c4a1d1824ef0a727683f93a23bc9ce1a24e60d727247f9380,0x3fca5010a526171292cb6948c76ca4214e51e89928e8459462,0x694a9315e5470bd29e47894ee2c4a73202535095299ca894ca,0x1b4abf16e5578d72a849e9540264a9d37254e0ff2a6083952e,0x3d4b3125658c8eb2c1c4b95d2334ae01025698712b445d9582,0x394d1f10668d8c13458709a0a1c4cfb16e5b18e12d44669674,0x384d9e0da6ce88b3654779af4444d710ea6b60e5359c889a52,0x4ad0131327950853a204c9cfe2fcdbd13a6dc0b7369c389b4c,0x34d0b503e84f853412614a08a3c502517a80e8d340704aa028,0x1b52ad0868c9099458478a1a00ad0c7aa286389542fc2aa17d,0x3bd2db2229690c14b4443a59a46d2c816e95b8714ad870a55c,0x2d533e2a69960ef4c8c72a64420d31e18298c8454bfa16a5eb,0x3753732fa9b78b34da886a6b21b535816e9a807d4d3c55a68e,0x2154dc132a6987750e842a8622d53e92529e00dd4eec13a72f,0x1055f71e2af0049575ea8abae27d5cf256ae70bd571875ab8a,0x26570a2a2b4110359e45eace234d67012ab3412b599c18abf7,0x44588d1cac4188361fc60b0f43858690e2c2f8995ed442ae26,0x3859020dac8087363e440b1e03bd8de222c6a875634072b196,0x27597621ecb908965b444b24a3659210f2c8e0b7642c38b214,0x81666c45b324]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c23 : CaseData := (![0,4,3,2,1],(.fixed 1 4809815209520810450717648305022306899036524959346417550252282809582306258080683253391792802243190534518867084962 []))
def c101 : CaseData := (![1,4,3,2,0],(.fixed 1 4791002786519462123635743495594009180642607716416662476228476732054736036863531829652729020294840289771914545078 []))
def c115 : CaseData := (![2,4,3,1,0],(.fixed 1 4640693442942185836736053156826845502076251711498070017777263901110816805287332050017712928767080110711221896866 []))
def c118 : CaseData := (![3,4,2,1,0],(.fixed 1 4640656746823251656310682095044866685194723577534443945516134338360176022041625481903156911166076700329994405538 []))
def cases : List CaseData := [c23,c101,c115,c118]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S1

namespace PortableK2S2
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,4,3,2]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 478 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x36ba9c371d4c970ea408775140239db0a5ced42ee75a0373a4,0x9bac4885d61008eb041c75812e3abd065d5e58eeaf0d27542,0x123acf8a9d66c20eb2a017594063ac9889d6350aeb1828758a,0x6baf2845d79136ebb40e75d403bae9be5d749b8eb846c75b6,0x3b12215d871a6ec343a75fe693afb049d7bc18ebda2b75e6,0x7bb37041d9b440ecd45f765812bb1f269d8b80cec5aeb762c,0x693b4c071da3c28ed1d01768620bb3e2ddd9d80eeceafb7674,0xb3b66849db1c08ed8c1576bf2e3b5f0a5daf58eed783a76a0,0x6dbb941c5dc79b8ee30b8770643bb7d23ddb810aeda0bd76ce,0x10bc52055e1dc54f0ea0f786e14bc2d851e16882ee84ed773a,0x3d41bb1c20c9032f33e20799e123ccb84de45c44f1ea1678f3,0x3d42ae1a61480e109185b84683d421519a10612b07b86983b8,0x27433b1fe1960c10ca488864e29c32415e18d8e50c5c7085ac,0x9c3988861c10e50de80486f22bc3750721ba53f0d542e86a0,0x3bc3c915e1e30190f162287551743aa31e1d305b0e841b873a,0x1543e99121ee9110f6c7f87ae0843ce9ae1e71230f2c098794,0x22c46d0da23589d10b87f883e44441a0921fdd3f0fdc2e87e4,0x6e44991fe24a94d1250db89201fc48b10a24408111fc3888fa,0x4044b919225c0bd12d48189662c44b01ae24f13d12743b8934,0xbc4e5a262729db13845389b82644d913e2639511314808982,0x20450f3f228707d14344d89de41c4ee10a27583b13a86b89cc,0x7ec53b06a29b56d14d80a8a6429c52d1322950a31484368a3e,0x2c45631622ad819156a808ab42545572a22aa8ff1500428a78,0x6e458c1fe2c4107161cd28b062bc57e17a2b48f1159c128ac7,0x3d45f31022e18711704458b621b45af1ae2c893d16404c8b1a,0x4ec62526231085d1880668c1e4f460e1ea30310718149e8bfa,0x3d464d27a3228cd19102d8c666546322163171af18a8ba8c52,0x7b467a36a33b1e119c82d8ce23d466027a32b0071948838c9c,0x41c6b019a3540ad1a9c2f8d085d468332633f9d119ec028cf5,0x16c6d539636a1811b40e78d986c46cb08e36385d1b084b8d62,0x1c47461163990cd1c089e8e023d46f920e37c13d1bc07a8dcc,0x2c479b0423cd5011e68208f1a25478c27a3b71711da47f8ec8,0x2bc7c83423e18171efafb8f742647b91623d18f11e800f8f3e,0x26480a27a4038d72018368fd08147e71163f30711f58408fa8,0x3c48300524178bd20b857903269481420e4080ff203cff9016,0x3fc85720242295121084a908040483d19241e0b120d01c9067,0x1c488a11643b09921b45390d476c8652da43097121704290b6,0x1748fa15e46f0ef236c9191b235c8d61fe466911232444918e,0x3f492a1364938d724787792341e4918056485c5b240cc791fc,0x69c94f0b64a582d252a7292782bc93804a497ca724bc549258,0x39498d15e4c48a726008892fa30497b1fe4bc09d25a42f92a8,0x3449cc1ae4e48ff27008893782249ba0b64d298f26802e9338,0x334a471ea51f0b7287c70941a3049de14e4ed07f274477939c,0x3acb0712e5748cd2b808695822dcaaf1ea54c0d329dc9594ca,0x274d2917e69208b33ec5b96c6384b5119a59d0f52cc4959632,0x22ce3f13a70e0bf385c459b4c204d9d1126bd10f35d44e9ae2,0x1550be83e84f853412614a08a34d02f12a812951407478a028,0x2651ba0868c912b43444aa1a034d0c8056863cbd431c78a17e,0x1c52b61c295706d4ab438a54a38529b13293288549704ca416,0x1152fe85a97acef4b6c88a5a43052d10f69669434b205ba56e,0x1c533e16e99e92d4cb03aa64e3bd3231ca9910834c7860a632,0x20d36f2929b510d4d6436a6b02dd3500fa9a786d4d1c70a68c,0x20d3c92d29e28754f00b4a77609d397ad29be8754de0b4a6e6,0x21543116e9fd8714fe870a7e41b53f10e29f48e14f7ca4a79c,0x2f55c61d6ae289954b442a9b82654d310aa4589952083ba874,0x4ad667062afdc4157dc78abc01255d7aa2aeb89f573c95ab9c,0x22587a102c2b88b6138a8ad0440d67917ab388d359c04aacd0,0x3659210f2c8e0a363e440b1e02fd8d013ac6589d620c87b0fe,0x81666c45b32427597621ecb908965b444b24a]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c29 : CaseData := (![1,0,4,3,2],(.fixed 1 9850501549096307870371947420600632761633728606494940775167266451649766033608535485772073871074529284429810343345146 []))
def c43 : CaseData := (![2,0,4,3,1],(.fixed 1 9850501549087340107673567006097192387568309870383137581258514390482298932605789479892504329934242926097404894632922 [(189,0)]))
def c46 : CaseData := (![3,0,4,2,1],(.split 1 4 2 1 1 (.fixed 1 9850501549096154710731073807633467689907269743162031496074527368943303659188432037264454773307211403654441567517562 [(198,0)]) (.split 1 3 1 1 1 (.fixed 1 9850501549096154710731204177935953097016790923686089694669896618661508003653622943843811097834817162923377131780986 [(27,0)]) (.split 1 2 1 1 1 (.fixed 1 9850501549087195595059322662155478054671023996354326865335424744662349630443107216251789001603025582185835718966138 [(16,0)]) (.fixed 1 9850501549051359132370753636613694628180202664306599925491557472783248657364613296844765123569097460271270297861082 [])))))
def c47 : CaseData := (![4,0,3,2,1],(.split 1 4 2 1 1 (.fixed 1 9850501549096154710731073807633467689965165787780663264507404486248719651087707528521843887597179983154142025612154 [(7,0)]) (.split 1 3 2 1 1 (.fixed 1 9850501549096154574027903508695222416683776592929354259614170238966915116427280414503394285270507648587927414373242 [(223,0)]) (.split 1 2 1 1 1 (.fixed 1 9850501549087195595059192291852992647561502815816841347946164112089175528779482427582566208810026849357984907131770 []) (.fixed 1 9850501549087195595059322662155478054671023996354353193408344945907352030377497589320887725168087379828715098725338 [(13,0)])))))
def c103 : CaseData := (![2,1,4,3,0],(.fixed 1 9850501549051503508281827681617163686811583875402129919773176497442594088825728677407677794154868665278230906424154 [(36,0)]))
def c106 : CaseData := (![3,1,4,2,0],(.fixed 1 9850500374780067762542035979240676891687346936883940225432003936992935567997877355668264998813079364061512472382298 [(359,0)]))
def c107 : CaseData := (![4,1,3,2,0],(.fixed 1 9850501549051359132370753636613694627195686975368797762770303111785199174526057049093960953467186928344487284099930 []))
def c116 : CaseData := (![3,2,4,1,0],(.fixed 1 9501483369142320858061428874210295192457345284172999439396877263490871296087372003904800707106563764578141852058386 []))
def c117 : CaseData := (![4,2,3,1,0],(.fixed 1 9808109052053294668453404904851490354239807072840576557192343401364631472736042956953132936759729433319712590840338 []))
def cases : List CaseData := [c29,c43,c46,c47,c103,c106,c107,c116,c117]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S2

namespace PortableK2S3
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,1,4,3,2]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 479 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x36ba9c371d4c970ea408775140239db0a5ced42ee75a0373a4,0x9bac4885d61008eb041c75812e3abd065d5e58eeaf0d27542,0x123acf8a9d66c20eb2a017594063ac9889d6350aeb1828758a,0x6baf2845d79136ebb40e75d403bae9be5d749b8eb846c75b6,0x3b12215d871a6ec343a75fe693afb049d7bc18ebda2b75e6,0x7bb37041d9b440ecd45f765812bb1f269d8b80cec5aeb762c,0x693b4c071da3c28ed1d01768620bb3e2ddd9d80eeceafb7674,0xb3b66849db1c08ed8c1576bf2e3b5f0a5daf58eed783a76a0,0x6dbb941c5dc79b8ee30b8770643bb7d23ddb810aeda0bd76ce,0x10bc52055e1dc54f0ea0f786e14bc2d851e16882ee84ed773a,0x22c1a60e20c9032f33e20799e123ccb84de45c44f1ea1678f3,0x5441da1fe0e28850704b883805b41bb3b60db8a706c84c835e,0x41c20c34a1040af080c5e83dc3c41ec1620f4101077c4a83b8,0x1c424611611b06d08d06b842c4f42151321091b908447f841a,0x4f42ae12a1480b10a047884f826426334a12c8af0950408490,0x47c34c2b21a40f50cd89e865822c2ea0e216b0ff0ae0b88566,0x9c3988861c10090de41c86e917435a1721aa9310d44ca86a0,0x643c58b61d58450eaaca875442c3a63521d11750e8425873a,0x6543f20aa1f4ccd0f609e87ae3d43cf0421e75070f38098794,0x1c447d11623686d11ac7a88524f441f0ba1fe0490fee5c87ee,0x1dc49a37224c8ff1254a689286dc4900fe24588512204088fe,0x27c4c72a226295513046489702f44b52062598d712789e893a,0x2144eb03a2750d713981789cb44c4e54062708a713704c89b2,0x26452a14629086d147c408a1e7e450e0fa28689b13bc8389dc,0x5445551fe2a008514f0b78a760d4536ada29b02314c8538a5a,0x2c456c17a2b48f1159c128ac75545630322ad50115684a8aae,0x35c59127a2c80991634dc8b183fc58820e2c39a5160c578afc,0x41c6052223010ff17f44e8bdc2045c30e22e088b16c4368b5e,0x42c62e19631517518a4bd8c4a4c462119a30793d18387a8c0c,0x1c6522463288d719387f8c8a44464111231f85b18ccca8c64,0x64467b00a33d5bd19e8eb8cec6a46721ea33016d1958778ca6,0x25c6b120e3580cd1aa0898d4e3946a20be3421751a0c9a8cfe,0x3fc6f013a37085b1b54ca8da842c6d02be3661751b2c288d8e,0x3847461ca3828cd1c08b68e023d46f929a37c1111bd4608de6,0x7dc7ba1623d181f1e7c108f3540479a0823c68d31e307a8edc,0x3348103e64058f5201c5b8fd08147e71c23eb0571f0c0b8f7d,0x38488a1ea430901211469908032483c072419c2920bc95905c,0x1748fa15e46f0ef236c9191b235c8d61fe466911232444918e,0x3f492a1364938d724787792341e4918056485c5b240cc791fc,0x69c94f0b64a582d252a7292782bc93804a497ca724bc549258,0x39498d15e4c48a726008892fa30497b1fe4bc09d25a42f92a8,0x3449cc1ae4e48ff27008893782249ba0b64d298f26802e9338,0x334a471ea51f0b7287c70941a3049de14e4ed07f274477939c,0x3acb0712e5748cd2b808695822dcaaf1ea54c0d329dc9594ca,0x304d161c268287133ec5b96c6384b5119a59d0f52cc4959632,0x1b4d9d1de6bd11135c43a9ad8394d672226948e5347c419a36,0x384e490e271f91138703a9b7a394db816e6d38713698709b3c,0x2f501d1a680e095405095a026264f2a13276c8853a204c9cfe,0x5450c712a85f85542fa69a16a07d09f0a6824c29411478a04a,0x2dd2b70e295b0e14ab836a55a22d2a50868c90f1434015a18f,0x30531908a97f42d4bd677a5b64452d21829688e34b3468a590,0x2dd3500fa9a78814d1c45a67c2a532c1de9918e54c8841a63c,0x48d3bb04e9cbd114df491a6e64dd36f1fa9b510d4d6436a6b0,0x2dd3fb0e29fd0e14fc836a7e222d3e91de9e71114f146da780,0x3ad5c5132a9688553704ca9a621548b132a4107750e842a862,0xc55fb882afb8f1578024abaf5455d713eae792b57385eab8c,0x205857116c271515a0881acf22f56711a6b3809559a095acce,0x1e591c146c7c88163c05fb1a02758cb13ac4190f61fc44b0f4,0x102ccd88b66484eb2ec43d972112cb688964946cb242]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c5 : CaseData := (![0,1,4,3,2],(.fixed 1 9850501549098619803069742357695923404827372765144177417865335128709395117393101245904347175579322952335864942742362 []))
def c19 : CaseData := (![0,2,4,3,1],(.fixed 1 9850501549098619803069743696754278789315684324616713357984326573919352013069888358071968819869743511207916476189466 []))
def c22 : CaseData := (![0,3,4,2,1],(.fixed 1 9850501549098619803069743728615960699337279009417072386583627443046850823260009601531149521506975725638245864358418 []))
def cases : List CaseData := [c5,c19,c22]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S3

namespace PortableK2S4
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![2,1,0,4,3]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 446 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x20ba9e3b5d4c9a4ea403a75180239db0a5ced42ee75a0373a4,0x9bac4885d61008eb041c7581313abd065d5e474eac0d27556,0x313acf0a9d66c20eb2a017594063ac9889d6351eeb181b758a,0x6baf2815d7917cebb41d75d403bae9b71d708d8eb6c24759f,0x3b12215d87182ec345f75fe6e3afc049d7bc18ebdafd75e6,0x83b36881d9a970ecc4dd764013bb1f38dd8b80cec5af2762c,0xe3b47851da39feed0c94768015bb3b01dd9d5f6ece80f766e,0xb3b66849db1c08ed8c1576bf14bb5ea3ddaf10eed48b87698,0x76bb9d36ddca086ee3cd2771676bb82105dbe91eedc0a076ce,0xb3c79885e2902af0ee2a787507bc370a5e16c28f0b4417742,0x3d42032560f70d3077019799f103ccf091e65c26f22e2278f5,0x5c42591fe12a0e1091838846c2dc2342121110f50854668418,0x39431715e15c1a50acc4c85523c429016214589509f09e84bc,0x4f43750721ba4f50dac7286762bc3361821948a70c90578636,0x63c3a632a1d105b0e8427873a09c3988c61cc0430e080486f2,0x3743cb0261e50ef0f240c878b3fc3bc2221db8450eaa2e8754,0x3143f72b21f90550fa64487ba4443db1fe1eb8210f3a6b879c,0x1dc49a3b624c8f312504c89226dc4900fe24588512202487f7,0x4044c120225c8c912e05e896a40c4b3162258085128c57893a,0xbc4e5ad62729b913847f89ba41c4dc16226589f131ca8898a,0x7e450e0fa28690913f43689f626c4ef20e27701d13a8a289cc,0x7c453b19a29b83514da088a643d452e1f229086d147c828a1e,0x4c46211ca3010af17f4698ace0945638322ad52b15547a8a80,0x62c64519a3221111904448c7e4c463323e31718518a86f8c4a,0x4446653163300f51958778ca601c6521ba32896519387a8c9a,0x5d468338e33f97919ec028cf56fc67a3a633b19b19c8bb8ce2,0x3346a828e3539111a88668d3e4f469e1ea34b1071a54cc8d08,0x5646d423e3681311b2c1f8d8e5646c213a35b0971ac4838d60,0x8479a8823c68e51c14578e0229c6f81823798af1b98728dc2,0x1c47d61023ea1f11f0c0b8f7d3d47be3ee3dd0d31e800f8f3e,0x59c80f37240593d201c6b900c1c47fa0da3f42051f9c9c8fcc,0x2c48331e241802920bc5e905c40482a27a40c9712050839020,0x26485220242295121084a908040483d19241e0b120d01c9067,0x47c8fe2b247d09921b45390d476c86522a4309a521704290b6,0x26c9271ae48f0ef24683c923056490c056485cc5241c989206,0x65494a1de49f09d24f06b92723fc93004a497d5324b0599254,0x18495d32a4ae1bb25603492a85d49533064a785b252c169295,0x29c9bf1824dd0cd26289e93123d498120e4c00f525e09e92dc,0x76ca4214e51e89928e86093bc29c9da0fe4e891b2730579390,0x2c4a73202535095299ca894ca264a5510a5261a5292c8a948c,0x4f4aa037254e1672a6083952e5c4a9327a5470bd29e47894ee,0x334ae01da5698712b44b095821b4abf16e5578712ab46b9542,0x224d7a21e6ba8dd35c45f9ad84acb191d65838cd2bc89395d2,0x264f831ca70e075385c889b7022cda61026ce8713654849b16,0x1550be92a85a81f427c29a0930a50451e2817951407478a028,0x26524a0868c912b43444aa1a034d0c8056863cbd431c69a17e,0xb52f59ca96d0834b5897a5a21ed2cd122964099499442a4b8,0x3dd34624299f0cf4cf474a6582fd3272c69919114c6822a5fd,0x68d37321e9b791d4da86aa6b21b535816e9a81174d3c7da68e,0x1dd43a10aa188c14f3841a79255d3c50ea9e00274e5e5fa6f0,0x1255d7a56aeb89f573c95ab9c2f55c61d6ae288551304ca886,0x40d6791e2b38151599c18abf71055f717aaf08d357804aabb0,0x1d58882aec4188361fc60b0f426572510ab898995c28a8ad04,0x1c590a212c8106d64047cb1f22058f00e2c778ef6378bfb1aa,0x9d64b887b2542cd9251b2c90879647076b216]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c55 : CaseData := (![2,1,0,4,3],(.fixed 1 2293359657234149785469601432835476213365503605082974113078809073542602235457139104968964224460858861551618 [(75,0)]))
def c58 : CaseData := (![3,1,0,4,2],(.fixed 1 2293359657234128141962345290368640102981547910738446114467347711058552247870803677330163404315823622062082 [(297,0)]))
def c59 : CaseData := (![4,1,0,3,2],(.fixed 1 2293359657234128141962345290368413946557254966282815337051187775073234407679799446663118322158628977246210 []))
def c68 : CaseData := (![3,2,0,4,1],(.fixed 1 2270262289580419567869659745340333135032260255288267695190570849733702598727759285010863675409979172716546 [(336,0)]))
def c69 : CaseData := (![4,2,0,3,1],(.fixed 1 2269982321487582125363410231266919385711984809222755849030707662646324782176316270385331601064234436526082 [(22,0),(336,0)]))
def c71 : CaseData := (![4,3,0,2,1],(.fixed 1 2198310489737892390625572078288729168812065825238326847653530387116089185148580682705267171921505520189442 []))
def c110 : CaseData := (![3,2,1,4,0],(.fixed 1 2270402273626479898105698131496503556077336955725483179315367561460472761139453944007629347721349573169318 [(63,0),(224,0)]))
def c111 : CaseData := (![4,2,1,3,0],(.fixed 1 2270402273626479898105698131496503556077336955725483179315367561286248189275933450714381548716284248903846 []))
def c113 : CaseData := (![4,3,1,2,0],(.fixed 1 765293806882995468611097215382256109768548863816531497477140540116943375842386590074605541287030284406786 []))
def cases : List CaseData := [c55,c58,c59,c68,c69,c71,c110,c111,c113]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S4

namespace PortableK2S5
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,2,1,4,3]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 431 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x20ba9e3b5d4c9a4ea403a75180239db0a5ced42ee75a0373a4,0x9bac4885d61008eb041c7581313abd065d5e474eac0d27556,0x313acf0a9d66c20eb2a017594063ac9889d6351eeb181b758a,0x6baf2815d7917cebb41d75d403bae9b71d708d8eb6c24759f,0x3b12215d87182ec345f75fe6e3afc049d7bc18ebdafd75e6,0x83b36881d9a970ecc4dd764013bb1f38dd8b80cec5af2762c,0xe3b47851da39feed0c94768015bb3b01dd9d5f6ece80f766e,0xb3b66849db1c08ed8c1576bf14bb5ea3ddaf10eed48b87698,0x76bb9d36ddca086ee3cd2771676bb82105dbe91eedc0a076ce,0xb3c79885e2902af0ee2a787507bc370a5e16c28f0b4417742,0x76c1b714e0d909906bc19799f103ccf091e65c26f22e2278f5,0x2c41e82020ef8950770a883b42641ca10a0e09a507008a8376,0x4f421537210896708348384185c420827a1018bd07b87883d8,0x34c27c1ea12f081092038848c4e42360da11a07108886b842c,0x3fc3750721ba49d0d98ac86b43143552621a891f0d30ac8690,0x1943a22ea1d084f0e741387316543980861c11110de80486f2,0x4c3ca1ea1e30190f169e877816c3ab08a1d55950ea885874c,0x39441a0921fdc550fa66687b04f43d71ea1e78210f3a83879c,0x1dc49a3b624c8f312504c89226dc4900fe245885122057883e,0x27c4c72a226290113046489702f44b5206259885128c57893a,0x41c4ee07627514513981789cb5ac4e53fe2708ff13748389b8,0x3e45210da28f905143cfc8a1c1f450d21227e86d13ec4d89de,0x4ac5551622a88f515002b8a7633453706a29b40b14c87a8a5c,0x71462a2823129311884588ad834c56704a2b1d01158c0c8ab5,0x1c65229e3289451938b38c8a5fc64116631f93118cc8f8c5c,0x1467abd233d1e519d8328ce45d46712fe3329671980b18ca6,0x33469f27a34f0f51a58838d2a1a46842ea3419c719fc338cf6,0x4bc6f322a3731571b841b8d8e49c6b120e3580cd1aa0b58d4e,0x10478d1e23c60991dccd28ed22bc7642ae3829151c04798df0,0x7ec7c302e3df53d1ef8fb8f742547a003e3cf8211e6a588f22,0x3348101ea4039091fe85b8fd08147e70e23f30e11f587f8f90,0x34c84019241e03920ce5890660a482f25641710120a87a9032,0x1e49182b248602b242e62920e4c490323e47f15923e880908a,0x35c9391fe49802524bea992582cc92a1364938d72478779234,0x1a49542ea4a9983253c2d92960b494ab2a4a50ef24f84e9278,0x4f49891ea4c090726007a92f04f496e0c24ae9952570dd92b0,0x3049de14e4ed07f27448d93982bc9c814e4df8c126e8669314,0x544a6513252a8852930d29496454a463b65210a728f44c9474,0x41ca972e254993d2a385e94f23c4a7716253990129a84a94ce,0x584ac10da55f8b72abc38955a35caa127a5501b92a70b39530,0x304d1625658c8eb2c1c6695e449cae919a5700ed2b4c3895a2,0x1b4d9d2126ca871362c779af45fcd710ea692157347c419a36,0x264e9a10a74409939fc5f9b7a274db816e6d38713698709b3c,0x14d04985282289540bc69a04a2f501d1a680e095405095a026,0x10d1921328b08f1434015a18f5450c70aa85f4f142d40fa13e,0x44531a08a97f42d4bd672a5b420d2d625e9688874b348da590,0x2dd3500fa9a79054d1c38a68c4e533e0da99e9534cb0b1a646,0x21543104e9cbd294de0a7a6e65f536f1669b51614d6436a6b0,0x4ad5d713eae792b57385eab8c3ad5c510aa26099510c3ba874,0x3c56702a2b3383157ee20abee2f55e11a6af0095576024abaf,0x55d883106c3f8c161e84cae4a215713132b851515a0881acf2,0x4259020dac808f963e440b1e01c58ef1dec6f17f63543ab110,0x13ac9710f64a859b24a3659210f2c8e0ed642c38b214]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c7 : CaseData := (![0,2,1,4,3],(.fixed 1 34993892293071537906894208210030212809982362153846863612130056700100305019812860975354860022542368770 []))
def c10 : CaseData := (![0,3,1,4,2],(.split 1 4 3 2 1 (.fixed 1 34994008762385891427043542154351916749477633569700502654365758584458917407554435146102346952117370882 []) (.split 0 3 2 1 1 (.fixed 1 34993891946775421925051587351672358605353472915046025372318635657588859237067919334740220265020784642 []) (.split 1 3 3 1 1 (.fixed 1 34994008762385891427073184929196669695506067741862726758776195700533321392103278755625557375126339586 []) (.split 0 1 1 1 1 (.fixed 1 34994009023126496397887403990109530269741172759240670110631221201875262669932535127965264933593284610 []) (.fixed 1 34994008762385891431816028904357059337717200487441702957053377082376642974285481022302016039615201282 [(65,0)]))))))
def c11 : CaseData := (![0,4,1,3,2],(.split 1 4 3 2 1 (.fixed 1 34994008762385891427043542154351916749477633569700502654365758584458917368095096393880833372391260162 []) (.split 1 3 2 1 1 (.fixed 1 34994008762385891427073184929196669695506067741862726758776195700533321391948536287603869388547325954 [(52,0)]) (.split 0 1 1 1 1 (.fixed 1 34994009023126496397887403975974753751514098122574290104687873075235271344600761006508320402280022018 []) (.fixed 1 34994008827571042669776739689786850002267834095132834848693398530828499850569499973764668847432138754 [(65,0)])))))
def c20 : CaseData := (![0,3,2,4,1],(.split 1 4 2 1 1 (.fixed 1 34994008762385891427073184929196669695506067741862726758776195700533321392103127676791593693890265090 [(77,0)]) (.split 1 3 2 1 1 (.fixed 1 34994008762385891427073184929196669695506067741862726758776195700533321392103278202223217571544748034 [(69,0)]) (.split 2 4 4 1 1 (.fixed 1 34995878097338440632388323341537014934627368351609310731738912882564124696580025053263874265690986470 [(32,0),(85,0)]) (.split 1 2 1 1 1 (.fixed 1 34994008762385891427073184929196669695506067741862726758776195700533321392103278792483016725417480194 [(55,0)]) (.fixed 1 34995344096505388453147320303759108913086446471815906496705834955967424932235188303939985792122017446 [(125,0),(267,0)]))))))
def c21 : CaseData := (![0,4,2,3,1],(.split 1 4 2 1 1 (.fixed 1 34994008762385891427073184929196669695506067741862726758776195700533321392103269347786079783246675970 [(73,0)]) (.split 1 3 2 1 1 (.fixed 1 34994008762385891427073184929196669695506067729602762431849084833666545173662865284283751995257700354 [(183,0)]) (.split 2 4 4 1 1 (.fixed 1 34995878097338440632388323341537014934626966617098245984170027392041039405968231244470548530793338854 []) (.split 1 2 1 1 1 (.fixed 1 34994008762385891427073184929196669695505666007351662011207310210010236101452648241770599824227614722 [(198,0)]) (.fixed 1 34995344096505388452435893707485038208403624629931391897140680455927492315648535974661144063769892518 []))))))
def c49 : CaseData := (![1,2,0,4,3],(.fixed 1 34993891816405119429684505501078840874783183824932546882365007451740966592657012487130880357758140418 []))
def c52 : CaseData := (![1,3,0,4,2],(.split 0 4 3 1 1 (.fixed 1 34993891946775421925051587351658555112659891787470922020332108662217024147140740304676326320115023874 []) (.split 0 3 3 1 1 (.fixed 1 34993891946775421925051587351658555112659891787470922020332108662217024147140721415210394841534169090 []) (.split 2 4 3 1 1 (.fixed 1 34993891254183189961366345690490905136825874304639912418445650013513019120973309798296776261862948866 []) (.split 2 3 3 1 1 (.fixed 1 34993891254183189961366345690546119107600450683646522855909602240469165960612265621649788107700305922 []) (.split 0 2 1 1 1 (.fixed 1 34993891938627278009753670672768464517400190425813075177830376413835068420399142576314153923972956162 []) (.fixed 1 34993891254183189961366258845540553617290327883067013721612731487624843816777839775267966178089500674 [])))))))
def c53 : CaseData := (![1,4,0,3,2],(.split 0 4 3 1 1 (.fixed 1 34993891946775421925051587351658555112659891787470922020332108662217024147140740304676326320115023874 []) (.split 0 3 3 1 1 (.fixed 1 34993891946775421925051587351548127171110841032360901178966790764454721112935383569045280234325409794 [(198,0)]) (.split 2 4 3 1 1 (.fixed 1 34993891254183189961366345690490905136825874304639912418445650013513019120973309798296776261862948866 []) (.split 2 3 4 1 1 (.fixed 1 34993891254183182190690747838668888597540399820280420722577600017929150881418224964019934575667183618 []) (.split 0 2 1 1 1 (.fixed 1 34993891906034702395990443652730087686129287922518951608247298118704241235618934005643361489121443842 []) (.fixed 1 34993891254183189961366345686073787474880126902139175236057784408479144440883770765032724704882065410 [])))))))
def cases : List CaseData := [c7,c10,c11,c20,c21,c49,c52,c53]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S5

namespace PortableK2S6
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,2,4,3]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 460 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x4a3a9c371d4c970ea408775140239db0a5ced42ee75a0373a4,0x9bac4885d61008eb041c75812e3abd065d5e58eeaf0b87556,0x2e3acf0a9d66c20eb2a017594063ac9889d6350aeb1837758a,0x43af22f9d7681ceba80775d37cbae9371d708d8eb6c24759f,0x42bb0e311d868beebfcdc75f8093af7831d7b56eebcc0d75e5,0x693b310e9d9610aec8028763e4d3b17019d8b5e6ec58007624,0x80bb43105d9f056ecec0776757dbb3a03dd9b820ecda20766a,0x23b63055dafc52ed7a8f76bc1d3b50349da6038ed1e14768e,0x21bb8f349dc59daee084176fa47bb70281db382ced9a1276c7,0xabc3b8a9e1d41ef0dc29785b0a3c2d105dd09daee74db7728,0x34c1dc065e67c40f33c24799709bc8b889e3d42cf1e62178a4,0x34c2901c21230b708d07084443d421519a1060f5080c9583dc,0x39433b15e19b0c10ca45386482bc31b1ca18b8e10b587a855c,0x13439d04e1cc45d0e6021870439437a0121bc8af0dd41c86e9,0x3bc3c90321e2cff0ef088876e1143aa8ba1d518f0e982d8742,0x1543e99121ee9110f6c7f87ae0843ce9ae1e70dd0f2c098794,0x1fc48b10a24409d10b87f883e44441a0921fdd3f0fdc2e87e4,0x2c44b010a2518af12743b893476c4991e624a0991244db8920,0x2c44cb13e26395113148089824044b919225c0bd12d4818966,0x41c4ee03a27514513981789cb5ac4e53722708ff13748389b8,0x1cc5210da28f8ab143cfc8a1c1f450d11627e86d13ec4d89de,0x26454510a29e1fd14ec1a8a6d4545360462990a714b44c8a54,0x2f45691e22b3825158e588ac606455aa022ad095155ca88aaa,0x1c459d1ae2c893d1640dc8b1859c58820e2c3971160c9e8afc,0x4c46210ba31013d17f47a8be62045c30e22e08b516c4368b5e,0x41c64e1ea32693d1914668c884c463323e3171d918a89d8c4a,0x1467abba33d1ad19d8e78ce45dc67127a3300f51958038ca4,0x33469f27a34f0f51a58838d2a7346842ea34199319fcd98cf6,0x18c6cc3623658471b1ce58d8425c6b120e3580cd1aa0568d4e,0x4f47011ea37c9071be07a8de04f46e60b636a9cb1b50c08da0,0x10478d12a3c613d1db8b88ed23fc7640e23a308b1cc8668e04,0x7f47c302e3df5f71ee84c8f723c47a003e3cf8b11e6c108f35,0x35c8060e23fd06d1fa1028fce2d47e60e23eb0811f50578f90,0x2f482e20241513d2064b8902841c8102ce4079b9202c9e900e,0x25484020241e8c920f05890680e48339624198f120c014905e,0x29c86a3b64329152184d290b821485b1324291012114a89084,0x3fc8e81de46d8dd23646b91ac3fc8cd222464889231c4c90da,0x1e49180ba48602b242e9f920e16c90331e47f05d23e88891da,0x35c9391fe49802524bea992582cc92a1364938d72478779234,0x16c95d31e4ac05f2550ad929e16c94b05a4a54ef24f84e9278,0x29c9bf1824dd0e5263457931229c9801824bd8af25b87292d2,0x384a3116e50f8e128346093bc29c9da0fe4e891b2730579390,0x2dcad321a5608b72abc6994ee4aca651ea5280cd291c7a947c,0x43cd751ba6b88bf35b09596323acb0719a5791272ba46695c0,0x3c501411671f89d38705f9c2e22cda61026ce88b362c449af4,0x34d0bf0aa85f49542d40fa13e14d0498528228f140bca8a03a,0x26524a132905843464895a1a22550d01a686402b431e5ea18e,0x20d2d625e96887b4b34a1a5901c52a51c294d899499442a4b8,0x33d33d25a9960754c9cb1a64644531a08a97f42d4bd672a5b4,0x52536a14a9ac86d4d605ba6a039d34f19e9a38f74d187ba67c,0x5253ce1069e49c34f143aa78009d3978ea9bc1c34dcc41a6de,0x1dd43a10aa188b74fec38a7f43853f20da9f88e14fa438a7be,0x4ad5ce17aae30eb57144ca93a21548b132a4108551304ca886,0xc55fb882afb8bd578469abc02555d8092aebd2b575c4fab9e,0x22587a116c34881615c45b09c545682206b3c8f159c0a8acce,0x1e591c102c8588b640839b1f22058f017ec440dd620c87b0fe,0x27592e21ec950b364946cb242]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c25 : CaseData := (![1,0,2,4,3],(.fixed 1 75153362648762662738389593564632770852031631050831968350703500396615741341342244679381632936384215548312940538 [(120,0)]))
def c28 : CaseData := (![1,0,3,4,2],(.fixed 1 75153362648762662763343284274730225408820090733846850823583988219030104085896282100872037083951178257920950266 []))
def c31 : CaseData := (![2,0,1,4,3],(.fixed 1 75153362648762662705797017943280993471736500036281917773880006097938460587273925674920772984287864962836066298 []))
def c34 : CaseData := (![3,0,1,4,2],(.fixed 1 75153362648762618445079324147567311030948582277313234445850691028065657149050976544833142409963658969798934490 [(124,0)]))
def c35 : CaseData := (![4,0,1,3,2],(.fixed 1 75153362648762484945889579090687161342091946680306071776818043553866206946234642940110534045669157509485559770 [(124,0)]))
def c42 : CaseData := (![2,0,3,4,1],(.fixed 1 75153362648727775645953757616208524465360768098796880812701258042668107507992282331092802401077336963645665242 [(173,0)]))
def c44 : CaseData := (![3,0,2,4,1],(.fixed 1 75153362648761951307648930698036113769911845452327976452673589616845816127882900171616487681858601233468321754 []))
def c45 : CaseData := (![4,0,2,3,1],(.fixed 1 75153362648761951307648930698036113769911845452327976452673589616132192281529920231087344697133853665276948442 []))
def c102 : CaseData := (![2,1,3,4,0],(.fixed 1 75153362648044259794459066389842117462376357469971623484137616116190064084883618112706862727209384601453800794 [(29,0)]))
def c104 : CaseData := (![3,1,2,4,0],(.fixed 1 75153362648044259664088763904346077581253755948987370980398245752496702462685965031004615791174473442055630170 [(193,0)]))
def c105 : CaseData := (![4,1,2,3,0],(.fixed 1 75153362648044259664088763904346077581253755948987383534601716525144606287911831505808305011160614801933282650 []))
def cases : List CaseData := [c25,c28,c31,c34,c35,c42,c44,c45,c102,c104,c105]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S6

namespace PortableK2S8
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![3,2,1,0,4]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 475 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x20ba9e0e9d4e1daea64d275300239db0a5ced42ee75a0373a4,0x11bac504dd62442eb080475820e3ac0865d5e4beeac0b87542,0x123acfa7dd67854eb3610759500baca031d64c44eb1a8f758c,0x8baf20e9d77882ebb40e75d403bae9b71d7490eeb746c75b6,0x6b3b16001d8918eec38ad761a093af7831d7b5fcebcc0d75e5,0x7dbb3a03dd9b820ecda20766a63bb20099d8f992ec5c06762d,0x2fbb50071da3c28ed1cb876886e3b430e9da01fcecec077675,0xb3b66849db1c08ed8c1576bf4fbb5f0a5daf58eed788776a4,0x20bb910f5dc79b8ee30b877162fbb7f21ddbe980eda09d76ce,0x10bc52055e1dc54f0ea0f786e14bc2d851e169daee54db7728,0x3d41bb1c20c9032f33e20799e123ccb84de45c44f1ea1678f3,0x3fc2541ee11b0b708d04584443d420d19a10612b07b86983d8,0x2bc2b834a1598990aa47885202c428b12a13e13d0978b884b2,0x4fc3550ba1a809d0cec7f86583043292d21938a70c90578646,0xf439d04e1cc45d0e6021870402437927a1ba8390dd27a86d6,0x4c3ca1de1e48af0f180c878b1143aab1e1d31970e882d8742,0x5643f20aa1f4c890f744e87b63fc3cf0421e74d70f38b48796,0x29c48c0fe24588111fc4588fa1c446d0da2358490fee6287ee,0x35c49e1fe24e8771268dc893221449827a24a9071250db8920,0x2bc4dd14e26e09f131c5e898a5cc4b924a25c15112d4818966,0x35c4ee10a27583b13a84c89d241c4e605e272cad1394ed89c2,0x3d45360162990731484408a3e33c50f3f22870e714344d89de,0x945639622ad819156a698aae4ac5553e229d8cd14dc1a8a6d,0x33460f1ea30713d1818838c0a39460215e2fe8e116c47a8b10,0x27464111231f85b18cc2e8c6442c62e3563151b118a46f8c4a,0x2bc6561de3298071948b48ca259464e3163268f51914668c88,0x16c68333e33f9df19ec028cf57bc67a3aa33b05d19c82d8ce2,0x1746c213a35b0971ac4668d6041c6a828e3539111a882c8d08,0x3046f33163780f51b984e8dc247c6d039e3661311b2c278d8e,0x7c79f1623cd8211e6a808f3410478d15e37c8a71be0b48dea,0x3dc7e61163eb0811f502b8f8605c7be9ea3df1f71ee8698f40,0x41c81027a4079ff202c4c90143fc8071ae40306d1fa1028fce,0x5cc83d24a41e03920ce4a90600a482f17a4170af2064d29028,0x76c86527a4308992174b890b821485b1fe42b9512108789080,0x72c90223e47f0f523a09e91bc1c488a11643b0a721a85790d2,0x26c9271ae49308924683c923017490c056485cb9241c989206,0x5dc9533124a782d252a57926009492f94e49792d24b0a49254,0x33498a1ea4c493d260483930016c95d0ba4ae10b2560e692a8,0x50c9cc1ae4e48ff27204e93782249ba0b64d285d2690c79340,0x76ca4215e51f0a728f44594621c4a1d14e4e907f2744a4939c,0x404a6a1e253395129947f94a0214a4c2e252589929289e948c,0x6e4a9c27a54c1072a5cd295262bca8e17a53c89529dc5894d6,0x334ae810256988b2b4452958233cabf1ae5508ff2a804c953a,0x22ccfb16e5b18e12d846696743d4b392565848eb2c1c4b95d2,0x204d9d0e26ca8e1362c449af4274d7921e6ba89d34a45f9a48,0x2550252a280e8f140704c9f06394e1c0ea70b91136e0459b3c,0xad0c797a8638f142fc2aa17d07d09f0a6824c29411469a05e,0x1b52ad13292e88549704ca37410d1922568688d343404aa190,0x3bd2db22296d07b4b3460a5922452c816e95b8e14ad838a55c,0x3a532c1de9958bf4c9c41a63c39531a18298c8454bfa16a5eb,0x23535916e9ac06d4d4049a69e23d3471429a30e14cf85ba67a,0x2fd3c02969dd8274e5e72a6fa1d537821e9b794b4dac8ea6d4,0x2654db0eea1d08550e450a7d23853df1829e70e54f3441a792,0x3c55d8092aebd51575c4fab9e2f55ce256ae30eb571442a9b8,0x54567a206b3c8bd59c44aace034d668256b3383157ee20abee,0x20d87f1cac3d8c161e870b0d21c585f132bda8855c4c4cae24,0x1b59010e6c7c88163e077b1bc4458dd0eac680e5632c88b11a,0x27596e112cb68d9648444b23a1e591c16ec858e1642838b204,0x102ccd88b666887b2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c86 : CaseData := (![3,2,1,0,4],(.fixed 1 1101206010258212084944093670953449727746100839966220156032543398140003823345591954108016920343208825291827631129283 [(14,0),(206,0)]))
def c87 : CaseData := (![4,2,1,0,3],(.fixed 1 1081966750566808159113065745328382006397614955040128064741144002521767683584631976367846802945163964682947595649731 [(214,0),(373,0)]))
def c89 : CaseData := (![4,3,1,0,2],(.fixed 1 1081966786116106698982367231677685803651230301270576698271290003252360318741341674235335708059994690311560474706627 [(349,0)]))
def c95 : CaseData := (![4,3,2,0,1],(.fixed 1 1081966750566808159113065745328382006397614955040128064741144002521767683584631976367846802945163964682947595387587 [(373,0)]))
def cases : List CaseData := [c86,c87,c89,c95]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S8

namespace PortableK2S10
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,3,2,4]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 471 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x6e3a992e1d4c0beea308775140239db0a5ced42ee75a0373a4,0x10bac2011d60838eb029f757a0cbabcb1dd5e1a4ea843a7538,0x153acd841d65402eb280c7593113ac6a15d63046eb14137589,0x1d3aef105d7683aeba80775d37fbae921dd6e8d8eb6c24759f,0x3b1231dd871a6ec341275ef063af6b41d7981aebca0a75e4,0x7bb37041d9b440ecd45f76580dbb1f325d8b80cec5ada762c,0xa3b47349da21daed0c3a768020bb3e3f5d9d80eeceafb7674,0xb3b66849db1c08ed8c1576bf4fbb5f0a5daf58eed781c768f,0x20bb910f5dc79b8ee30b877162fbb7f21ddbe980eda09d76ce,0x10bc52055e1dc54f0ea0f786e14bc2d851e169daee54db7728,0x3d41bb1c20c9032f33e20799e123ccb84de45c44f1ea1678f3,0x3d42ae1a61480e108d85b84683d420d19a10612b07b86983d8,0x17435013a19d8ff0cb06086525a432714e1920af0c8c7085ac,0xdc39d04e1cc4430e087286f402437915e1ba8390dd29f86aa,0x4c3ca1de1e48af0f180c878b1143aab1e1d305d0e882d8742,0x1743f20aa1f4c890f744e87b63fc3cf0421e74d70f38b48796,0x22c47d0e223686d11ac4e885c3fc41f22220d0490fee9f87ee,0x6e449910a24c13d12548389286dc49014e24607f122c4088fe,0x2f44c52e625c92512e0a8896a40c4b31ae24f0ff12743b8934,0x2644e920e27302f13965689ca76c4e115e26e8a713704f898e,0x20451f0da2879f914383e8a1a26c4ef1ae27708513ac1d89d4,0x7ec53b13229d03514da9e8a6c05453215e2970a714b4518a42,0x94563a322ad819156a808ab43c45572a22aa8ff1500428a78,0x26458d3722c613d1620838b0e69458315e2bf0bd15a44a8ace,0x4f45fd1ea2f9881170c458b821c45b10da2d78d716447f8b20,0x78c62a36231493b18942e8c4033460f1ea30713d1818838c0a,0x1c65220e32713d19347a8c8a3346440b631985d18c8858c5c,0x7ac67b00a33d60119e8da8cec1746720b63388f519809e8cac,0x1746c212e3588cd1ac0838d502b46a70be34205b1a0cc98cfe,0x4f46f01ea37305b1b542e8da86046d03ea3661b11b2c238d8e,0x5c47691fe3b20711d18458e643347021ea38093d1be4838df0,0x3c47a003e3cf9191e6c108f3540479a0823c68951e309e8edc,0x1c47e61163eb0811f50578f906847c302e3df5f71ee84c8f72,0x41c81027a4079ff202c4c90143fc8071ae40306d1fa1028fce,0x5cc83d24a41e03920ce4a90600a482f17a4170af2064d29028,0x76c86527a4308992174b890b821485b1fe42b9512108789080,0x35c8d61fe46a89d232444918e1c488a11643b0a721a85790d2,0x1e4918056485c5b240c2e920463c8fe15e46f0ef236cb491b2,0x2bc93004a497ca724bc96925852492a1364938d72498449234,0x5a497d1824bd8ff25e04e92d217c9540b64a99a7253c169295,0x3fc9c813a4de08926e82d934a1749a431e4d00af2604539300,0x3d4a4616e50f8e128745393a41fc9d12924e714327306b9392,0x25cae919a57410d2b045b957e3d4a981a653392b299466948e,0x2fcd2411667d8b72d8c7096c2334b3a1ea59c92b2c2475960e,0x274e1c17e70b88b3678409b3a224d7a13a6bc90f35d44e9a52,0x7d09f0a6824c29411469a05e2550252a280e8f14070459c7e,0x10d1922568688d343404aa1900ad0c797a8638f142fc2aa17d,0x1c52ae0da9568714a9470a53626525d10a92e099482c4ca374,0xb52f59de96d9114b683da59a3052c92869640b74adc70a56c,0x2dd33d25a9960ef4cac3aa64e20d31e1ca98d0c14c6422a5fd,0x52536a21a9ac8b74d6036a6a01f534f0da9a38714d1870a67c,0x20d3c90ea9e01694eec13a72f5a537d0ea9bc0834dbcb4a6d6,0x2dd3fb1c29fd0714fc836a7e21c53e91c29ef9494f38b4a79a,0x3ad5c5132a9688553704ca9b621548b132a4507750e842a872,0xc55fb882afb8f1576024abaf5455d713eae78bd573895ab8c,0x205857116c2b15159e881acf22f567112ab380d359a095acce,0x1e591c146c7c88163e05fb1a02758cb21ec3f89d61ec44b0f4,0x102ccd88b666887b2e427596e112cb68d9648444b23a]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c26 : CaseData := (![1,0,3,2,4],(.fixed 1 153914086704630938004416045215276196558411196434516745808437755709205694096961685830775985832319602676457726273523 [(121,0)]))
def c27 : CaseData := (![1,0,4,2,3],(.fixed 1 153914086704629810207432546710040156775486940347296065295878161516450041634675683183991111507220481100764212619251 []))
def c36 : CaseData := (![2,0,3,1,4],(.split 0 3 2 1 1 (.fixed 1 153914030800528659505998372401348131862052834054506928156069843884478334523553676850698613173676636662912758965443 []) (.split 0 4 2 1 1 (.fixed 1 153914030800528659505998372401348131862052834054506928156069843884478356824298865001798640040652569856268419318979 []) (.split 0 2 1 1 1 (.fixed 1 153914030800528659505998436058722392314743029943434690949137376742865670035179307033628542202422633325642439582963 []) (.split 0 1 1 1 1 (.fixed 1 153914086704557424263990527974190640353668342298329541641534445126081287592102322788062054626147653696050349860083 []) (.fixed 1 153914086704557424263990527974190640359099635356824768102585208576935831791497632863484604712402423760374430951411 []))))))
def c37 : CaseData := (![2,0,4,1,3],(.split 0 4 2 1 1 (.fixed 1 153914030800528659505998372401348131862052834054506928156069843884478356824298865001798640040652569856268419318979 []) (.split 0 2 1 1 1 (.fixed 1 153914086704629741851676431802098829228951528151575798356331560301047194904211893313439418352455310651270297674979 []) (.split 0 1 1 1 1 (.fixed 1 153914086704557424263990527974190640353668342298329541641534445126081321043220120583996766929725062668592608830707 []) (.fixed 1 153914086704557424263990527974190640359099635356824768102585208576935865242615430659419317015979832732916689790707 [])))))
def c38 : CaseData := (![3,0,2,1,4],(.split 0 3 2 1 1 (.fixed 1 153914030800528659505998372401348131862052834054506928156066778893396602745836960156644312555309399184668391761091 []) (.split 0 2 2 1 1 (.fixed 1 153914030793809425279464832454927284114967109442286466078227764571922031321929847092169725582748732069360824870083 []) (.split 0 4 2 1 1 (.fixed 1 153914030798288914763820440876042168676103997998529757072697063641722009523857472372904915752131515299874672862403 []) (.split 0 1 1 1 1 (.fixed 1 153914086704557424263990527974190640353668342298329541641534445126081287592102322788062054626147653696050349860083 []) (.fixed 1 153914086704557424263990527974190640359099635356824768102585208576935831791497632863484604712402423760374430951411 []))))))
def c39 : CaseData := (![4,0,2,1,3],(.split 0 2 2 1 1 (.fixed 1 153914030793809425279464832454927284114967109442286466078227764571739343617263484227394264978659196691903833302211 []) (.split 0 4 2 1 1 (.fixed 1 153914030798288914763820440876042168676103997998529757072697063641539321819191109508129455148041979922417681294531 []) (.split 0 3 2 1 1 (.fixed 1 153914030793809425279464832454927284114967109442286466078031605142508509843393657346293893681777026328234965984451 []) (.split 0 1 1 1 1 (.fixed 1 153914086704557424263990527974190640353668342298329541641534445125898599887435959923286594022058118318593358292211 []) (.fixed 1 153914086704557424263990527974190640359099635356824768102585208576753144086831269998709144108312888382917439383539 []))))))
def c40 : CaseData := (![3,0,4,1,2],(.split 0 4 2 1 1 (.fixed 1 153914030753494019920264102035396281253974328880382504946423139481603000568038605221294381383784971732888153867491 []) (.split 0 1 1 1 1 (.fixed 1 153914086704557424263990527974190640353668342298329541641534444938826412609825584923838076970092164450995498771699 []) (.fixed 1 153914086704557424263990527974190640357286848541240562416094883308063068399786806491186677436308741982093320251123 [(17,0)]))))
def c41 : CaseData := (![4,0,3,1,2],(.split 0 4 2 1 1 (.fixed 1 153914030753494019920264102035396281253974328880382504946423139481603000568038605221294381383784971732888153867491 []) (.split 0 3 2 1 1 (.fixed 1 153914030753494019920264102035396281253974328880382504544688628416855431682548061366816451356428619837738990552291 []) (.split 0 1 1 1 1 (.fixed 1 153914086704557424263990527974190640353668342298329541641534444938826412609825584923838076970092164450995498771699 []) (.fixed 1 153914086704557424263990527974190640359099635356824768102585208389680956809220894999260627056346934515319579731699 [])))))
def cases : List CaseData := [c26,c27,c36,c37,c38,c39,c40,c41]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S10

namespace PortableK2S12
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![2,1,0,3,4]
def data : List Entry := literalRecords PortableWeights2.ws 35 60000 33554432 456 [0xd39ce82dce6c12e7281873918139af019cd75f8e6b8027355,0x20ba9e0e9d4e1daea64d275300239db0a5ced42ee75a0373a4,0xfbac504dd62442eb080475820e3ac0865d5e474eac0d27556,0x123acf989d67854eb3610759500baca031d64c44eb1a8f758c,0x43af217dd7790eebb40e75d403bae9b71d7490eeb746c75b6,0x63bb0e305d869b8ebf0b875f6093af7831d7b5f0ebcc0d75e5,0x103b352e1d989baec8027763e71bb17019d8b5d2ec58007624,0x5c3b44371da18beed00f8767603bb3abedd9d01eecdc10766d,0xabb5f989daf852ed7a8f76bc43bb5217dda8038ed1e14768e,0x76bb820e9dbf882edf48f76d037bb67059db3424ed8e0476c6,0x7bc370a5e16c28f0b4ed772a6dbb94105dc887aee3cd27706,0x103ccf091e65c26f22e2278f50b3c79885e2902af0ee2a7875,0x2dc2342121110f508346684183d42032560f70d307b019799f,0x2642a91e21480b10a2c4a84f84f425e2e212c8ff09507b846c,0x39433b15e19b0c10ca472864e29c32415e1918af0ae0d28566,0x13c39d04e1cc4630e6021870402437927a1ba8390dd27a86d6,0x3bc3c90321e2cff0ef088876e1143aab1e1d31970e882d8742,0x1543e99121ee89d0f6c7f879e0843ce9ae1e714b0f2c098794,0x2bc49514e24a1b712405389181fc48b0921fdcc50fdcac87e4,0x4944b82a225a90312cc4289462644a10ee24d1db1264428930,0x51c4e537227093d13748389b82c44cb13e2638bd1314b98972,0x45c50d0e227e86d13ec4d89de35c4ee03a27516513981789cb,0x33453706a29b4f514d8088a643e452110228f8fb143cfc8a1c,0x39460215e2fe825158e0c8ab534c5572562aa8f51500f88a76,0x27464111231f93118ccac8c6447c62e18631513118a46f8c4a,0x3d46561de3298071948a58ca259464e3163268f51914668c88,0x72467b00a33d5c119e8e98cec65c6722ee3389111994c58cc0,0x4446a219a34f8f51a789e8d2c41c69533234205b1a0ce38cfe,0x4c46cb07e3639591b084e8d6c25c6b119a3581071aa0a38d4e,0x2bc6f914e37c0e51bd4608de62bc6e61ca37091f1b40ac8d98,0x7c47c302e3df4f51ef8fb8f7434c7a003e3cf8211e6a208f1a,0x3fc8071ae4030711fe8368fd08147e72423f308b1f58408fa8,0x2f482e16241590120a89e90325c481420e40818b203cdc9016,0x2648522a24210f12100b9907a49483c072419c9520c014905e,0x47c8fe14e4350af21a4ed90ca2bc86113242e9a521704290b6,0x35c92611248d0792460ac92180ac90b98a483931240cac9204,0x3bc93e22249e0d724e47f927009492f9d249611d24a84d924e,0x18495d0c64ae1bb2560cc92a85dc9533064a782d252aca9294,0x3949bc1824dd0cd26287a93124f498120e4c00f525e09e92dc,0x2bca3e14e51e8a727483f93a23049ce1224e60af270053937e,0x3c4a672a25328992954429498694a4b1325250af2918ed9484,0x62ca9820e54b9712a4c9e951c2f4a7912a53b8b129ac8094d4,0x3b4ad32125688d52b0467957e1c4aad1ae5508ff2a80dc9538,0x274d7117e6b612b2c2475960e334af21ea5788972ba46695d0,0x444db81166cf0813674389b2a424d8b1126bd09d35e4879aea,0x14d0498528228f140bca8a03a3c501c1327c18e538703a9c2e,0x34d0d012a86402b431e5ea18e34d0bf0aa85f49542d40fa13e,0x1ed2cd1829648914b204ca4ba21525c132925043464895a1a2,0x2fd3271de9919114c8822a5fd0b52f590696b0e54b4860a5a2,0x1b535022e9a78fb4d1c90a68c3dd33e19e99e8e94cb077a656,0x9d39797e9bc14b4dcc87a6de52d36b23a9b50d54d645ba6b0,0x26544b0eea1d08550e460a79c3953cd1069e48e54f143aa780,0x34d5d8092aebd2b575c4fab9e2f55ce256ae30eb571442a898,0x54567a206b3c8f159a0a8acce0c55fb882afb8bd57844aabc0,0x1d58881cac4188361fc72b0f630587a132b928855c4c4cae24,0x1c59020dac808f963e440b1f01c58ef1dec6f111637488b1aa,0x43d92a13ac9308964946cb24222591d0f2c8e0ed642c84b214]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 2 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 2 ref=data := by decide +kernel
def c54 : CaseData := (![2,1,0,3,4],(.fixed 1 4697013756190275657048432093428810735179126245948378511496711586588406813792285008417694471982966185890152451 [(209,0)]))
def c56 : CaseData := (![3,1,0,2,4],(.fixed 1 4697013756190275591863280850725263211594441549933243609696889053348691305227667559911120672180438959010086915 []))
def c57 : CaseData := (![4,1,0,2,3],(.fixed 1 4697013756190275591863280850725255974588864191342956719365043025165735695719171016931243119811071438639595523 []))
def cases : List CaseData := [c54,c56,c57]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 2 group :=
  literal_group features 2 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK2S12

namespace PascalMirror
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem coefficient2 : CoefficientLaw (energy features) (flow features) 2 := by
  let gs : List Group := [PortableK2S0.group,PortableK2S1.group,PortableK2S2.group,PortableK2S3.group,PortableK2S4.group,PortableK2S5.group,PortableK2S6.group,PortableK2S8.group,PortableK2S10.group,PortableK2S12.group]
  apply byMirror 2 gs (by decide +kernel)
  intro g hg
  simp only [gs,List.mem_cons,List.mem_nil_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact PortableK2S0.good
  · exact PortableK2S1.good
  · exact PortableK2S2.good
  · exact PortableK2S3.good
  · exact PortableK2S4.good
  · exact PortableK2S5.good
  · exact PortableK2S6.good
  · exact PortableK2S8.good
  · exact PortableK2S10.good
  · exact PortableK2S12.good
  · exact h.elim
end PascalMirror

namespace PortableWeights3
def ws : ℕ := 0x1f079b1c4d09e6af86188b25427898db991642ddc8894e8278436b11311e4ec2490e46c381c61eaf4a030c4592a139ac24b89aa754784a9ae01c2268bc22111f428d088abb8f44085ac381f2968680f64d25787b1a33283cffc6de1e4ec2490f1d6ea8878d8c6d83b5e5bb01a5388cd0c9cf5ac05b2159482d64a3ca160f48650af1dde18572f96102a806c161540268409f8450e04c8e1ec025afb25a128e27740946c617043bfcce4209ec12a1031db7407f0bf6603ecdd62c1f30efc00f21022307330bba039657a141c5a10100e053eae06cce1d20360f3af81a4298600d027fd00676a1f0032de96d01939eb580c36f0ae057ace5c02a804d0814bfcea80a22478c05077729827430b301322e7880946c617048e434802355a5f0114bf6340897aaa6040c5be90201d7c640ee50dfe0716840403736bc301b0c39900d1e06b00676a1f0032de96d012b9950808eb9a580452fd8d022829e8010baa2b007f8a1f4037cbef801b0c39900c39a76803024d44015755c000a66f080018909300062424c00195654000c4849800f737960127d3f703457c7081e483d742206967a140e2e2d0a85c0348570947dc3ffe40da20860721115d546a88d6cd2e447f3cb7225798cb31433434f8b1cd3f245d5b7c0631641629194e76258d5dd20747eefecd2457551a92780dbad93fa578a4a712128272353cc73ab1756d9f798e44d300c26eaac50afed56928e2eadfc75e4dc8d4f31b5a4a38b9
end PortableWeights3

namespace PortableK3S0
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![4,3,2,1,0]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 306 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x19758116757928753c7275320473b61e73b51473ad0373a4,0x175940b75931c758d38758c18758a1075891b7584047582,0x3b75da2075d40775d36475c25275b61d759f1f759b0e7595,0x762436761c70761a0f75ef0b75ed7175e60c75e50975e4,0xd766e0e766d1a766a56764018763e4f762e06762d6a762c,0x5676bc3776a419768f11768e797686217676077675807674,0x3876e03676d05376ce1376cd0f76c70476c61276bf1e76bd,0x1e785b11785a28774272773a7d772829771e6477183776fa,0x1d79971079171c78f51378f31b78a41278771f78750d786e,0x1986e93f86523286483d84684284183983dc16799f1a799e,0xb878b1c875556874c22874218873a1087311b87040486f2,0x2688d61d87f71f87d32f87ba0e879d45879c088794488792,0x45893c2e89346489326389287d89203489162d89102a88fe,0x3289b83a898e41898a3389823389724c89702c896a5e8966,0x4689de5589dc2d89d62089d44589cc1489cb5789ca7289c2,0x428a6e178a6d058a642b8a42268a3e478a1e6e8a1c278a1a,0x538c4a5b8c42428c1e558c0a0f8ac70b8ab5398aaa718a76,0x38ca4678c9c428c882f8c7e228c66368c5c5d8c54698c52,0x698d064f8cfe788cf6028cf56f8cf46a8cec228ce2488ca6,0x388da05b8d96188d8e448d62558d60428d50578d4e238d08,0xa8f7d808f740d8f3e0e8f35338f341a8f1a328df03f8de6,0x2c905c55902079901645900c268fd0818fce2a8fa8218f86,0x7290ca2d90b633908a41908433907a4c907819906711905e,0x46924e45923c4892343092301292175b92063891fc3290d4,0x6992a670929e2292961392950f925f32925e4b92584e9254,0x2f937422934a5693404293145593002292ba3692b02392a8,0x72948432947a3f93bc3293b43493a248939c409398459392,0x3d955e45954264953855952e2c94f23394d44194ca2d9498,0x42967439963258960e4495d24295c02a95a63e958226957e,0xda13e1ea09311a08a41a03a2a9b3a2f9af4379aea3d96c6,0x3da56e26a55a2da4b81ba32439a1a212a18f2ca18e1fa17d,0x28a63c3fa6321ca5fd13a5eb48a5b63fa5a229a59a40a590,0x3ea6b226a6b03da6a027a69e31a68e3da67a4ba65848a646,0x2da9b82ea8742da8623fa79c28a79210a72f37a6de59a6d4,0x15abf71aabee1dabaf41abae3aab9e39ab9c2cab8c58ab8a,0x48b1bc28b0fe3fb0f42dae2641ad045eacf22cace239acce,0x2fb2da2fb24a52b24230b2383db21626b2022bb1f22ab1e0,0x2ab33637b2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c119 : CaseData := (![4,3,2,1,0],(.fixed 1 706746005065268785219638758990021442875661928384510807657526554 []))
def cases : List CaseData := [c119]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S0

namespace PortableK3S1
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,4,3,2,1]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 302 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x19758116757928753c7275320473b61e73b51473ad0373a4,0x175940b75931c758d38758c18758a1075891b7584047582,0x3b75da2075d40775d36475c25275b61d759f1f759b0e7595,0x762436761c70761a0f75ef0b75ed7175e60c75e50975e4,0xd766e0e766d1a766a56764018763e4f762e06762d6a762c,0x5676bc3776a419768f11768e797686217676077675807674,0x3876e03676d05376ce1376cd0f76c70476c61276bf1e76bd,0x1e785b11785a28774272773a7d772829771e6477183776fa,0x1d79971079171c78f51378f31b78a41278771f78750d786e,0x2c83dc3383be4183b42d838272836e32836416799f1a799e,0x1986e95b86a23886982a849026846845842c648422558418,0x2287561c875536874c69874218873a1087311b87040486f2,0x2688d61d87f71f87d34287b00e879d55879c0887940b878b,0x45893c2e89346489326389287d89203489162d89102a88fe,0x7c89c23289b83a898e41898a3389824c89702c896a5e8966,0x278a1a4689de5589dc2d89d62089d44589cc1489cb5789ca,0x218a76428a6e178a6d058a642b8a42268a3e478a1e6e8a1c,0x538c4a5b8c42428c1e558c0a0f8ac7338ac60b8ab5398aaa,0x668ca6038ca45f8c9c3c8c7e228c66368c5c5d8c54698c52,0x578d4e238d08698d064f8cfe5c8cf6028cf56f8cf4768cec,0x338f341a8f1a498df05a8de6188d8e448d62558d60428d50,0x7390163d8fd0818fce218f860a8f7d808f740d8f3e0e8f35,0x5b92063891fc33908a4c907819906711905e39905c429020,0x32925e4b92584e925446924e45923c489234309230129217,0x2292ba3692b02392a86992a670929e2292961392950f925f,0x48939c4093984593922f937422934a569340429314559300,0x3394d44194ca2d949872948432947a3f93bc3293b43493a2,0x2a95a63e958226957e3d955e45954264953855952e2c94f2,0x289a363f9a2c3d96c642967439963258960e4495d24295c0,0x1ea09311a08a2ca03a39a0262d9d103d9b4e269b3a489af4,0x40a5903da56e26a55a1ba32412a18f41a18e1fa17d0da13e,0x48a64628a63c3fa6321ca5fd13a5eb48a5b63fa5a229a59a,0x50a6de3ca6d43ea6b226a6b03da6a027a69e35a68e4ba658,0x3aab9e39ab9c2cab8c58ab8a2da9b82ea8742da86210a72f,0x41ad045eacf22cace239acce15abf71aabee1dabaf41abae,0x3db21626b2022bb1f22ab1e048b1bc28b0fe3fb0f42dae26,0x2ab33637b2e42fb2da2fb24a52b24230b238]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c23 : CaseData := (![0,4,3,2,1],(.fixed 1 25711008708143472967187055776217161972373972649932467620917530 []))
def c101 : CaseData := (![1,4,3,2,0],(.fixed 1 25306022145511569256205044082174929096694617226896831891977502 []))
def c115 : CaseData := (![2,4,3,1,0],(.fixed 1 22085862441754579940673310084694334143880835760648877650817306 []))
def c118 : CaseData := (![3,4,2,1,0],(.fixed 1 22085812629662277654254703269831707166372281423356850714784026 []))
def cases : List CaseData := [c23,c101,c115,c118]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S1

namespace PortableK3S2
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,4,3,2]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 306 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x1675795675786475323775140473b61e73b51473ad0373a4,0xb75931c758d36758c18758a1075891b7584047582197581,0x775d37375d26475c25275b61d759f1f759b0e7595017594,0x70761a0f75ef0b75ed2175e60c75e50975e43b75da2075d4,0xe766d1a766a18763e4f762e06762d6d762c00762436761c,0x19768f11768e7c768628767c2176760776758076740d766e,0x3676d05376ce1376cd0f76c70476c61276bf1e76bd5676bc,0x11785a28774272773a7d772829771e6477183776fa3876e0,0x1079171c78f51378f31b78a41278771f78750d786e1e785b,0x3f86523286483d84684284183983dc16799f1a799e1d7997,0x1c875556874c22874218873a1087311b87040486f21986e9,0x1d87f71f87d32f87ba0e879d45879c0887944887920b878b,0x2e89346489326389287d89203489162d89102a88fe2688d6,0x3a898e41898a3389823389724c89702c896a5e896645893c,0x5589dc2d89d62089d44589cc1489cb5789ca7289c23289b8,0x98a64328a5a2b8a42268a3e2a8a1e6e8a1c278a1a4689de,0x2c8ad20f8ac70b8ab5338ab4418aaa2d8a78718a76178a6d,0x5b8c42428c1e558c0a2a8b86268b5e458b22648b18558b0e,0x38ca4558c9c428c88228c66368c5c5d8c54698c52538c4a,0x238d08698d064f8cfe7b8cf6028cf56f8cf4618cec228ce2,0x228daa518da0778d96188d8e448d62558d60428d50578d4e,0xa8f7d808f740d8f3e0e8f35338f341a8f1a428e04558df0,0x2c905c55902079901645900c268fd0818fce2a8fa8218f86,0x7290ca2d90b633908a41908433907a4c907819906711905e,0x3092301292172292065691fc4891b64591ac2f918e3290d4,0x1392950f925f32925e4b92584e925446924e45923c489234,0x2f937422934a5693403293003f92f62392a870929e229296,0x42948e3d943e3f93bc3293b43493a248939c409398459392,0x42967439963258960e4495d24295c03e95823d955e3994ca,0xda13e1ea09311a08a41a03a2a9b3a2f9af4379aea3d96c6,0x3da56e26a55a2da4b81ba32439a1a212a18f2ca18e1fa17d,0x28a63c3fa6321ca5fd13a5eb48a5b63fa5a229a59a40a590,0x3ea6b226a6b03da6a027a69e26a68e3da67a4ba65848a646,0x2da8623da7f626a7e262a79c28a79210a72f28a6de62a6d4,0x41abae3aab9e39ab9c2cab8c58ab8a2da9b82da9162ea874,0x2ab0ae41ad045eacf22cace239acce15abf71aabee1dabaf,0x2fb2da2fb24a52b24230b2382bb1f22ab1e037b0fe2fb0f4,0x2ab33637b2e4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c29 : CaseData := (![1,0,4,3,2],(.fixed 1 411376138940787985835785540082080553135754657287004268986892218 [(6,0)]))
def c43 : CaseData := (![2,0,4,3,1],(.fixed 1 411376132690933458078349449296306379521225787988096066426731962 [(9,0),(52,0)]))
def c46 : CaseData := (![3,0,4,2,1],(.fixed 1 411376132019718370111209640795046966820047028070935702234202042 [(91,0),(123,0)]))
def c47 : CaseData := (![4,0,3,2,1],(.fixed 1 411376132019718370111209651428870933099374011301392184476958634 [(4,0),(91,0)]))
def c103 : CaseData := (![2,1,4,3,0],(.fixed 1 411376132690933458077467256231457989147503758346113770504857770 [(25,0)]))
def c106 : CaseData := (![3,1,4,2,0],(.fixed 1 411376131923937398795059032156302728783220651769418408704616618 []))
def c107 : CaseData := (![4,1,3,2,0],(.fixed 1 411376131923937398806209404778933376212559531883613712169838762 []))
def c116 : CaseData := (![3,2,4,1,0],(.fixed 1 353110093727621950433789959894056932808444521644582275091277866 []))
def c117 : CaseData := (![4,2,3,1,0],(.fixed 1 404531326506192715916037222181544378443713316697817246793803818 []))
def cases : List CaseData := [c29,c43,c46,c47,c103,c106,c107,c116,c117]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S2

namespace PortableK3S3
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,1,4,3,2]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 308 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x1675795675786475323775140473b61e73b51473ad0373a4,0xb75931c758d36758c18758a1075891b7584047582197581,0x775d37375d26475c25275b61d759f1f759b0e7595017594,0x70761a0f75ef0b75ed2175e60c75e50975e43b75da2075d4,0xe766d1a766a18763e4f762e06762d6d762c00762436761c,0x19768f11768e7c768628767c2176760776758076740d766e,0x3676d05376ce1376cd0f76c70476c61276bf1e76bd5676bc,0x11785a28774272773a7d772829771e6477183776fa3876e0,0x1079171c78f51378f31b78a41278771f78750d786e1e785b,0x3383be4183b42d838272836e32836416799f1a799e1d7997,0x5b86a23886982a849026846845842c6484225584182c83dc,0x1c875536874c69874218873a1087311b87040486f21986e9,0x1d87f71f87d34287b00e879d55879c0887940b878b228756,0x2e89346489326389287d89203489162d89102a88fe2688d6,0x3289b83a898e41898a3389824c89702c896a5e896645893c,0x4689de5589dc2d89d62089d44589cc1489cb5789ca7c89c2,0x178a6d098a64328a5a2b8a42268a3e2a8a1e6e8a1c278a1a,0x2c8ad20f8ac7338ac60b8ab5338ab4418aaa2d8a78218a76,0x5b8c42428c1e558c0a2a8b86268b5e458b22648b18558b0e,0x38ca4458c9c2f8c7e228c66368c5c5d8c54698c52538c4a,0x238d08698d064f8cfe748cf6028cf56f8cf46d8cec488ca6,0x228daa368da0698d96188d8e448d62558d60428d50578d4e,0x808f740d8f3e0e8f35338f341a8f1a428e04638df03f8de6,0x11905e39905c4290207390163d8fd0818fce218f860a8f7d,0x2292065691fc4891b64591ac2f918e33908a4c9078199067,0x32925e4b92584e925446924e45923c489234309230129217,0x5693403293003f92f62392a870929e2292961392950f925f,0x3f93bc3293b43493a248939c4093984593922f937422934a,0x58960e4495d24295c03e95823d955e3994ca42948e3d943e,0x3d9b4e269b3a489af4289a363f9a2c3d96c6429674399632,0x41a18e1fa17d0da13e1ea09311a08a2ca03a39a0262d9d10,0x48a5b63fa5a229a59a40a5903da56e26a55a1ba32412a18f,0x27a69e2aa68e4ba65848a64628a63c3fa6321ca5fd13a5eb,0x26a7e248a79c10a72f3ba6de4ea6d43ea6b226a6b03da6a0,0x39ab9c2cab8c58ab8a2da9b82da9162ea8742da8623da7f6,0x5eacf22cace239acce15abf71aabee1dabaf41abae3aab9e,0x52b24230b2382bb1f22ab1e037b0fe2fb0f42ab0ae41ad04,0x2ab33637b2e42fb2da2fb24a]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c5 : CaseData := (![0,1,4,3,2],(.fixed 1 822752278660596170288559602671246170242810735729768120780290218 []))
def c19 : CaseData := (![0,2,4,3,1],(.fixed 1 822752278660597083727082912553308117092301428855181450877151402 []))
def c22 : CaseData := (![0,3,4,2,1],(.fixed 1 822752278660597077839337730914419817006145919148976950272927786 []))
def cases : List CaseData := [c5,c19,c22]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S3

namespace PortableK3S4
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![2,1,0,4,3]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 294 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x19758116757928753c7275320473b61e73b51473ad0373a4,0x175940b75931c758d38758c18758a1075891b7584047582,0x5075da2075d40775d36475c25275b61d759f1f759b0e7595,0x36761c70761a6475f80f75ef0b75ed7175e60c75e50575e4,0xe766d1a766a65764018763e4f762e06762d75762c007624,0x3776a419768f11768e7976862176760776758076740d766e,0x3876e05376ce1376cd0f76c70476c61276bf1e76bd3876bc,0x1e785b11785a28774272773a7d772829771e7277042876fa,0x1d79971079171c78f51378f31b78a41278771f78750d786e,0x1986e93f86523286483d84684284183983dc16799f1a799e,0xb878b1c875556874c22874218873a1087311b87040486f2,0x2d89101d87f71f87d32f87ba0e879d45879c088794488792,0x2c896a5e89662d89462e89347289324989287d8920348916,0x5789ca6489c25589b83a898e41898a3389823389724c8970,0x6e8a1c278a1a2689f64689de5589dc2089d45f89cc1489cb,0x398aaa718a76428a6e178a6d058a642b8a42268a3e548a1e,0x2f8c7e5b8c66388c5c5d8c54538c4a5b8c420f8ac70b8ab5,0x28cf56f8cf4688cec6b8ce2488ca6038ca4678c9c428c88,0x428d50578d4e428d3e558d2a238d08698d064f8cfe6c8cf6,0x1a8f1a328df03f8de6388da05b8d96188d8e448d62558d60,0x268fd0818fce2a8fa8718f860a8f7d808f740d8f3e0e8f35,0x4c907819906711905e2c905c33905455902064901645900c,0x5b92063891fc3290d47290ca2d90b633908a41908433907a,0xf925f4b92583c925446924e45923c489234309230129217,0x6592b02392a86992a670929e22929613929548927c459272,0x3293b43493a240939832937e3f93744293145593002492ba,0x55952e2c94f23394d44194ca2d949872948432947a3f93bc,0x4495d24295c04795a63e958226957e3d955e459542649538,0x11a08a41a03a2a9b3a2f9af4379aea39963258960e4295e4,0x2da4b81ba32439a1a212a18f2ca18e1fa17d0da13e1ea093,0x4ba65866a6461ca5fd13a5eb28a5ac5aa5a229a59a40a590,0x37a6de59a6d43ea6b226a6b03da6a027a69e4da68e43a67a,0x2cab8c58ab8a2da8982ea8742da8623fa79c28a79210a72f,0x41acce15abf71aabee2cabc21dabaf39abae3aab9e39ab9c,0x2bb1f22ab1e048b1bc28b0fe3fb0f42dae2641ad045eacf2,0x37b2543cb24a52b24230b23847b21626b202]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c55 : CaseData := (![2,1,0,4,3],(.fixed 1 401035717020294078600145437621634329208751357839037259839490 []))
def c58 : CaseData := (![3,1,0,4,2],(.fixed 1 401041846979073518397428461561552030285344534283043402153474 []))
def c59 : CaseData := (![4,1,0,3,2],(.fixed 1 401035716529229525669368403636073053410236100903065477969922 [(112,0),(141,0)]))
def c68 : CaseData := (![3,2,0,4,1],(.fixed 1 401035716915065962454566177299955104053470660522444914158082 []))
def c69 : CaseData := (![4,2,0,3,1],(.fixed 1 393973977076919498659678220312957092875201327503482105620482 []))
def c71 : CaseData := (![4,3,0,2,1],(.fixed 1 393973977076919498659676891084961307959328423696421825275906 []))
def c110 : CaseData := (![3,2,1,4,0],(.fixed 1 269216578607073132754799872756368845164901524644421645003586 []))
def c111 : CaseData := (![4,2,1,3,0],(.fixed 1 269216578607073132754799872756368845089343660918507321584450 []))
def c113 : CaseData := (![4,3,1,2,0],(.fixed 1 269216578607073132754798543528373060173470757111447041239874 []))
def cases : List CaseData := [c55,c58,c59,c68,c69,c71,c110,c111,c113]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S4

namespace PortableK3S5
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![0,2,1,4,3]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 291 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x19758116757928753c7275320473b61e73b51473ad0373a4,0x175940b75931c758d38758c18758a1075891b7584047582,0x5075da2075d40775d36475c25275b61d759f1f759b0e7595,0x36761c70761a6475f80f75ef0b75ed7175e60c75e50575e4,0xe766d1a766a65764018763e4f762e06762d75762c007624,0x3776a419768f11768e7976862176760776758076740d766e,0x3876e05376ce1376cd0f76c70476c61276bf1e76bd3876bc,0x1e785b11785a28774272773a7d772829771e7277042876fa,0x1d79971079171c78f51378f31b78a41278771f78750d786e,0x2c83dc3383be4183b42d838272836e32836416799f1a799e,0x1986e95b86a23886982a849026846845842c648422558418,0x2287561c875536874c69874218873a1087311b87040486f2,0x2d89101d87f71f87d34287b00e879d55879c0887940b878b,0x2c896a5e89662d89462e89347289324989287d8920348916,0x1489cb5789ca7989c25589b83a898e41898a3389824c8970,0x548a1e6e8a1c278a1a2689f64689de5589dc2089d45f89cc,0xb8ab5398aaa218a76428a6e178a6d058a642b8a42268a3e,0x3c8c7e5b8c66388c5c5d8c54538c4a5b8c420f8ac7338ac6,0x258cf6028cf56f8cf4758cec698ce2668ca6038ca45f8c9c,0x558d60428d50578d4e428d3e558d2a238d08698d064f8cfe,0x808f740d8f3e0e8f351a8f1a498df05a8de6188d8e448d62,0x11905e39905c3390544290203d8fd0818fce718f860a8f7d,0x4892343092301292175b92063891fc33908a4c9078199067,0x13929548927c4592720f925f4b92583c925446924e45923c,0x4293145593002492ba6592b02392a86992a670929e229296,0x72948432947a3f93bc3293b43493a240939832937e3f9374,0x3d955e45954264953855952e2c94f23394d44194ca2d9498,0x39963258960e4295e44495d24295c04795a63e958226957e,0x2ca03a39a0262d9d103d9b4e269b3a489af4289a363f9a2c,0x40a5901ba32412a18f41a18e1fa17d0da13e1ea09311a08a,0x26a67a4ba65866a6461ca5fd13a5eb28a5ac5aa5a229a59a,0x10a72f50a6de3ca6d43ea6b226a6b03da6a027a69e54a68e,0x39abae3aab9e39ab9c2cab8c58ab8a2da8982ea8742da862,0x2dae2641ad045eacf241acce15abf71aabee2cabc21dabaf,0x30b23847b21626b2022bb1f22ab1e048b1bc28b0fe3fb0f4,0x37b2543cb24a52b242]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c7 : CaseData := (![0,2,1,4,3],(.fixed 1 25065486588982339742868117878029287254081322102532243191810 []))
def c10 : CaseData := (![0,3,1,4,2],(.split 1 4 3 2 1 (.fixed 1 25071375622128447678827094175860566352567331482105966226178 [(152,0)]) (.split 0 3 2 1 1 (.fixed 1 25065235163921247732759284087241937884863097382673485654018 []) (.split 1 3 3 1 1 (.fixed 1 25071375622134156669597918015384799496445129462102278268930 [(39,0)]) (.split 0 4 4 1 1 (.fixed 1 25065235163921247732759284087241937884862520921921182230530 []) (.split 0 1 1 1 1 (.fixed 1 25071375622134157363773946452969626349115292627037467961346 [(177,0)]) (.fixed 1 25071567184076764902982953873395685577386081532153776039938 [(39,0)])))))))
def c11 : CaseData := (![0,4,1,3,2],(.split 1 4 3 2 1 (.fixed 1 25071375622134156669597918015384799496445129462652034050818 []) (.split 1 3 2 1 1 (.fixed 1 25071375622134156669597918015384799496445128336751590337026 []) (.split 0 4 4 1 1 (.fixed 1 25065235163921247732759284087241937884862520921921182230530 []) (.split 0 1 1 1 1 (.fixed 1 25071375622134157363773946452969626349115292627037467961346 [(177,0)]) (.fixed 1 25071567184076764902982953873395685567941348566964241426434 [(73,0)]))))))
def c20 : CaseData := (![0,3,2,4,1],(.split 1 4 2 1 1 (.fixed 1 25071375622134156669597918015384799496445126084952313522946 []) (.split 1 3 2 1 1 (.fixed 1 25071375622134156669597918015384799496445129427467125025602 []) (.split 2 4 4 1 1 (.fixed 1 25108406941078362047204432192138715251822542931946864012122 [(94,0)]) (.split 1 2 1 1 1 (.fixed 1 25071375622134156669597918015384797078593490233393684572994 [(81,0)]) (.fixed 1 25096099086277111654521099589870327763639601632797341674330 [(175,0)]))))))
def c21 : CaseData := (![0,4,2,3,1],(.split 1 4 2 1 1 (.fixed 1 25071375622134156669597918015384799496445129427467661961986 []) (.split 1 3 2 1 1 (.fixed 1 25071375622134156669597918015384799496445129427467661896450 []) (.split 2 4 4 1 1 (.fixed 1 25108406941078362047204432192138715251822542931946864012122 [(94,0)]) (.split 1 2 1 1 1 (.fixed 1 25071375622134156669597918015384797078593490233393684572930 [(81,0)]) (.fixed 1 25096099086265693672979451951386680702076812450804485221194 [(175,0)]))))))
def c49 : CaseData := (![1,2,0,4,3],(.fixed 1 25064732313799065563677659454442321532240772907701041625090 []))
def c52 : CaseData := (![1,3,0,4,2],(.split 0 4 3 1 1 (.fixed 1 25065235163921247732759284087004253397319727909140550379522 []) (.split 0 3 3 1 1 (.fixed 1 25065235163921247732759284087004253397319727909140550379522 []) (.split 2 4 3 1 1 (.fixed 1 25064732313799065563677659454442321532240772907701041620994 []) (.split 2 3 3 1 1 (.fixed 1 25064732313799065563677659454442321532240772907701041620994 []) (.split 0 2 1 1 1 (.fixed 1 25065211218655585631272219465034713289947514443602189084674 []) (.fixed 1 25064732313798351939831332435986085063043702675145295390722 [])))))))
def c53 : CaseData := (![1,4,0,3,2],(.split 0 4 3 1 1 (.fixed 1 25065235163921247732759284087004253397319727909140550379522 []) (.split 0 3 3 1 1 (.fixed 1 25065235163921247645646998155244006750695828406607888246786 []) (.split 2 4 3 1 1 (.fixed 1 25064732313799065563677659454442321532240772907701041618946 []) (.split 2 3 4 1 1 (.fixed 1 25064732313799065563677680223629753253644307568138160957442 []) (.split 0 2 1 1 1 (.fixed 1 25065211218655585653050290947974774951603642441626980182018 []) (.fixed 1 25064732313799064866779397961844641033332379307631542528002 [])))))))
def cases : List CaseData := [c7,c10,c11,c20,c21,c49,c52,c53]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S5

namespace PortableK3S6
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,2,4,3]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 299 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x1675795675786475323775140473b61e73b51473ad0373a4,0xb75931c758d36758c18758a1075891b7584047582197581,0x775d37375d26475c25275b61d759f1f759b0e7595017594,0x6475f80f75ef0b75ed2175e60c75e50575e45075da2075d4,0x36764018763e4f762e06762d76762c00762436761c70761a,0x7c768628767c2176760776758076740d766e0e766d1a766a,0x1376cd0f76c70476c61276bf1e76bd3876bc19768f11768e,0x28774272773a7d772829771e7277042876fa3876e05376ce,0x1c78f51378f31b78a41278771f78750d786e1e785b11785a,0x3286483d84684284183983dc16799f1a799e1d7997107917,0x56874c22874218873a1087311b87040486f21986e93f8652,0x1f87d32f87ba0e879d45879c0887944887920b878b1c8755,0x2d89462e89347289324989287d89203489162d89101d87f7,0x5589b83a898e41898a3389823389724c89702c896a5e8966,0x2689f64689de5589dc2089d45f89cc1489cb5789ca6489c2,0x178a6d098a64328a5a2b8a42268a3e358a1e6e8a1c278a1a,0x558b0e2c8ad20f8ac70b8ab5338ab4418aaa2d8a78718a76,0x388c5c5d8c54538c4a5b8c422a8b86268b5e458b22648b18,0x28cf56f8cf4608cec6b8ce2038ca4558c9c428c885b8c66,0x428d50578d4e428d3e558d2a238d08698d064f8cfe788cf6,0x428e04558df0228daa518da0778d96188d8e448d62558d60,0x818fce2a8fa8718f860a8f7d808f740d8f3e0e8f351a8f1a,0x19906711905e2c905c33905455902064901645900c268fd0,0x2f918e3290d47290ca2d90b633908a41908433907a4c9078,0x45923c4892343092301292172292065691fc4891b64591ac,0x22929613929548927c4592720f925f4b92583c925446924e,0x32937e3f93743293003f92f62292ba5692b02392a870929e,0x3d955e3994ca42948e3d943e3f93bc3293b43493a2409398,0x379aea39963258960e4295e44495d24295c03d95a63e9582,0x2ca18e1fa17d0da13e1ea09311a08a41a03a2a9b3a2f9af4,0x28a5ac5aa5a229a59a40a5902da4b81ba32439a1a212a18f,0x3da6a027a69e43a68e43a67a4ba65866a6461ca5fd13a5eb,0x26a7e262a79c28a79210a72f28a6de62a6d43ea6b226a6b0,0x39ab9c2cab8c58ab8a2da9162da8982ea8742da8623da7f6,0x5eacf241acce15abf71aabee2cabc21dabaf39abae3aab9e,0x30b2382ab2162bb1f22ab1e037b0fe2fb0f42ab0ae41ad04,0x37b2543cb24a52b242]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c25 : CaseData := (![1,0,2,4,3],(.fixed 1 6427752176825527702355281644501416101587413944007787477467134 []))
def c28 : CaseData := (![1,0,3,4,2],(.fixed 1 6427752177033060934856269858886339347946462928387801383698430 []))
def c31 : CaseData := (![2,0,1,4,3],(.fixed 1 6427752176802143676157987197810157141392754594108548266852350 []))
def c34 : CaseData := (![3,0,1,4,2],(.fixed 1 6427752173060699484590875727208723794949289129475445211791358 []))
def c35 : CaseData := (![4,0,1,3,2],(.fixed 1 6427752161088078071576119021284137635666092075537012422082558 []))
def c42 : CaseData := (![2,0,3,4,1],(.fixed 1 6427751969549519489537306151758354162396967943073758334287290 [(38,0)]))
def c44 : CaseData := (![3,0,2,4,1],(.fixed 1 6427751969526135463340011705067095204771275959864402212945338 []))
def c45 : CaseData := (![4,0,2,3,1],(.fixed 1 6427751969526135463340011705067095195099871708772785842945466 []))
def c102 : CaseData := (![2,1,3,4,0],(.fixed 1 6427751969526135463296364998018843697801451467239676978451626 []))
def c104 : CaseData := (![3,1,2,4,0],(.fixed 1 6427751969526135456850055837445992677659149089992494824084650 []))
def c105 : CaseData := (![4,1,2,3,0],(.fixed 1 6427751969526135457721178697128678507319711595731838507209898 [(110,0)]))
def cases : List CaseData := [c25,c28,c31,c34,c35,c42,c44,c45,c102,c104,c105]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S6

namespace PortableK3S8
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![3,2,1,0,4]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 301 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x19758116757928753c7275320473b61e73b51473ad0373a4,0x175940b75931c758d38758c18758a1075891b7584047582,0x2075d40775d36475d23775ba5275b61d759f1f759b0e7595,0x56761c70761a0f75ef0b75ed7175e60c75e50975e42875da,0xe766d1a766a56764018763e4f762e06762d60762c007624,0x3776a419768f11768e6476867176760776758076740d766e,0x5176d05376ce1376cd0f76c70476c61276bf1e76bd5676bc,0x1e785b11785a72772a7d772828772229771e6477183776fa,0x1d79971079171c78f51378f31b78a41278771f78750d786e,0x1986e93f86523286483d84684284183983dc16799f1a799e,0xb878b1c875556874c22874218873a1087311b87040486f2,0x2688d61d87f71f87d32f87ba0e879d45879c088794488792,0x2e89346489322d89305589287d89203289183489162a88fe,0x3289b83a898e2c898a4a89724c897041896a5e896645893c,0x4689de4589dc2d89d62089d45589cc1489cb5789ca7289c2,0x428a6e178a6d058a642b8a422a8a3e438a1e6e8a1c278a1a,0x778c52538c4a428c1e558c0a0f8ac70b8ab5398aaa718a76,0x488ca6038ca4678c9c428c882f8c7e228c66368c5c5d8c54,0x238d08228d064f8cfe7e8cf6028cf56f8cf46a8cec228ce2,0x3f8de6388da05b8d96188d8e448d62428d60558d50578d4e,0x218f860a8f7d808f740d8f3e0e8f35338f341a8f1a328df0,0x11905e2c905c55902079901645900c268fd0818fce2a8fa8,0x3891fc3290d47290ca2d90b64190844a907a4c9078199067,0x4b925862925446924e45924c2f92343092301292175b9206,0x2292ba3692b02392a86b92a670929e1392950f925f32925e,0x62939c4093984593922f937422934a569340429314559300,0x2c94f23394d44194ca2d949872948432947a3293a43493a2,0x4495d24295d02a95a63e958243957e45954264953855952e,0x41a03a2a9b3a2f9af4379aea3d96c642967439961258960e,0x1ba32439a1a212a18f2ca18e1fa17d0da13e1ea09311a08a,0x13a5eb48a5b629a59a3fa59240a5903da56e26a55a2da4b8,0x27a69e31a68e3da67a4ba65848a65628a63c3fa6321ca5fd,0x3fa79c28a79210a72f37a6de59a6d43ea6b23da6b026a6a0,0x41abae3aab9e2cab9c39ab8c58ab8a2da9b82ea8742da872,0x2dae2641acf45eacf22cace239acce15abf71aabee1dabaf,0x30b2383db21626b2022bb1f22ab1f048b1bc28b0fe3fb0f4,0x2ab33637b2e42fb2da52b2422fb23a]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c86 : CaseData := (![3,2,1,0,4],(.fixed 1 630162786574688537326584090388476200523825167400154445541891 []))
def c87 : CaseData := (![4,2,1,0,3],(.fixed 1 630162786574688537326584007311726459130879832453696479195651 []))
def c89 : CaseData := (![4,3,1,0,2],(.fixed 1 630162786574688537326584007311726459130879832453696479191555 []))
def c95 : CaseData := (![4,3,2,0,1],(.fixed 1 630162786574688537326584007311726459140324709534623845474843 []))
def cases : List CaseData := [c86,c87,c89,c95]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S8

namespace PortableK3S10
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![1,0,3,2,4]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 302 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x1675795675786475323775140473b61e73b51473ad0373a4,0xb75931c758d36758c18758a1075891b7584047582197581,0x775d37975d23775ba5275b61d759f1f759b0e7595017594,0x70761a0f75ef0b75ed2175e60c75e50975e42875da2075d4,0xe766d1a766a18763e4f762e06762d61762c00762456761c,0x19768f11768e72768628767c7176760776758076740d766e,0x5176d05376ce1376cd0f76c70476c61276bf1e76bd5676bc,0x1e785b11785a72772a7d772828772229771e6477183776fa,0x1d79971079171c78f51378f31b78a41278771f78750d786e,0x1986e93f86523286483d84684284183983dc16799f1a799e,0xb878b1c875556874c22874218873a1087311b87040486f2,0x2688d61d87f71f87d32f87ba0e879d45879c088794488792,0x2e89346489322d89305589287d89203289183489162a88fe,0x3289b83a898e2c898a4a89724c897041896a5e896645893c,0x4689de4589dc2d89d62089d45589cc1489cb5789ca7289c2,0x178a6d098a64328a5a2b8a422a8a3e268a1e6e8a1c278a1a,0x558b0e2c8ad20f8ac70b8ab5338ab4418aaa2d8a78718a76,0x778c52538c4a428c1e558c0a2a8b86268b5e458b22648b18,0x618cec228ce2038ca4558c9c428c88228c66368c5c5d8c54,0x558d50578d4e238d08228d064f8cfe7f8cf6028cf56f8cf4,0x428e04558df0228daa518da0778d96188d8e448d62428d60,0x2a8fa8218f860a8f7d808f740d8f3e0e8f35338f341a8f1a,0x19906711905e2c905c55902079901645900c268fd0818fce,0x4591ac2f918e3290d47290ca2d90b64190844a907a4c9078,0x46924e45924c2f92343092301292172292065691fc4891b6,0x2392a82292a670929e1392950f925f32925e4b9258629254,0x62939c4093984593922f937422934a5693403293003f92f6,0x4295d03e95823d957e3994ca42948e3d943e3293a43493a2,0x2a9b3a2f9af4379aea3d96c642967439961258960e4495d2,0x39a1a212a18f2ca18e1fa17d0da13e1ea09311a08a41a03a,0x48a5b629a59a3fa59240a5903da56e26a55a2da4b81ba324,0x26a68e3da67a4ba65848a65628a63c3fa6321ca5fd13a5eb,0x28a79210a72f28a6de62a6d43ea6b23da6b026a6a027a69e,0x58ab8a2da9b82da9162ea8742da8723da7f626a7e262a79c,0x39acce15abf71aabee1dabaf41abae3aab9e2cab9c39ab8c,0x2bb1f22ab1f037b0fe2fb0f42ab0ae41acf45eacf22cace2,0x2ab33637b2e42fb2da52b2422fb23a30b238]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c26 : CaseData := (![1,0,3,2,4],(.fixed 1 51422017415483137874982895722285598964747044295473929528541115 [(2,0)]))
def c27 : CaseData := (![1,0,4,2,3],(.fixed 1 51422017367598498229473192510260069105630738216094918833602491 [(2,0)]))
def c36 : CaseData := (![2,0,3,1,4],(.split 0 3 2 1 1 (.fixed 1 51420300875204653391840219190612332009854165985357014624891683 []) (.split 0 4 2 1 1 (.fixed 1 51420297810213571660062502473918277709235798747878770257687075 []) (.split 0 2 1 1 1 (.fixed 1 51422017367581508272939212705381085521897619833281209217839915 []) (.split 0 1 1 1 1 (.fixed 1 51422017270209875124247581450688413974322606639629735124792107 []) (.fixed 1 51422017270209875124291145652829185289419232007869983390433083 []))))))
def c37 : CaseData := (![2,0,4,1,3],(.split 0 4 2 1 1 (.fixed 1 51421968327724200564452189094580169842344513650529820177330723 []) (.split 0 2 1 1 1 (.fixed 1 51422017367593200285994303785030668131504578012477865858954027 []) (.split 0 1 1 1 1 (.fixed 1 51422017270209875124247581450688413975531532459244364299498283 []) (.fixed 1 51422017367580960209825221675231483585528423634592270940897083 [])))))
def c38 : CaseData := (![3,0,2,1,4],(.split 0 3 2 1 1 (.fixed 1 51420300875204653391840219190612332009854165985357014624891683 []) (.split 0 4 2 1 1 (.fixed 1 51420297810213571660062502473918277709235798747878770257687075 []) (.split 0 2 2 1 1 (.fixed 1 51420291680231408196507069040530169107998842911993397008659235 []) (.split 0 1 1 1 1 (.fixed 1 51422017270209875124247581450688413974322606639629735124792107 []) (.fixed 1 51422017270209875124291145652829185289419232007869983390433083 []))))))
def c39 : CaseData := (![4,0,2,1,3],(.split 0 4 2 1 1 (.fixed 1 51420297810213571660062502473918277554493293837206235895296547 []) (.split 0 2 2 1 1 (.fixed 1 51420291680231408196507069040530168953256338001320862646268707 []) (.split 0 3 2 1 1 (.fixed 1 51420291680231408196507069040530168953256485575273452322681379 []) (.split 0 1 1 1 1 (.fixed 1 51422017270209875124247581450688413819580101728957200762401579 []) (.fixed 1 51422017270209875124291145652829185134676727097197449028042555 []))))))
def c40 : CaseData := (![3,0,4,1,2],(.split 0 4 2 1 1 (.fixed 1 51421965262639582727885294591121079557689799386869261951283243 []) (.split 0 1 1 1 1 (.fixed 1 51422017270209875124247581450688334592626513284234236393157419 []) (.fixed 1 51422017270209875124291145652829105907723138652474484658797355 [(10,0)]))))
def c41 : CaseData := (![4,0,3,1,2],(.split 0 4 2 1 1 (.fixed 1 51421867087143265244911267958790239327747948381603947869876259 []) (.split 0 3 2 1 1 (.fixed 1 51421867085646687579434795969814977628605403274464621724694563 []) (.split 0 1 1 1 1 (.fixed 1 51422017270209875124247581450688334591417587464619607218451243 []) (.fixed 1 51422017270209875124291145652829105907723138652474484658797355 [(10,0)])))))
def cases : List CaseData := [c26,c27,c36,c37,c38,c39,c40,c41]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S10

namespace PortableK3S12
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
def ref : Rank := ![2,1,0,3,4]
def data : List Entry := literalRecords PortableWeights3.ws 33 800 16777216 295 [0x17739d0a739b08739415739181735e06735d6e735c027355,0x19758116757928753c7275320473b61e73b51473ad0373a4,0x175940b75931c758d38758c18758a1075891b7584047582,0x2075d40775d36475d23775ba5275b61d759f1f759b0e7595,0x70761a6475f80f75ef0b75ed7175e60c75e50575e43775da,0x1a766a65764018763e4f762e06762d68762c00762456761c,0x19768f11768e6476867176760776758076740d766e0e766d,0x5376ce1376cd0f76c70476c61276bf1e76bd3876bc3776a4,0x11785a72772a7d772828772229771e7277042876fa3876d0,0x1079171c78f51378f31b78a41278771f78750d786e1e785b,0x3f86523286483d84684284183983dc16799f1a799e1d7997,0x1c875556874c22874218873a1087311b87040486f21986e9,0x1d87f71f87d32f87ba0e879d45879c0887944887920b878b,0x2d89462e89347289322d89303289287d8920328918348916,0x6489c25589b83a898e2c898a4a89724c897041896a5e8966,0x278a1a2689f64689de4589dc2089d46789cc1489cb5789ca,0x718a76428a6e178a6d058a642b8a422a8a3e4d8a1e6e8a1c,0x5b8c66388c5c5d8c545b8c52538c4a0f8ac70b8ab5398aaa,0x6f8cf4688cec6b8ce2488ca6038ca4678c9c428c882f8c7e,0x578d4e428d3e558d2a238d08228d064f8cfe7a8cf6028cf5,0x328df03f8de6388da05b8d96188d8e448d62428d60558d50,0x818fce2a8fa8718f860a8f7d808f740d8f3e0e8f351a8f1a,0x19906711905e2c905c33905455902064901645900c268fd0,0x5b92063891fc3290d47290ca2d90b64190844a907a4c9078,0xf925f4b925859925446924e45924c2f9234309230129217,0x2492ba6592b02392a86b92a670929e13929548927c459272,0x3293a43493a23f939c40939832937e3f9374429314559300,0x64953855952e2c94f23394d44194ca2d949872948432947a,0x58960e4295e44495d24295d04795a63e958243957e459542,0xda13e1ea09311a08a41a03a2a9b3a2f9af4379aea399612,0x3fa59240a5902da4b81ba32439a1a212a18f2ca18e1fa17d,0x4ba65848a65648a6461ca5fd13a5eb28a5ac3fa5a229a59a,0x37a6de59a6d43ea6b23da6b026a6a027a69e4da68e43a67a,0x39ab8c58ab8a2da8982ea8742da8723fa79c28a79210a72f,0x41acce15abf71aabee2cabc21dabaf39abae3aab9e2cab9c,0x2bb1f22ab1f048b1bc28b0fe3fb0f42dae2641acf45eacf2,0x37b2542fb24a52b2422fb23a30b23847b21626b202]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem aligned : valid features 3 ref=true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem table_eq : table features 3 ref=data := by decide +kernel
def c54 : CaseData := (![2,1,0,3,4],(.fixed 1 1605540456122831405597966163045021794050938364711407177424899 [(141,0)]))
def c56 : CaseData := (![3,1,0,2,4],(.fixed 1 1605540456122831405597966163045021793748706909807749883748355 [(118,0)]))
def c57 : CaseData := (![4,1,0,2,3],(.fixed 1 1605540456122831405597966163045021793144244000000435296399363 [(118,0)]))
def cases : List CaseData := [c54,c56,c57]
def group : Group := (ref,cases)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
private theorem pass : literalCheck data cases=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [cases,List.mem_cons,List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | h <;> first | exact h.elim | decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem good : GoodGroup features 3 group :=
  literal_group features 3 ref data cases aligned table_eq (by decide +kernel) pass
end PortableK3S12

namespace PascalMirror
open PascalCone PascalWindow PascalForms PascalKeys PascalCases PascalCertificate
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem coefficient3 : CoefficientLaw (energy features) (flow features) 3 := by
  let gs : List Group := [PortableK3S0.group,PortableK3S1.group,PortableK3S2.group,PortableK3S3.group,PortableK3S4.group,PortableK3S5.group,PortableK3S6.group,PortableK3S8.group,PortableK3S10.group,PortableK3S12.group]
  apply byMirror 3 gs (by decide +kernel)
  intro g hg
  simp only [gs,List.mem_cons,List.mem_nil_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact PortableK3S0.good
  · exact PortableK3S1.good
  · exact PortableK3S2.good
  · exact PortableK3S3.good
  · exact PortableK3S4.good
  · exact PortableK3S5.good
  · exact PortableK3S6.good
  · exact PortableK3S8.good
  · exact PortableK3S10.good
  · exact PortableK3S12.good
  · exact h.elim
end PascalMirror

namespace PascalKeys.AllHeadsData
open PascalCertificate
def data : List Entry := [
  (29525,-1543039945),
  (29533,-1056119945),
  (29534,2598900000),
  (29585,-301789916),
  (29588,-958045795),
  (29595,-670347028),
  (29597,-291329130),
  (29604,-1452445230),
  (29613,-314361433),
  (29621,-63506350),
  (29622,-1445484534),
  (30073,-296589916),
  (30081,-268406838),
  (30082,-1445484534),
  (30084,-176537652),
  (30089,-414321428),
  (30090,-272827280),
  (30093,-168236822),
  (30099,-662756269),
  (30100,-1916091590),
  (30101,-448504846),
  (30107,-54885488),
  (30111,-142714270),
  (30134,598320000),
  (30163,-984708461),
  (30164,1132661684),
  (30180,-1275267514),
  (30181,-582658260),
  (30182,-4050405),
  (30189,-662756269),
  (30191,-424572453),
  (30234,1340560000),
  (30244,-2904890460),
  (30253,-1056119945),
  (30254,582600000),
  (30270,-272827280),
  (30314,-182528251),
  (30317,-448504846),
  (30318,-532413236),
  (30324,2904600000),
  (30325,-984708461),
  (30326,-4050405),
  (30350,-391569153),
  (30351,-268406838),
  (30397,-63506350),
  (30399,-372877284),
  (30406,-1445484534),
  (30407,-424572453),
  (30413,-338903887),
  (30414,628660000),
  (30494,127000000),
  (30504,2890680000),
  (30810,-391569153),
  (30811,-63506350),
  (30830,-532413236),
  (30837,-54885488),
  (30839,-372877284),
  (30884,-176537652),
  (30963,-338903887),
  (30965,-168236822),
  (30999,-414321428),
  (31127,-142714270),
  (31134,-182528251),
  (31135,-296589916),
  (34537,-268406838),
  (34546,-1445484534),
  (34564,-176537652),
  (34609,-414321428),
  (34618,-272827280),
  (34645,-168236822),
  (34699,-662756269),
  (34708,-958045795),
  (34717,-448504846),
  (34771,-54885488),
  (34807,-142714270),
  (35094,536760000),
  (35104,2890680000),
  (35124,353040000),
  (35174,828560000),
  (35184,545600000),
  (35214,336440000),
  (35274,1325380000),
  (35275,-314361433),
  (35284,1132661684),
  (35294,896920000),
  (35354,109760000),
  (35394,285400000),
  (35428,-1275267514),
  (35437,-291329130),
  (35446,-4050405),
  (35509,-662756269),
  (35527,-424572453),
  (35914,628660000),
  (35924,1566320000),
  (36004,-1452445230),
  (36084,2550280000),
  (36085,-1543039945),
  (36094,582600000),
  (36104,8100000),
  (36174,1325380000),
  (36194,849060000),
  (36238,-272827280),
  (36634,-182528251),
  (36661,-448504846),
  (36670,-532413236),
  (36724,2904600000),
  (36733,-670347028),
  (36742,-4050405),
  (36814,2598900000),
  (36958,-391569153),
  (36967,-268406838),
  (36984,545600000),
  (37399,-372877284),
  (37424,365020000),
  (37454,896920000),
  (37464,1064720000),
  (37471,-424572453),
  (37525,-338903887),
  (37534,1340560000),
  (37544,8100000),
  (37784,783060000),
  (37794,536760000),
  (38274,745680000),
  (38354,849060000),
  (38414,677740000),
  (41098,-391569153),
  (41107,-63506350),
  (41278,-532413236),
  (41341,-54885488),
  (41359,-372877284),
  (41764,-176537652),
  (42384,783060000),
  (42394,127000000),
  (42475,-338903887),
  (42493,-168236822),
  (42584,1064720000),
  (42654,109760000),
  (42674,745680000),
  (42799,-414321428),
  (43124,353040000),
  (43914,677740000),
  (43934,336440000),
  (43951,-142714270),
  (44014,-182528251),
  (44023,-301789916),
  (44274,828560000),
  (45554,285400000),
  (45624,365020000),
  (45634,598320000)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2400000 in
theorem fit : valid features 4 (fun _ => 0)=true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 2400000 in
theorem matchData : table features 4 (fun _ => 0)=data := by decide +kernel
end PascalKeys.AllHeadsData

namespace PascalKeys.AllHeadsData
open PascalCertificate PascalCone PascalWindow
def tree : PackedTree := (.split 2 3 1 2 1 (.split 1 3 1 1 1 (.split 3 4 1 2 1 (.affine 64 52 [0x780784091021044460ac1c8281d5407350e501c5f1d1102,0x680c2b0224254706221859b681941e0a544b0e066508067,0x241d0a0b6301ed611c0a47829d7581ec1a5b0a3007081d83,0x8c1802f82a82d891084574838c71c32020a30c1bc60611df,0x82e460b7182f1007e401ed80ab601e01881e5108a07b302,0x62382f0f1d106b502d81882a5523208554e0a10ef447082,0xb000b08214e182c8a0e0502a561cb0c1944068182dc838a,0x10c06f68a0ba007082061282a4e0b51c21c188a20e7d3061,0x28f541e01c41ec1cc2e0908654800a45a0e0063101b02bcd,0x6c40620660686cb089081d05062446581ad90686c4798442,0x5440651c2acc48c60c06b381d9406c06c3d3082101dd8074,0x87f820a124a281ecd066301f0e078381f960bc0600b14c4,0xbc3980241983842e801520ac0ef0051e6081c83842b82bc5,0xaf4c28d70b607206c3480770660e10b2007181d080e1282,0xc0770f400520384e3d0]) (.split 0 1 2 1 1 (.affine 128 52 [0xa31683c71021100b25c90660b5068381b01a03801a8d102,0xb64c21040600af1e00051041c2d41e921a000716e6460a1,0x13e0be1420860b9302dd145721e0ab7828de0bc07106507e,0x4c208138e7c1d83dc71c555121e182c02f83f82d8b0838d1,0xd0820af1c2b0a00d0b2442d819880660e107f0620a7068,0xdc18c2e84e42e09103882282b0e0bc4818940b50700b1131,0x6c403b0194d08707f301b5c001e81b02dc280b092076701,0x9c03420830681c63093c2b16546a003551960af79806006b,0x981a07089f82079006a4194510f2114580b1682c81a82d44,0x782bc28110ac0e10b40e02c75560ac1e3007582ac3902f04,0xe42e8b5807c1fc2e83843c02bc94819419c2c46a001c30ba,0x170be1ea005603801801b01a81d82981dc2]) (.affine 8 52 [0xb110194448660916e081d8344406b1c40840c9381885102,0x792c20838020bc082d8520407c2c40c1dc506c2001c4103,0x202a4b081b4e07e142102f8d3850820828c307b080103846,0xe020ab10290700b082082102a4c0050c2d420790c1ec20af,0xc82382068081f040a7101ecd1030b5102bca0070820b1081,0x2402420820c1a0e00508207e081b020771029060b52c2082,0x1460bc281e450818822f2082c840a72c01c2076081b040b1,0x101ec507924400c0e1142082e440e0102f860b624407b340,0x20b60838040af202f89082d840ac]))) (.split 1 2 2 1 1 (.affine 32 52 [0x201b0e60d084091082b04068181d4a073281c4e3911d1102,0x50a5c87c1e41885181d90213061641f090ce081d04288065,0x780790050c2b0220224310307814188607418198860a065,0xd8a181d471c20610c1d0407e1029c76ca07b302916079448,0x7c0b81c40b7281f160b6701f89083074102d81ec01c40c1,0x1c71c1acc0a9502d912028d40b1065287082a02082a4207c,0x8506224185310188024208c1ce0a91420b71041018460bc,0x402bd600d083841f801430a307e0051166c1a8a142202d43,0x780051c6218212301ace7d10683420c2e470a5242d8a0e1,0x781df304302f1a07f34206b10380648c401a0f2c208907e,0xb01e401460622c80700a91c22838160e17881c21fe1028c4,0x8ce0744183c21838460af0740072913038500af603809202,0x307b0c2841f001c254206f21b292342]) (.split 0 1 2 1 1 (.split 3 4 1 2 1 (.affine 32 52 [0x3c30a30c29443862c807131768d3c2060101ad23c1a40242,0xe06308074281c8c34c49308206709f202b0834a40e5d30ba,0x4830a41019467c606631b6005c4d88d020b1101d8406c1c2,0x6b1c20bb1029440a4382d81a402c4090081d0206f0c29c2,0x54195f0602c20b955706b0072c1d0e0a40690070d564f067,0x8cc0b67029cb141c460a224d202a120ba502e0d0c715524f,0x7829c70db1d81829460bb1828900a8582e0f1c18480a4282,0x2080ac3ca7473c7065482f01a4a1c606207a005382dd40a8,0xc6088141d85385061141c8b06c4418921d30c9081884187,0x84c06206c00708318224506110810f181ac8065062291082,0x24208208a07238b06806c1c254a3cc06b501b140742c2201,0x8d00b878290d142e050b70780070820826c50a3201d81c18,0x282c4c07240e40d3c23080740bb1422f2082dc20a51d7202,0x142e41f00142082142886071302c4e5dc00b081bc31c4076,0x2]) (.affine 256 52 [0x6d0a50a10a20a20710b0383842a0390d45321354ef401c2,0xba0720bf0b66c2401804b81a04d82c46b018896970650a3,0xace5510ba54295b0a269006606c0670a806b0a3070301c17,0xa727b00d682ada0b706c0b936100908398833a06b142301,0x50760b907b0761280b82280a424b06b2d0641d8194f0f6,0x98290913b0601e5061142ac1b05c02e08982e870aa0b6377,0xe4b0b00bb27600d4c1c45c5727e0b81ca0b9702941c82d8d,0x18ef80142882dc4ad71350711600bb24d0674c1c418c2b01,0xbb40180507c0ac1200b1156182d82ec4802e08d02f09063,0x3c208f0b8481c41d81b0590d22400b081a0194ee0014208e,0x652b6009082082148482ada0607819c2d82b04a8b1b2061,0xf838c19439828c5882d8f5c2dcfa801420821c606406b120,0x9171c216424af081420ac0b63740a514a0ab649071202902,0x825975900a20760a606c0ae3c3b8d12d0ba3c6007d81c88,0x2082])) (.affine 16 52 [0x8c407242103065141ac4071181a060612843420607c0142,0xd890c1e0307c0819426051046d028f12c20861814206009b,0x3d22420a50c1985074102908079281fcd101f077c8078382,0x81ec80a35402420828060b82029d007924414180520a062,0xd93102aca0bc482e8708354a0605401c2182eda0b814207c,0x683002c20810818420ac0861029c53c5065141ac4062182,0x5181989061441ec70820bb082e0a0a91c208914614188b,0x24206b0c2c44076101d043c47c5062201951082082202b19,0x28290b10f101d0606b212281b0b0820c1e030a1341f91079,0x2421c2b0d0a03c2c470860b7682ac50828420be201ec807e,0x480342082ac506c102f0a0be282c4b1018440b1202f10068,0x8241e00508206c0cb081d050b8118])))) (.split 1 2 2 1 1 (.affine 256 52 [0x2c2881f970ab0a00b90b80f9004d81b110b0071371285102,0x8cdc00141b81981e080ab703981ac3d070f614d0820c606d,0xa500ca98241b01c06ac722b2871419cff40144086902c01,0xe819c906906b0bb0600ec586dc33c18c1d8efc015719b075,0x7a341d56079075102ac1842cc1a03f418c4ac189109a501,0x34e06007d0710600e30720f6006d82d8b07a07a3a6079148,0xae0fe50bb82b470829818000700a50f40a20fa07f1a00ba,0x6ce0ac394641d81d910780ae07a381e81b81fc716a0a94d4,0xe14838160bb6018018d10653828870ae0b60ae0650f20a9,0xd0007407f0aa0a00b20ba0b80b80ff5d1082209202dca0ce,0x700780720bf0780a30aa0b40f60af0f80bc3c22c1b58281,0x1dc06006a07207b073321009302e41ac2b0ea801c206e0a9,0xb51360b144724b0d407316a06227200b383847841948c80,0x720a237c00708a067381d81883801c01d41d040a8061122,0x5c1c018018c1a81e41dd607807612706e1395110820920a5,0x803845082d8a0b730384fa0024ab8a0ae4c1d4f9401d406b,0xb03d02b83f174c1b02cc2982a44f82ec7c01e49081801e8f,0x12a0e01a20e13c40bb281b560b306e281d81c82802f42902,0x819018061a006823e0090820b0202d8a0bb0600b71200bd,0x6a0b93b60050ae07d1a40631ec007]) (.affine 32 52 [0x1c2a0875206c642e0d0f60c2c430e0140205201801a0f342,0x6600f11548f06b1870e21102c1e4c60c49874b084072110,0x90607f181f07074201ec80b6644092098101ac47c606619b,0x24920b06b34181f0652c20a30c00c1d84078101f87063182,0x5510655c1ad70c9102dd1075581e560b82461480c1cc01c5,0x829430680c1cc60a3182809061201e4807a201f4d0635c5,0x9480a3282ecf072502e8f0c1cc60782dd401f9e07f2c207e,0x2c554a7c72540a90620bc1425c1c41ac1a05102e440b7102,0xb9089082ec4065105151108101ac40b81ce1c18921db10e,0x202c4b0a0597442102e080ba241c4934c0a860a342083182,0x30b10180e00e065401d100af2c2101d440e010e102b080e1,0x6d142886068201ccc74c3520623c80762c2a0d07a3c1f54,0x84072182bd00b5064009083842068086111201841b80342,0x72101d870a0381d1f07944208e0e107200509f41b06e007,0x8ba840e107c0052660d7082ec1e81e47082bc20e0081bc4,0x83801f001c2242898063060347149248211283801882bcb,0x307807e00508380a0710740070820b1])))

set_option maxRecDepth 48000 in
set_option maxHeartbeats 5000000 in
theorem pass : packedCheck (literalSystem data).1 (literalSystem data).2 tree orthant=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 5000000 in
theorem coefficient : CoefficientLaw (energy features) (flow features) 4 :=
  all_heads_of_certificate features data tree fit matchData pass

end PascalKeys.AllHeadsData

theorem OMA.solution : OMA.R_mo_479618_R2.H3 := by
  apply PascalCertificate.sufficient
  intro j
  fin_cases j
  · exact PascalMirror.coefficient0
  · exact PascalMirror.coefficient1
  · exact PascalMirror.coefficient2
  · exact PascalMirror.coefficient3
  · exact PascalKeys.AllHeadsData.coefficient
