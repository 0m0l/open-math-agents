import OMAReductions.R_mo_444983_R2
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Recovering order from a sparse set of boundary window weights

Credit: @qtyan0721. The connected-window method uses the idea of
@mariebks in the December 12 notes on MO 444983. A separate exploration
with GPT-6.2 Sol motivated computing the interference threshold.

The least run length d occurs g times. The m longer runs w are separated
by a 0, ..., a m copies of d. A zero in an endpoint pair means a missing
long run. P s is the set of possible endpoint pairs at total weight s.
Its definition uses only the histogram, not the order. A single channel
per weight allows a signed ribbon contribution to be separated from the
number of new long runs. The resulting edge data force a walk in a path.
The walk has a unique orientation after comparing the endpoint labels.

H1 and H2 are mathematical inputs, not formalized in this reduction.
H3 is the complement. No theorem from a pending PR is imported.
-/

namespace OMA.R_mo_444983_R2_H2_R2
open OMA.S_mo_444983 Finset
open scoped Classical

/-- Initial length census before two turns interact. For d = 1 and m = 3
use the stronger order-nine initialization by clipped local windows. -/
def H1 : Prop :=
  let R (d m : ℕ) (w a : ℕ → ℕ) :=
    let W := (List.range m).flatMap (fun i => List.replicate (a i) d ++ [w i]) ++
      List.replicate (a m) d
    let bits := W.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (bits.zipIdx.filter (fun q => q.1 == 0)).map fun q => (bits.drop q.2).count 1
  let valid (D : YoungDiagram) (d m g : ℕ) (w a : ℕ → ℕ) :=
    0 < d ∧ 2 ≤ m ∧ 0 < g ∧ Even (m+g) ∧ (∑ i ∈ range (m+1), a i) = g ∧
    (∀ i ≤ m, a i ≤ g) ∧ (∀ i < m, d < w i) ∧ w 0 ≤ w (m-1) ∧
    (R d m w a = D.rowLens ∨ R d m w a = D.transpose.rowLens)
  let start (d m : ℕ) := if d = 1 ∧ m = 3 then 8 else 2*d-1
  ∀ (D E : YoungDiagram) (d m g : ℕ) (w a : ℕ → ℕ),
  let N (u : ℕ → ℕ) (s : ℕ) := ((range m).filter (fun i => u i = s)).card
  let possible (x : ℕ) := x = 0 ∨ ∃ i < m, w i = x
  let P (s : ℕ) := (range s ×ˢ range s).filter (fun z =>
    possible z.1 ∧ possible z.2 ∧ (z.1 < z.2 ∨ z.2 = 0 ∧ z.1 = 0) ∧
    ∃ h ≤ g, s = z.1+z.2+d*h ∧ (z.1 = 0 → 1 ≤ h) ∧ (z.2 = 0 → 2 ≤ h))
  let C (u b : ℕ → ℕ) (s : ℕ) (z : ℕ × ℕ) : ℤ :=
    if z.2 = 0 then ∑ i ∈ range (m+1), ((b i+1-s/d : ℕ) : ℤ)
    else if z.1 = 0 then ∑ i ∈ range m, if u i = z.2 then
      (if s ≤ z.2+d*b i then 1 else 0)+(if s ≤ z.2+d*b (i+1) then 1 else 0) else 0
    else if ∃ i, i+1 < m ∧ min (u i) (u (i+1)) = z.1 ∧ max (u i) (u (i+1)) = z.2 ∧
      z.1+z.2+d*b (i+1) = s then 1 else 0
  valid D d m g w a → (∀ k ≤ start d m+1, ext D k = ext E k) →
    ∃ v b, valid E d m g v b ∧ ∀ s ≤ start d m,
      N w s = N v s ∧ ∀ z ∈ P s, C w a s z = C v b s z

/-- First disagreement of the window counts. The signed weights are
bounded below by choosing a global extremum at a turn. -/
def H2 : Prop :=
  let R (d m : ℕ) (w a : ℕ → ℕ) :=
    let W := (List.range m).flatMap (fun i => List.replicate (a i) d ++ [w i]) ++
      List.replicate (a m) d
    let bits := W.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (bits.zipIdx.filter (fun q => q.1 == 0)).map fun q => (bits.drop q.2).count 1
  let valid (D : YoungDiagram) (d m g : ℕ) (w a : ℕ → ℕ) :=
    0 < d ∧ 2 ≤ m ∧ 0 < g ∧ Even (m+g) ∧ (∑ i ∈ range (m+1), a i) = g ∧
    (∀ i ≤ m, a i ≤ g) ∧ (∀ i < m, d < w i) ∧ w 0 ≤ w (m-1) ∧
    (R d m w a = D.rowLens ∨ R d m w a = D.transpose.rowLens)
  let start (d m : ℕ) := if d = 1 ∧ m = 3 then 8 else 2*d-1
  ∀ (D E : YoungDiagram) (d m g : ℕ) (w a v b : ℕ → ℕ),
  let N (u : ℕ → ℕ) (s : ℕ) := ((range m).filter (fun i => u i = s)).card
  let possible (x : ℕ) := x = 0 ∨ ∃ i < m, w i = x
  let P (s : ℕ) := (range s ×ˢ range s).filter (fun z =>
    possible z.1 ∧ possible z.2 ∧ (z.1 < z.2 ∨ z.2 = 0 ∧ z.1 = 0) ∧
    ∃ h ≤ g, s = z.1+z.2+d*h ∧ (z.1 = 0 → 1 ≤ h) ∧ (z.2 = 0 → 2 ≤ h))
  let C (u b : ℕ → ℕ) (s : ℕ) (z : ℕ × ℕ) : ℤ :=
    if z.2 = 0 then ∑ i ∈ range (m+1), ((b i+1-s/d : ℕ) : ℤ)
    else if z.1 = 0 then ∑ i ∈ range m, if u i = z.2 then
      (if s ≤ z.2+d*b i then 1 else 0)+(if s ≤ z.2+d*b (i+1) then 1 else 0) else 0
    else if ∃ i, i+1 < m ∧ min (u i) (u (i+1)) = z.1 ∧ max (u i) (u (i+1)) = z.2 ∧
      z.1+z.2+d*b (i+1) = s then 1 else 0
  valid D d m g w a → valid E d m g v b →
  (∀ i j, i < m → j < m → w i = w j → i = j) →
  ∀ s, start d m < s → (∀ k ≤ s+1, ext D k = ext E k) →
    (∀ t < s, N w t = N v t ∧ ∀ z ∈ P t, C w a t z = C v b t z) →
    ∃ c : ℕ × ℕ → ℤ, (∀ z ∈ P s, (max s ((2*d).choose d) : ℕ) ≤ |c z|) ∧
      (N w s : ℤ)-N v s = ∑ z ∈ P s, c z*(C w a s z-C v b s z)

/-- Only pairs with no such presentation of the first diagram remain. -/
def H3 : Prop :=
  let R (d m : ℕ) (w a : ℕ → ℕ) :=
    let W := (List.range m).flatMap (fun i => List.replicate (a i) d ++ [w i]) ++
      List.replicate (a m) d
    let bits := W.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (bits.zipIdx.filter (fun q => q.1 == 0)).map fun q => (bits.drop q.2).count 1
  let valid (D : YoungDiagram) (d m g : ℕ) (w a : ℕ → ℕ) :=
    0 < d ∧ 2 ≤ m ∧ 0 < g ∧ Even (m+g) ∧ (∑ i ∈ range (m+1), a i) = g ∧
    (∀ i ≤ m, a i ≤ g) ∧ (∀ i < m, d < w i) ∧ w 0 ≤ w (m-1) ∧
    (R d m w a = D.rowLens ∨ R d m w a = D.transpose.rowLens)
  let start (d m : ℕ) := if d = 1 ∧ m = 3 then 8 else 2*d-1
  ∀ D E : YoungDiagram,
    ((∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ D ↔ i < r ∧ j < w) ↔
     (∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ E ↔ i < r ∧ j < w)) →
    (¬ ∃ (d m g : ℕ) (w a : ℕ → ℕ),
    let possible (x : ℕ) := x = 0 ∨ ∃ i < m, w i = x
    let P (s : ℕ) := (range s ×ˢ range s).filter (fun z =>
      possible z.1 ∧ possible z.2 ∧ (z.1 < z.2 ∨ z.2 = 0 ∧ z.1 = 0) ∧
      ∃ h ≤ g, s = z.1+z.2+d*h ∧ (z.1 = 0 → 1 ≤ h) ∧ (z.2 = 0 → 2 ≤ h))
    valid D d m g w a ∧ (∀ i j, i < m → j < m → w i = w j → i = j) ∧
    ∀ s, start d m < s → (P s).card ≤ 1 ∧ ((P s).Nonempty → m < max s ((2*d).choose d))) →
    (∀ k, ext D k = ext E k) → E = D ∨ E = D.transpose
/-- A nonbacktracking walk in an interval with as many vertices as the
interval has to traverse it from one endpoint to the other. -/
lemma straight (m : ℕ) (f : ℕ → ℕ)
    (step : ∀ i, i+1 < m → f i+1 = f (i+1) ∨ f (i+1)+1 = f i)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (first : f 0+1 = f 1) : ∀ i < m, f i = f 0+i := by
  have aux : ∀ i, i+1 < m → f i+1 = f (i+1) := by
    intro i
    induction i with
    | zero => exact fun _ => first
    | succ i ih =>
      intro h
      rcases step (i+1) h with u|u
      · exact u
      · have v := ih (by omega)
        have q := inj i (i+1+1) (by omega) h (by omega)
        omega
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    rw [← aux i h, ih (by omega)]
    omega

lemma aligned (m : ℕ) (f : ℕ → ℕ) (hm : 2 ≤ m)
    (bound : ∀ i < m, f i < m)
    (step : ∀ i, i+1 < m → f i+1 = f (i+1) ∨ f (i+1)+1 = f i)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (orient : f 0 = m-1 → f (m-1) ≠ 0) : ∀ i < m, f i = i := by
  rcases step 0 (by omega) with a|a
  · have u := straight m f step inj a
    have r := u (m-1) (by omega)
    have b := bound (m-1) (by omega)
    intro i hi
    rw [u i hi]
    omega
  · change f 1+1 = f 0 at a
    let g (i : ℕ) := m-1-f i
    have h : ∀ i, i+1 < m → g i+1 = g (i+1) ∨ g (i+1)+1 = g i := by
      intro i hi
      have b := bound i (by omega)
      have c := bound (i+1) hi
      have r := step i hi
      unfold g
      omega
    have j : ∀ i j, i < m → j < m → g i = g j → i = j := by
      intro i j hi hj eq
      have b := bound i hi
      have c := bound j hj
      unfold g at eq
      exact inj i j hi hj (by omega)
    have b := bound 0 (by omega)
    have c := bound 1 (by omega)
    have u := straight m g h j (by unfold g; omega) (m-1) (by omega)
    have d := bound (m-1) (by omega)
    unfold g at u
    exfalso
    exact orient (by omega) (by omega)

/-- A nonzero change of a window cannot be hidden by singleton counts. -/
lemma separate (P : Finset (ℕ × ℕ)) (c x y : ℕ × ℕ → ℤ) (u v m s : ℕ)
    (small : P.card ≤ 1) (hu : u ≤ m) (hv : v ≤ m) (hs : P.Nonempty → m < s)
    (weight : ∀ z ∈ P, (s:ℤ) ≤ |c z|)
    (law : (u:ℤ)-v = ∑ z ∈ P, c z*(x z-y z)) :
    u = v ∧ ∀ z ∈ P, x z = y z := by
  rcases P.eq_empty_or_nonempty with h|⟨z,h⟩
  · subst P
    simp at law
    simp; omega
  have sm := hs ⟨z,h⟩
  have eq : P = {z} := by
    ext j
    simp only [mem_singleton]
    exact ⟨fun hj => card_le_one.mp small j hj z h,fun hj => hj.symm ▸ h⟩
  have w := weight z h
  rw [eq,sum_singleton] at law
  have xy : x z = y z := by
    by_contra bad
    have nz : (1:ℤ) ≤ |x z-y z| := by rw [abs_eq_max_neg];omega
    have le : (s:ℤ) ≤ |(u:ℤ)-v| := by
      rw [law,abs_mul]
      exact w.trans (le_mul_of_one_le_right (abs_nonneg _) nz)
    rw [abs_eq_max_neg] at le
    omega
  rw [xy,sub_self,mul_zero] at law
  rw [eq]
  simp only [mem_singleton,forall_eq]
  exact ⟨by omega,xy⟩

lemma match_indices (m : ℕ) (w v : ℕ → ℕ)
    (distinct : ∀ i j, i < m → j < m → w i = w j → i = j)
    (num : ∀ s, ((range m).filter (fun i => w i = s)).card =
      ((range m).filter (fun i => v i = s)).card) :
    (∀ i j, i < m → j < m → v i = v j → i = j) ∧
    ∃ f : ℕ → ℕ, ∀ i < m, f i < m ∧ v (f i) = w i := by
  have bound (s : ℕ) : ((range m).filter (fun i => v i = s)).card ≤ 1 := by
    rw [← num,card_le_one]
    simp only [mem_filter,mem_range]
    intro i hi j hj
    exact distinct i j hi.1 hj.1 (hi.2.trans hj.2.symm)
  constructor
  · intro i j hi hj h
    apply card_le_one.mp (bound (v j)) i _ j
    · simp [hj]
    · simp [hi,h]
  · have aux (i : ℕ) : ∃ j, i < m → j < m ∧ v j = w i := by
      by_cases h : i < m
      · have u : 0 < ((range m).filter (fun j => w j = w i)).card :=
          card_pos.mpr ⟨i,by simp [h]⟩
        rw [num] at u
        obtain ⟨j,hj⟩ := card_pos.mp u
        simp only [mem_filter,mem_range] at hj
        exact ⟨j,fun _ => hj⟩
      · exact ⟨0,fun x => False.elim (h x)⟩
    choose f hf using aux
    exact ⟨f,hf⟩

lemma unsort (a b c d : ℕ) (h : min a b = min c d) (k : max a b = max c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with l|l <;> rcases le_total c d with r|r <;>
    simp only [min_eq_left l, min_eq_right l, min_eq_left r, min_eq_right r,
      max_eq_left l, max_eq_right l, max_eq_left r, max_eq_right r] at h k <;> omega

lemma transfer (m g d : ℕ) (w a v b : ℕ → ℕ)
    (hd : 0 < d) (pos : ∀ i < m, d < w i)
    (size : ∀ i ≤ m, a i ≤ g)
    (dist : ∀ i j, i < m → j < m → w i = w j → i = j) :
  let possible (x : ℕ) := x = 0 ∨ ∃ i < m, w i = x
  let P (s : ℕ) := (range s ×ˢ range s).filter (fun z =>
    possible z.1 ∧ possible z.2 ∧ (z.1 < z.2 ∨ z.2 = 0 ∧ z.1 = 0) ∧
    ∃ h ≤ g, s = z.1+z.2+d*h ∧ (z.1 = 0 → 1 ≤ h) ∧ (z.2 = 0 → 2 ≤ h))
  let C (u b : ℕ → ℕ) (s : ℕ) (z : ℕ × ℕ) : ℤ :=
    if z.2 = 0 then ∑ i ∈ range (m+1), ((b i+1-s/d : ℕ) : ℤ)
    else if z.1 = 0 then ∑ i ∈ range m, if u i = z.2 then
      (if s ≤ z.2+d*b i then 1 else 0)+(if s ≤ z.2+d*b (i+1) then 1 else 0) else 0
    else if ∃ i, i+1 < m ∧ min (u i) (u (i+1)) = z.1 ∧ max (u i) (u (i+1)) = z.2 ∧
      z.1+z.2+d*b (i+1) = s then 1 else 0
  (∀ s, ∀ z ∈ P s, C w a s z = C v b s z) →
  ∀ i, i+1 < m → ∃ j, j+1 < m ∧ a (i+1) = b (j+1) ∧
    ((v j = w i ∧ v (j+1) = w (i+1)) ∨ (v j = w (i+1) ∧ v (j+1) = w i)) := by
  intro possible P C all i hi
  let x := min (w i) (w (i+1))
  let y := max (w i) (w (i+1))
  let s := x+y+d*a (i+1)
  have u := pos i (by omega)
  have r := pos (i+1) hi
  have ne : w i ≠ w (i+1) := fun h => (by have := dist _ _ (by omega) hi h;omega)
  have p : 0 < x := by unfold x;omega
  have xy : x < y := by unfold x y;omega
  have l : possible x ∧ possible y := by
    have l : possible (w i) := Or.inr ⟨i,by omega,rfl⟩
    have k : possible (w (i+1)) := Or.inr ⟨i+1,hi,rfl⟩
    unfold x y
    rcases le_total (w i) (w (i+1)) with h|h
    · rw [min_eq_left h,max_eq_right h]; exact ⟨l,k⟩
    · rw [min_eq_right h,max_eq_left h]; exact ⟨k,l⟩
  have mem : (x,y) ∈ P s := by
    simp only [P,mem_filter,mem_product,mem_range]
    exact ⟨by unfold s;constructor <;> omega,l.1,l.2,Or.inl xy,
      a (i+1),size _ (by omega),rfl,by omega,by omega⟩
  have eq := all s (x,y) mem
  have good : ∃ j, j+1 < m ∧ min (w j) (w (j+1)) = x ∧ max (w j) (w (j+1)) = y ∧
      x+y+d*a (j+1) = s := ⟨i,hi,rfl,rfl,rfl⟩
  simp only [C,show y ≠ 0 by omega,show x ≠ 0 by omega,if_false,good,if_true] at eq
  split at eq
  · rename_i h
    obtain ⟨j,hj,jx,jy,js⟩ := h
    have gap : a (i+1) = b (j+1) := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel js.symm)
    refine ⟨j,hj,gap,?_⟩
    unfold x at jx
    unfold y at jy
    exact unsort _ _ _ _ jx jy
  · norm_num at eq

lemma line_order (m : ℕ) (w a v b : ℕ → ℕ)
    (hm : 2 ≤ m)
    (ow : w 0 ≤ w (m-1)) (ov : v 0 ≤ v (m-1))
    (dist : ∀ i j, i < m → j < m → w i = w j → i = j)
    (num : ∀ s, ((range m).filter (fun i => w i = s)).card =
      ((range m).filter (fun i => v i = s)).card)
    (edges : ∀ i, i+1 < m → ∃ j, j+1 < m ∧ a (i+1) = b (j+1) ∧
     ((v j = w i ∧ v (j+1) = w (i+1)) ∨ (v j = w (i+1) ∧ v (j+1) = w i))) :
    (∀ i < m, w i = v i) ∧ ∀ i, i+1 < m → a (i+1) = b (i+1) := by
  obtain ⟨dv,f,matchf⟩ := match_indices m w v dist num
  have ff (i j : ℕ) (hi : i < m) (hj : j < m) (e : v j = w i) : f i = j :=
    dv _ _ (matchf i hi).1 hj ((matchf i hi).2.trans e.symm)
  have link (i : ℕ) (hi : i+1 < m) : ∃ j, a (i+1) = b (j+1) ∧
      ((f i = j ∧ f (i+1) = j+1) ∨ (f i = j+1 ∧ f (i+1) = j)) := by
    obtain ⟨j,hj,g,q⟩ := edges i hi
    refine ⟨j,g,?_⟩
    rcases q with ⟨u,r⟩|⟨u,r⟩
    · exact Or.inl ⟨ff i j (by omega) (by omega) u,ff _ _ hi hj r⟩
    · exact Or.inr ⟨ff i _ (by omega) hj r,ff _ j hi (by omega) u⟩
  have af : ∀ i < m, f i = i := by
    apply aligned m f hm (fun i hi => (matchf i hi).1)
    · intro i hi
      obtain ⟨j,_,q⟩ := link i hi
      omega
    · intro i j hi hj h
      apply dist _ _ hi hj
      rw [← (matchf i hi).2,← (matchf j hj).2,h]
    · intro u r
      have x := (matchf 0 (by omega)).2
      have y := (matchf (m-1) (by omega)).2
      rw [u] at x
      rw [r] at y
      have t := dist 0 (m-1) (by omega) (by omega) (by omega)
      omega
  constructor
  · intro i hi
    exact (matchf i hi).2.symm.trans (congrArg v (af i hi))
  · intro i hi
    obtain ⟨j,g,q⟩ := link i hi
    rw [af i (by omega),af (i+1) hi] at q
    rwa [show j = i by omega] at g

/-- Read an exterior gap by subtracting the internal incidence at its
endpoint. Thresholds only up to g are needed. -/
lemma exterior (m g d : ℕ) (w a v b : ℕ → ℕ)
    (hd : 0 < d) (pos : ∀ i < m, d < w i)
    (size : ∀ i ≤ m, a i ≤ g) (size' : ∀ i ≤ m, b i ≤ g)
    (dist : ∀ i j, i < m → j < m → w i = w j → i = j)
    (marks : ∀ i < m, w i = v i) (hm : 2 ≤ m)
    (inside : ∀ i, i+1 < m → a (i+1) = b (i+1)) :
  let possible (x : ℕ) := x = 0 ∨ ∃ i < m, w i = x
  let P (s : ℕ) := (range s ×ˢ range s).filter (fun z =>
    possible z.1 ∧ possible z.2 ∧ (z.1 < z.2 ∨ z.2 = 0 ∧ z.1 = 0) ∧
    ∃ h ≤ g, s = z.1+z.2+d*h ∧ (z.1 = 0 → 1 ≤ h) ∧ (z.2 = 0 → 2 ≤ h))
  let C (u b : ℕ → ℕ) (s : ℕ) (z : ℕ × ℕ) : ℤ :=
    if z.2 = 0 then ∑ i ∈ range (m+1), ((b i+1-s/d : ℕ) : ℤ)
    else if z.1 = 0 then ∑ i ∈ range m, if u i = z.2 then
      (if s ≤ z.2+d*b i then 1 else 0)+(if s ≤ z.2+d*b (i+1) then 1 else 0) else 0
    else if ∃ i, i+1 < m ∧ min (u i) (u (i+1)) = z.1 ∧ max (u i) (u (i+1)) = z.2 ∧
      z.1+z.2+d*b (i+1) = s then 1 else 0
  (∀ s, ∀ z ∈ P s, C w a s z = C v b s z) → ∀ i ≤ m, a i = b i := by
  intro possible P C all
  have test (i h : ℕ) (hi : i < m) (hp : 0 < h) (hg : h ≤ g) :
      (if h ≤ a i then (1:ℤ) else 0)+(if h ≤ a (i+1) then 1 else 0) = 
      (if h ≤ b i then (1:ℤ) else 0)+(if h ≤ b (i+1) then 1 else 0) := by
    let s := w i+d*h
    have hw := pos i hi
    have hh : 0 < d*h := Nat.mul_pos hd hp
    have mem : (0,w i) ∈ P s := by
      simp only [P,mem_filter,mem_product,mem_range]
      exact ⟨by unfold s;constructor <;> omega,Or.inl rfl,Or.inr ⟨i,hi,rfl⟩,
        Or.inl (by omega),h,hg,by simp [s],by omega,by omega⟩
    have eq := all s (0,w i) mem
    simp only [C,show w i ≠ 0 by omega,if_false,if_true] at eq
    have left (j : ℕ) (hj : j ∈ range m) (hne : j ≠ i) : w j ≠ w i :=
      fun e => hne (dist j i (mem_range.mp hj) hi e)
    have right (j : ℕ) (hj : j ∈ range m) (hne : j ≠ i) : v j ≠ w i :=
      (marks j (mem_range.mp hj)) ▸ left j hj hne
    rw [sum_eq_single i (fun j hj hne => if_neg (left j hj hne))
      (fun h => False.elim (h (mem_range.mpr hi))),
      sum_eq_single i (fun j hj hne => if_neg (right j hj hne))
      (fun h => False.elim (h (mem_range.mpr hi)))] at eq
    have le (x : ℕ) : s ≤ w i+d*x ↔ h ≤ x := by
      exact Nat.add_le_add_iff_left.trans (Nat.mul_le_mul_left_iff hd)
    simpa only [if_true,← marks i hi,le] using eq
  intro i hi
  have u := size i hi
  have r := size' i hi
  suffices t : ∀ h, 0 < h → h ≤ g → (if h ≤ a i then (1:ℤ) else 0) = 
      (if h ≤ b i then (1:ℤ) else 0) by
    by_contra ne
    have e := t (min (a i) (b i)+1) (by omega) (by omega)
    split_ifs at e <;> omega
  intro h hp hg
  by_cases z : i = 0
  · subst i
    have e := test 0 h (by omega) hp hg
    rw [inside 0 (by omega)] at e
    exact add_right_cancel e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  by_cases last : j+1 = m
  · have e := test j h (by omega) hp hg
    have x := inside (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at x
    rw [x] at e
    exact add_left_cancel e
  · rw [inside j (by omega)]

lemma rows_ext {D E : YoungDiagram} (h : D.rowLens = E.rowLens) : D = E :=
  YoungDiagram.equivListRowLens.injective (Subtype.ext h)

theorem main : H1 → H2 → H3 → OMA.R_mo_444983_R2.H2 := by
  intro init law rest D E rect same
  let R (d m : ℕ) (w a : ℕ → ℕ) :=
    let W := (List.range m).flatMap (fun i => List.replicate (a i) d ++ [w i]) ++
      List.replicate (a m) d
    let bits := W.zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (bits.zipIdx.filter (fun q => q.1 == 0)).map fun q => (bits.drop q.2).count 1
  let valid (D : YoungDiagram) (d m g : ℕ) (w a : ℕ → ℕ) :=
    0 < d ∧ 2 ≤ m ∧ 0 < g ∧ Even (m+g) ∧ (∑ i ∈ range (m+1), a i) = g ∧
    (∀ i ≤ m, a i ≤ g) ∧ (∀ i < m, d < w i) ∧ w 0 ≤ w (m-1) ∧
    (R d m w a = D.rowLens ∨ R d m w a = D.transpose.rowLens)
  let start (d m : ℕ) := if d = 1 ∧ m = 3 then 8 else 2*d-1
  by_cases key : ∃ (d m g : ℕ) (w a : ℕ → ℕ),
    let possible (x : ℕ) := x = 0 ∨ ∃ i < m, w i = x
    let P (s : ℕ) := (range s ×ˢ range s).filter (fun z =>
      possible z.1 ∧ possible z.2 ∧ (z.1 < z.2 ∨ z.2 = 0 ∧ z.1 = 0) ∧
      ∃ h ≤ g, s = z.1+z.2+d*h ∧ (z.1 = 0 → 1 ≤ h) ∧ (z.2 = 0 → 2 ≤ h))
    valid D d m g w a ∧ (∀ i j, i < m → j < m → w i = w j → i = j) ∧
    ∀ s, start d m < s → (P s).card ≤ 1 ∧ ((P s).Nonempty → m < max s ((2*d).choose d))
  case neg => exact rest D E rect key same
  obtain ⟨d,m,g,w,a,hw,dist,sep⟩ := key
  let N (u : ℕ → ℕ) (s : ℕ) := ((range m).filter (fun i => u i = s)).card
  let possible (x : ℕ) := x = 0 ∨ ∃ i < m, w i = x
  let P (s : ℕ) := (range s ×ˢ range s).filter (fun z =>
    possible z.1 ∧ possible z.2 ∧ (z.1 < z.2 ∨ z.2 = 0 ∧ z.1 = 0) ∧
    ∃ h ≤ g, s = z.1+z.2+d*h ∧ (z.1 = 0 → 1 ≤ h) ∧ (z.2 = 0 → 2 ≤ h))
  let C (u b : ℕ → ℕ) (s : ℕ) (z : ℕ × ℕ) : ℤ :=
    if z.2 = 0 then ∑ i ∈ range (m+1), ((b i+1-s/d : ℕ) : ℤ)
    else if z.1 = 0 then ∑ i ∈ range m, if u i = z.2 then
      (if s ≤ z.2+d*b i then 1 else 0)+(if s ≤ z.2+d*b (i+1) then 1 else 0) else 0
    else if ∃ i, i+1 < m ∧ min (u i) (u (i+1)) = z.1 ∧ max (u i) (u (i+1)) = z.2 ∧
      z.1+z.2+d*b (i+1) = s then 1 else 0
  change valid D d m g w a at hw
  change ∀ s, start d m < s → (P s).card ≤ 1 ∧ ((P s).Nonempty → m < max s ((2*d).choose d)) at sep
  obtain ⟨v,b,hv,early⟩ := init D E d m g w a hw (fun k _ => same k)
  change valid E d m g v b at hv
  change ∀ s ≤ start d m, N w s = N v s ∧ ∀ z ∈ P s, C w a s z = C v b s z at early
  have size (x : ℕ → ℕ) (s : ℕ) : N x s ≤ m :=
    le_trans (card_filter_le _ _) (by simp)
  have all (s : ℕ) : N w s = N v s ∧ ∀ z ∈ P s, C w a s z = C v b s z := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      rcases le_or_gt s (start d m) with lt|lt
      · exact early s lt
      obtain ⟨c,big,e⟩ := law D E d m g w a v b hw hv dist s lt (fun k _ => same k) ih
      obtain ⟨one,wgt⟩ := sep s lt
      exact separate (P s) c (C w a s) (C v b s) _ _ _ _ one (size w s) (size v s) wgt big e
  obtain ⟨hd,hm,_,_,_,sa,pw,ow,rw⟩ := hw
  obtain ⟨_,_,_,_,_,sb,_,ov,rv⟩ := hv
  have edges := transfer m g d w a v b hd pw sa dist (fun s => (all s).2)
  obtain ⟨marks,inside⟩ := line_order m w a v b hm ow ov dist (fun s => (all s).1) edges
  have gaps := exterior m g d w a v b hd pw sa sb dist marks hm inside (fun s => (all s).2)
  have eq : (List.range m).flatMap (fun i => List.replicate (a i) d ++ [w i]) =
      (List.range m).flatMap (fun i => List.replicate (b i) d ++ [v i]) := by
    apply List.flatMap_congr
    intro i hi
    have h := List.mem_range.mp hi
    rw [marks i h,gaps i h.le]
  have sameR : R d m w a = R d m v b := by simp only [R,eq,gaps m le_rfl]
  rcases rw with r|r <;> rcases rv with e|e
  · exact Or.inl (rows_ext (e.symm.trans (sameR.symm.trans r)))
  · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp
      (rows_ext (e.symm.trans (sameR.symm.trans r))))
  · exact Or.inr (rows_ext (e.symm.trans (sameR.symm.trans r)))
  · exact Or.inl (YoungDiagram.transpose_eq_iff.mp
      (rows_ext (e.symm.trans (sameR.symm.trans r))))

end OMA.R_mo_444983_R2_H2_R2
