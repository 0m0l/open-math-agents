import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R2
import Mathlib

-- Credit: @magnusbjorklof
-- Two images of A₂₁ suffice for every degree n ≥ 21.
-- Compare the three-image assertion for variable m and n ≥ m+2 in project note 2891398.

namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {X : Type} [DecidableEq X] (G : Subgroup (Perm X)) (a b : X)

def Star (x : X) : Prop := swap a b * swap a x ∈ G

lemma transport {x : X} (hx : Star G a b x) (g : Perm X) (hg : g ∈ G)
    (ga : g a = a) (gb : g b = b) : Star G a b (g x) := by
  have t := G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
  rw [← mul_assoc, mul_swap_eq_swap_mul g a b, ga, gb, mul_assoc (swap a b) g, mul_swap_eq_swap_mul g a x,
    ga] at t
  simp only [mul_assoc, mul_inv_cancel, mul_one] at t
  exact t

lemma stars [Fintype X] (h : ∀ x, x ≠ a → x ≠ b → Star G a b x) :
    alternatingGroup X ≤ G := by
  have ha (x : X) (hx : x ≠ a) : Star G a b x := by
    by_cases hx' : x = b
    · simp [Star,hx']
    exact h x hx hx'
  have pair (x y : X) (hx : x ≠ a) (hy : y ≠ a) : swap a x * swap a y ∈ G := by
    have m := G.mul_mem (G.inv_mem (ha x hx)) (ha y hy)
    simpa only [mul_inv_rev,swap_inv,mul_assoc,swap_mul_self_mul] using m
  have all (x y : X) (hne : x ≠ y) : swap a b * swap x y ∈ G := by
    by_cases hx : x = a
    · subst x; exact ha y hne.symm
    by_cases hy : y = a
    · subst y; rw [swap_comm x]; exact ha x hne
    have u := G.mul_mem (ha x hx) (pair y x hy hx)
    rw [mul_assoc, ← mul_assoc (swap a x), mul_swap_eq_swap_mul (swap a x) a y, swap_apply_left,
      swap_apply_of_ne_of_ne hy hne.symm, mul_assoc, swap_mul_self, mul_one] at u
    exact u
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro f hf
  change f.IsThreeCycle at hf
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [hf.card_support]; decide : 0 < f.support.card)
  have he := hf.eq_swap_mul_swap_iff_mem_support.mpr hx
  have hx' := mem_support.mp hx
  have m := G.mul_mem (G.inv_mem (all x (f x) hx'.symm))
    (all (f x) (f (f x)) (f.injective.ne hx'.symm))
  simp only [mul_inv_rev,swap_inv,mul_assoc,swap_mul_self_mul] at m
  exact he.symm ▸ m

/-- Two permutations whose supports meet only at c produce an isolated
three-cycle, irrespective of how many other cycles they carry. -/
lemma seed (s t : Perm X) (hs : s ∈ G) (ht : t ∈ G) (c : X)
    (sc : s c = a) (tc : t c = b) (ac : a ≠ c) (bc : b ≠ c) (ab : a ≠ b)
    (sep : ∀ x, s x ≠ x → t x ≠ x → x = c) : Star G a b c := by
  have sa : t a = a := by
    by_contra h
    exact ac (sep a (fun e => ac (s.injective (e.trans sc.symm))) h)
  have tb : s b = b := by
    by_contra h
    exact bc (sep b h (fun e => bc (t.injective (e.trans tc.symm))))
  have id : t*s = swap a b * swap a c * (s*t) := by
    ext x
    simp only [mul_apply]
    by_cases eq : x = c
    · subst x; rw [sc,tc,sa,tb,swap_apply_of_ne_of_ne ab.symm bc,swap_apply_right]
    by_cases es : s x = c
    · have et : t x = x := by
        by_contra h
        exact eq (sep x (fun p => eq (p.symm.trans es)) h)
      rw [es,tc,et,es,swap_apply_right,swap_apply_left]
    by_cases et : t x = c
    · have ex : s x = x := by
        by_contra h
        exact eq (sep x h (fun p => eq (p.symm.trans et)))
      rw [ex,et,sc,swap_apply_left,swap_apply_of_ne_of_ne ac.symm bc.symm]
    have xa : s (t x) ≠ a := fun e => et (s.injective (e.trans sc.symm))
    have xb : s (t x) ≠ b := fun e => eq (t.injective ((s.injective (e.trans tb.symm)).trans tc.symm))
    have xc : s (t x) ≠ c := by
      by_cases h : t x = x
      · rwa [h]
      have h' : s (t x) = t x := by
        by_contra ne
        exact et (sep _ ne (t.injective.ne h))
      rwa [h']
    rw [swap_apply_of_ne_of_ne xa xc, swap_apply_of_ne_of_ne xa xb]
    by_cases h : t x = x
    · rw [h]
      by_cases e : s x = x
      · rw [e,h]
      by_contra w
      exact es (sep _ (s.injective.ne e) w)
    have e : s x = x := by
      by_contra w
      exact eq (sep x w h)
    rw [e]
    exact (by by_contra w; exact et (sep _ w (t.injective.ne h)) : s (t x) = t x).symm
  have u := G.mul_mem (G.mul_mem ht hs) (G.inv_mem (G.mul_mem hs ht))
  rw [id, mul_inv_cancel_right] at u
  exact u

end TwoCopies

namespace TwoCopies
open Equiv Equiv.Perm Subgroup
abbrev A := alternatingGroup (Fin 21)
abbrev Grid (k n : ℕ) := (Fin 21 × Fin k) ↪ Fin n

variable {k n : ℕ}

noncomputable def act (e : Grid k n) : A →* Perm (Fin n) :=
  (viaEmbeddingHom e).comp {
    toFun := fun g => prodCongr g.val (Equiv.refl (Fin k))
    map_one' := by apply Equiv.ext; intro x; rfl
    map_mul' := by intro x y; apply Equiv.ext; intro z; rfl }

lemma atCell (e : Grid k n) (g : A) (j : Fin 21) (i : Fin k) :
    act e g (e (j,i)) = e (g.val j,i) :=
  viaEmbedding_apply _ _ _

lemma moved (e : Grid k n) (g : A) (x : Fin n) (h : act e g x ≠ x) :
    ∃ (j : Fin 21) (i : Fin k), e (j,i) = x ∧ g.val j ≠ j := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨j,i⟩,rfl⟩ := hx
    refine ⟨j,i,rfl,fun he => h ?_⟩
    rw [atCell,he]
  exact (h (viaEmbedding_apply_of_notMem _ _ _ hx)).elim

lemma combine (e : Grid k n) {k' : ℕ} (f : Grid k' n)
    (h : alternatingGroup (Fin n) ≤ (act e).range ⊔ (act f).range) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  have good (g : A →* Perm (Fin n)) (x : A) : g x ∈ alternatingGroup (Fin n) := by
    have le := Abelianization.commutator_subset_ker (sign.comp g)
    rw [commutator_alternatingGroup_eq_top (by simp)] at le
    exact show sign (g x) = 1 from le (mem_top x)
  let u := (act e).codRestrict _ (good (act e))
  let v := (act f).codRestrict _ (good (act f))
  refine ⟨u,v,?_⟩
  apply (map_subtype_inj (H := alternatingGroup (Fin n))).mp
  apply le_antisymm (Subgroup.map_mono le_top)
  rw [Subgroup.map_sup, ← MonoidHom.range_comp, ← MonoidHom.range_comp,
    MonoidHom.range_eq_map (alternatingGroup (Fin n)).subtype |>.symm, range_subtype]
  exact h

lemma motion (r s : Fin 21) (hr : r.val < 19) (hs : s.val < 19) :
    ∃ g : A, g.val r = s ∧ ∀ j : Fin 21, g.val j ≠ j → j.val < 19 := by
  by_cases eq : r = s
  · refine ⟨1,eq,fun j h => (h rfl).elim⟩
  obtain ⟨z,hz,rz,sz⟩ : ∃ z : Fin 21, z.val < 19 ∧ r ≠ z ∧ s ≠ z := by
    by_cases h : r = 0 ∨ s = 0
    · by_cases l : r = 1 ∨ s = 1
      · exact ⟨2,by decide,by omega,by omega⟩
      exact ⟨1,by decide,by omega,by omega⟩
    exact ⟨0,by decide,by omega,by omega⟩
  let g : A := ⟨swap r z * swap r s, (isThreeCycle_swap_mul_swap_same rz eq sz.symm).mem_alternatingGroup⟩
  refine ⟨g,?_,?_⟩
  · change (swap r z * swap r s) r = s
    rw [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm eq) sz]
  intro j hj
  by_contra hn
  apply hj
  change (swap r z * swap r s) j = j
  rw [mul_apply,swap_apply_of_ne_of_ne (by omega : j ≠ r) (by omega : j ≠ s),
    swap_apply_of_ne_of_ne (by omega : j ≠ r) (by omega : j ≠ z)]

lemma row (G : Subgroup (Perm (Fin n))) (a b : Fin n) (e : Grid k n)
    (inc : (act e).range ≤ G)
    (quiet : ∀ (j : Fin 21) (i : Fin k), j.val < 19 → e (j,i) ≠ a ∧ e (j,i) ≠ b)
    (i : Fin k) (r s : Fin 21) (hr : r.val < 19) (hs : s.val < 19)
    (h : Star G a b (e (r,i))) : Star G a b (e (s,i)) := by
  obtain ⟨g,ge,small⟩ := motion r s hr hs
  have fix : act e g a = a ∧ act e g b = b := by
    constructor
    · by_contra w
      obtain ⟨j,l,p,q⟩ := moved e g a w
      exact (quiet j l (small j q)).1 p
    · by_contra w
      obtain ⟨j,l,p,q⟩ := moved e g b w
      exact (quiet j l (small j q)).2 p
  have u := transport G a b h _ (inc ⟨g,rfl⟩) fix.1 fix.2
  rwa [atCell,ge] at u

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ}

structure Size (k n : ℕ) : Prop where
  many : 2 ≤ k
  lo : 21*k ≤ n
  hi : n ≤ 34*k+2

def offset (k n : ℕ) : ℕ := n - 2 - 19*k

def raw (j : Fin 21) (i : Fin k) : ℕ := j.val*k+i.val

lemma raw_lt {j : Fin 21} {r : ℕ} (i : Fin k) (h : j.val < r) : raw j i < r*k := by
  calc raw j i < j.val*k + k := Nat.add_lt_add_left i.isLt _
       _ = (j.val+1)*k := (Nat.succ_mul _ _).symm
       _ ≤ _ := Nat.mul_le_mul_right _ h

lemma raw_eq {j s : Fin 21} {i t : Fin k} (h : raw j i = raw s t) :
    j = s ∧ i = t := by
  have e : j = s := by
    apply Fin.ext
    rcases lt_trichotomy j.val s.val with l|l|l
    · have a := raw_lt i l
      rw [h] at a
      exact (Nat.not_lt_of_le (Nat.le_add_right _ _) a).elim
    · exact l
    have a := raw_lt t l
    rw [← h] at a
    exact (Nat.not_lt_of_le (Nat.le_add_right _ _) a).elim
  subst s
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩

/-- Each row has 19 active cells. Leave a gap of length n-2-19k after
the cut. The two unused columns in row zero hold the fixed points,
and the remaining unused cells sit inside the gap. -/
def place (n cut : ℕ) (j : Fin 21) (i : Fin k) : ℕ :=
  if j.val < 19 then
    if raw j i < cut then raw j i else raw j i + offset k n
  else if i.val = 0 then n - 2 + (j.val - 19)
  else cut + (2*i.val - 2) + (j.val - 19)

lemma bound (h : Size k n) (cut : ℕ) (hc : cut ≤ 19*k) (j : Fin 21) (i : Fin k) :
    place n cut j i < n := by
  have := h.lo
  have b := h.many
  unfold place offset
  split
  · next l => have u := raw_lt i l; split <;> omega
  · split <;> omega

lemma occupied (h : Size k n) (cut : ℕ) (_hc : cut ≤ 19*k)
    (j : Fin 21) (i : Fin k) (hj : j.val < 19) :
    place n cut j i < n-2 ∧ (place n cut j i < cut ∨ cut + offset k n ≤ place n cut j i) := by
  have := h.lo
  have b := h.many
  have u := raw_lt i hj
  unfold place offset
  rw [if_pos hj]
  split <;> omega

lemma gap (h : Size k n) (cut : ℕ)
    (j : Fin 21) (i : Fin k) (hj : ¬ j.val < 19) :
    n-2 ≤ place n cut j i ∨ (cut ≤ place n cut j i ∧ place n cut j i < cut+offset k n) := by
  have := h.lo
  unfold place offset
  rw [if_neg hj]
  split <;> omega

def layout (h : Size k n) (cut : ℕ) (hc : cut ≤ 19*k) : Grid k n where
  toFun := fun p => ⟨place n cut p.1 p.2,bound h cut hc p.1 p.2⟩
  inj' := by
    rintro ⟨j,i⟩ ⟨s,t⟩ e
    have eq : place n cut j i = place n cut s t := congrArg Fin.val e
    have lo := h.lo
    by_cases hj : j.val < 19 <;> by_cases hs : s.val < 19
    · have w : raw j i = raw s t := by
        unfold place offset at eq
        rw [if_pos hj,if_pos hs] at eq
        split at eq <;> split at eq <;> omega
      exact Prod.ext (raw_eq w).1 (raw_eq w).2
    · have u := occupied h cut hc j i hj
      have v := gap h cut s t hs
      omega
    · have u := occupied h cut hc s t hs
      have v := gap h cut j i hj
      omega
    · unfold place at eq
      rw [if_neg hj,if_neg hs] at eq
      apply Prod.ext <;> simp only <;> split at eq <;> split at eq <;> omega

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ} [NeZero k]

def leftCol (i : Fin k) : Perm (Fin 21) := if i = 0 then swap 2 6 else 1

def rightRow (j : Fin 21) : Perm (Fin k) := if j = 1 then Equiv.addRight 1 else 1

def F (h : Size k n) : Grid k n :=
  (prodCongrLeft leftCol).toEmbedding.trans (layout h (19*k) le_rfl)

def B (h : Size k n) : Grid k n :=
  (prodCongrRight rightRow).toEmbedding.trans (layout h (4*k) (by omega))

def fstPt (h : Size k n) : Fin n := ⟨n-2, by have := h.lo; have := h.many; omega⟩
def sndPt (h : Size k n) : Fin n := ⟨n-1, by have := h.lo; have := h.many; omega⟩
def pivot (h : Size k n) : Fin n := ⟨2*k, by have := h.lo; have := h.many; omega⟩

lemma factF (h : Size k n) (j : Fin 21) (i : Fin k) :
    (F h (j,i)).val = place n (19*k) (leftCol i j) i := rfl
lemma factB (h : Size k n) (j : Fin 21) (i : Fin k) :
    (B h (j,i)).val = place n (4*k) j (rightRow j i) := rfl

lemma permSmall (i : Fin k) (j : Fin 21) (hj : j.val < 19) : (leftCol i j).val < 19 := by
  unfold leftCol
  split
  · exact (by decide : ∀ a : Fin 21, a.val < 19 → (swap (2 : Fin 21) 6 a).val < 19) j hj
  exact hj

lemma bridge0 (h : Size k n) (i : Fin k) : F h (0,i) = B h (0,i) := by
  apply Fin.ext
  have hu : leftCol i 0 = 0 := by unfold leftCol; split <;> decide
  have hv : rightRow 0 i = i := by simp [rightRow]
  rw [factF,factB,hu,hv]
  simp [place,raw,show i.val < 19*k by omega,show i.val < 4*k by omega]

lemma bridge1 (h : Size k n) (i : Fin k) : F h (1,i+1) = B h (1,i) := by
  apply Fin.ext
  have hu : leftCol (i+1) 1 = 1 := by unfold leftCol; split <;> decide
  have hv : rightRow 1 i = i + 1 := by simp [rightRow]
  rw [factF,factB,hu,hv]
  simp [place,raw,show k+(i+1).val < 19*k by omega,show k+(i+1).val < 4*k by omega]

lemma cover (h : Size k n) (x : Fin n) (hx : x.val < n-2) :
    (∃ (j : Fin 21) (i : Fin k), j.val < 19 ∧ F h (j,i) = x) ∨
    (∃ (j : Fin 21) (i : Fin k), j.val < 19 ∧ B h (j,i) = x) := by
  have many := h.many
  have lo := h.lo
  have hi := h.hi
  have cells (y : ℕ) (hy : y < 19*k) :
      ∃ (j : Fin 21) (i : Fin k), j.val < 19 ∧ raw j i = y := by
    have div : y/k < 19 := (Nat.div_lt_iff_lt_mul (by omega)).2 hy
    refine ⟨⟨y/k,by omega⟩,⟨y%k,Nat.mod_lt _ (by omega)⟩,div,?_⟩
    change y/k*k + y%k = y
    rw [Nat.mul_comm, Nat.div_add_mod]
  by_cases le : x.val < 19*k
  · obtain ⟨j,i,hj,he⟩ := cells x.val le
    refine Or.inl ⟨leftCol i j,i,permSmall i j hj,Fin.ext ?_⟩
    have inv : leftCol i (leftCol i j) = j := by unfold leftCol; split <;> simp
    rw [factF,inv,place,if_pos hj,he,if_pos le]
  · have eq : x.val - offset k n + offset k n = x.val := by unfold offset; omega
    obtain ⟨j,i,hj,he⟩ := cells (x.val - offset k n) (by unfold offset; omega)
    refine Or.inr ⟨j,(rightRow j)⁻¹ i,hj,Fin.ext ?_⟩
    rw [factB, show rightRow j ((rightRow j)⁻¹ i) = i by simp,place,if_pos hj,he,if_neg (by unfold offset; omega),eq]

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ} [NeZero k]

def leftCycle : A := ⟨swap 6 7 * swap 6 19, (isThreeCycle_swap_mul_swap_same
  (by decide : (6 : Fin 21) ≠ 7) (by decide : (6 : Fin 21) ≠ 19) (by decide)).mem_alternatingGroup⟩
def rightCycle : A := ⟨swap 2 3 * swap 2 20, (isThreeCycle_swap_mul_swap_same
  (by decide : (2 : Fin 21) ≠ 3) (by decide : (2 : Fin 21) ≠ 20) (by decide)).mem_alternatingGroup⟩

lemma whereLeft (h : Size k n) (x : Fin n) (m : act (F h) leftCycle x ≠ x) :
    x = pivot h ∨ (6*k ≤ x.val ∧ x.val < n-2) ∨ x = fstPt h := by
  obtain ⟨j,i,rfl,hj⟩ := moved _ _ _ m
  have or := (by decide : ∀ j : Fin 21, leftCycle.val j ≠ j → j = 6 ∨ j = 7 ∨ j = 19) j hj
  have lo := h.lo
  have many := h.many
  rcases or with rfl|rfl|rfl
  · by_cases eq : i = 0
    · subst i
      left; apply Fin.ext
      rw [factF,show leftCol (0 : Fin k) 6 = 2 by simp [leftCol]]
      simp [place,raw,pivot,show 2*k < 19*k by omega]
    have w : leftCol i 6 = 6 := by simp [leftCol,eq]
    right; left
    rw [factF,w]
    simp [place,raw,show 6*k+i.val < 19*k by omega]
    omega
  · right; left
    have w : leftCol i 7 = 7 := by unfold leftCol; split <;> decide
    rw [factF,w]
    simp [place,raw,show 7*k+i.val < 19*k by omega]
    omega
  · right
    have w : leftCol i 19 = 19 := by unfold leftCol; split <;> decide
    by_cases eq : i.val = 0
    · right; apply Fin.ext; rw [factF,w]; simp [place,eq,fstPt]
    left; rw [factF,w]; simp [place,eq]; omega

lemma whereRight (h : Size k n) (x : Fin n) (m : act (B h) rightCycle x ≠ x) :
    x.val < 6*k ∨ x = sndPt h := by
  obtain ⟨j,i,rfl,hj⟩ := moved _ _ _ m
  have or := (by decide : ∀ j : Fin 21, rightCycle.val j ≠ j → j = 2 ∨ j = 3 ∨ j = 20) j hj
  have many := h.many
  rcases or with rfl|rfl|rfl
  · left; rw [factB]; simp [rightRow,place,raw,show 2*k+i.val < 4*k by omega]; omega
  · left; rw [factB]; simp [rightRow,place,raw,show 3*k+i.val < 4*k by omega]; omega
  · by_cases eq : i.val = 0
    · right; apply Fin.ext; rw [factB]; simp [rightRow,place,eq,sndPt]; omega
    left; rw [factB]; simp [rightRow,place,eq]; omega

lemma leftZero (h : Size k n) : F h (6,0) = pivot h := by
  have many := h.many
  apply Fin.ext
  rw [factF,show leftCol (0 : Fin k) 6 = 2 by simp [leftCol]]
  simp [place,raw,pivot,show 2*k < 19*k by omega]

lemma initial (h : Size k n) (G : Subgroup (Perm (Fin n)))
    (f : (act (F h)).range ≤ G) (b : (act (B h)).range ≤ G) :
    Star G (fstPt h) (sndPt h) (pivot h) := by
  have lo := h.lo
  have many := h.many
  have w : B h (2,0) = pivot h := by
    apply Fin.ext; rw [factB]; simp [place,rightRow,raw,pivot,show 2*k < 4*k by omega]
  have va : (fstPt h).val = n-2 := rfl
  have vb : (sndPt h).val = n-1 := rfl
  have vc : (pivot h).val = 2*k := rfl
  apply seed _ _ _ _ _ (f ⟨leftCycle,rfl⟩) (b ⟨rightCycle,rfl⟩)
  · rw [← leftZero h,atCell,show leftCycle.val 6 = 19 by decide]
    apply Fin.ext
    rw [factF,show leftCol (0 : Fin k) 19 = 19 by unfold leftCol; split <;> decide]
    simp [place,fstPt]
  · rw [← w,atCell,show rightCycle.val 2 = 20 by decide]
    apply Fin.ext; rw [factB]; simp [rightRow,place,sndPt]; omega
  · omega
  · omega
  · omega
  intro x sx tx
  rcases whereLeft h x sx with he|hl|he
  · exact he
  · have u := whereRight h x tx; omega
  · have u := whereRight h x tx; omega

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {k n : ℕ}

theorem large (h : Size k n) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  have many := h.many
  have lo := h.lo
  have : NeZero k := ⟨by omega⟩
  let G := (act (F h)).range ⊔ (act (B h)).range
  let P := Star G (fstPt h) (sndPt h)
  have va : (fstPt h).val = n-2 := rfl
  have vb : (sndPt h).val = n-1 := rfl
  have qf (j : Fin 21) (i : Fin k) (hj : j.val < 19) :
      F h (j,i) ≠ fstPt h ∧ F h (j,i) ≠ sndPt h := by
    have e : (F h (j,i)).val < n-2 := (occupied h (19*k) le_rfl _ i (permSmall i j hj)).1
    omega
  have qb (j : Fin 21) (i : Fin k) (hj : j.val < 19) :
      B h (j,i) ≠ fstPt h ∧ B h (j,i) ≠ sndPt h := by
    have e : (B h (j,i)).val < n-2 := (occupied h (4*k) (by omega) _ (rightRow j i) hj).1
    omega
  have rf := row G _ _ (F h) le_sup_left qf
  have rb := row G _ _ (B h) le_sup_right qb
  have reach (l : ℕ) (hl : l < k) : P (F h (0,⟨l,hl⟩)) := by
    induction l with
    | zero =>
      apply rf 0 6 0 (by decide) (by decide)
      rw [leftZero]
      exact initial h G le_sup_left le_sup_right
    | succ l ih =>
      let i : Fin k := ⟨l, by omega⟩
      have s : P (B h (0,i)) := by rw [← bridge0]; exact ih i.isLt
      have t := rb i 0 1 (by decide) (by decide) s
      rw [← bridge1] at t
      have step : i+1 = (⟨l+1,hl⟩ : Fin k) := Fin.ext (Fin.val_add_one_of_lt' hl)
      rw [step] at t
      exact rf _ 1 0 (by decide) (by decide) t
  apply combine (F h) (B h)
  apply stars G (fstPt h) (sndPt h)
  intro x xa xb
  rcases cover h x (by omega) with ⟨j,i,hj,rfl⟩|⟨j,i,hj,rfl⟩
  · exact rf i 0 j (by decide) hj (reach i.val i.isLt)
  apply rb i 0 j (by decide) hj
  rw [← bridge0]
  exact reach i.val i.isLt

end TwoCopies
namespace TwoCopies
open Equiv Equiv.Perm Subgroup
variable {n : ℕ}

lemma triple (e : Grid 1 n) (x y z : Fin n)
    (hx : x ∈ Set.range e) (hy : y ∈ Set.range e) (hz : z ∈ Set.range e)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    swap x y * swap x z ∈ (act e).range := by
  obtain ⟨⟨a,i⟩,rfl⟩ := hx
  obtain ⟨⟨b,j⟩,rfl⟩ := hy
  obtain ⟨⟨c,l⟩,rfl⟩ := hz
  have ej : j = i := Subsingleton.elim _ _
  have el : l = i := Subsingleton.elim _ _
  subst j l
  have ab : a ≠ b := by rintro rfl; contradiction
  have ac : a ≠ c := by rintro rfl; contradiction
  have bc : b ≠ c := by rintro rfl; contradiction
  let g : A := ⟨swap a b * swap a c,(isThreeCycle_swap_mul_swap_same ab ac bc).mem_alternatingGroup⟩
  refine ⟨g,Equiv.ext fun t => ?_⟩
  have commute (p q u : Fin 21) :
      swap (e (p,i)) (e (q,i)) (e (u,i)) = e (swap p q u,i) := by
    by_cases ep : u = p
    · subst u; rw [swap_apply_left,swap_apply_left]
    by_cases eq : u = q
    · subst u; rw [swap_apply_right,swap_apply_right]
    rw [swap_apply_of_ne_of_ne (e.injective.ne (by simp [ep] : (u,i) ≠ (p,i)))
      (e.injective.ne (by simp [eq] : (u,i) ≠ (q,i))),swap_apply_of_ne_of_ne ep eq]
  by_cases h : t ∈ Set.range e
  · obtain ⟨⟨u,m⟩,rfl⟩ := h
    obtain rfl : m = i := Subsingleton.elim _ _
    rw [atCell,mul_apply,mul_apply,commute,commute]
  · have ne (p : Fin 21) : t ≠ e (p,i) := fun he => h ⟨(p,i),he.symm⟩
    rw [mul_apply,swap_apply_of_ne_of_ne (ne a) (ne c),swap_apply_of_ne_of_ne (ne a) (ne b)]
    by_contra ht
    obtain ⟨p,m,hm,_⟩ := moved e g t ht
    exact h ⟨(p,m),hm⟩

def interval (d : ℕ) (h : d+21 ≤ n) : Grid 1 n where
  toFun := fun p => ⟨d+p.1.val,by omega⟩
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have eq : d+i.val = d+j.val := congrArg Fin.val he
    exact Prod.ext (Fin.ext (Nat.add_left_cancel eq)) (Subsingleton.elim u v)

lemma inside (d : ℕ) (h : d+21 ≤ n) (x : Fin n) (lo : d ≤ x.val) (hi : x.val < d+21) :
    x ∈ Set.range (interval d h) :=
  ⟨(⟨x.val-d,by omega⟩,0),Fin.ext (Nat.add_sub_of_le lo)⟩

theorem small (lo : 21 ≤ n) (hi : n ≤ 41) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨20,by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hc : c.val = 20 := rfl
  let e := interval (n := n) 0 (by omega)
  let f := interval (n := n) (n-21) (by omega)
  let G := (act e).range ⊔ (act f).range
  have pre (x : Fin n) (u : x.val < 21) : x ∈ Set.range e := inside _ _ x (by omega) (by omega)
  have tail (x : Fin n) (u : n-21 ≤ x.val) : x ∈ Set.range f := inside _ _ x u (by omega)
  have first (x : Fin n) (xa : x ≠ a) (xb : x ≠ b) (xx : x.val < 21) : Star G a b x :=
    (show (act e).range ≤ G from le_sup_left) (triple e a b x (pre a (by omega))
      (pre b (by omega)) (pre x xx) (by omega) xa.symm xb.symm)
  apply combine e f
  apply stars G a b
  intro x xa xb
  by_cases xx : x.val < 21
  · exact first x xa xb xx
  obtain ⟨y,hy,yl,yc,yx⟩ : ∃ y : Fin n, n-21 ≤ y.val ∧ 2 ≤ y.val ∧ y ≠ c ∧ y ≠ x := by
    by_cases hn : n ≤ 40
    · refine ⟨⟨19,by omega⟩,?_,?_,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff] <;> omega
    by_cases ex : x.val = 21
    · refine ⟨⟨22,by omega⟩,?_,?_,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff] <;> omega
    refine ⟨⟨21,by omega⟩,?_,?_,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff] <;> omega
  have mem : swap c y * swap c x ∈ G := (show (act f).range ≤ G from le_sup_right)
    (triple f c y x (tail c (by omega)) (tail y hy) (tail x (by omega)) yc.symm (by omega) yx)
  have fix (t : Fin n) (ht : t.val < 2) : (swap c y * swap c x) t = t := by
    rw [mul_apply,swap_apply_of_ne_of_ne (by omega : t ≠ c) (by omega : t ≠ x),
      swap_apply_of_ne_of_ne (by omega : t ≠ c) (by omega : t ≠ y)]
  have w := transport G a b (first c (by omega) (by omega) (by omega)) _ mem
    (fix a (by omega)) (fix b (by omega))
  rwa [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (by omega : x ≠ c) yx.symm] at w

theorem generate (n : ℕ) (hn : 21 ≤ n) :
    ∃ u v : A →* alternatingGroup (Fin n), u.range ⊔ v.range = ⊤ := by
  by_cases h : n ≤ 41
  · exact small hn h
  exact large (k := n/21) ⟨by omega,by omega,by omega⟩

end TwoCopies

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R2.H2 :=
  TwoCopies.generate
