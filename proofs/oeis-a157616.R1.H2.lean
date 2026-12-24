import OMAReductions.R_oeis_a157616_R1
import Mathlib

/-!
# A157616: upper bound for alternating walks from a corner

On an even board a walk longer than Wilson's bound forces a complete
pair of rows in the horizontal matching and a complete pair of columns
in the vertical matching. Their intersection would be a four-cycle.
On an odd board we count visits to the smallest coordinate parity class.
-/

namespace CornerBound
open Finset OMA.S_oeis_a157616

/-- If more than k(b-1) objects occupy k rows of b slots, some row is full. -/
theorem full {k b l : ℕ} (row slot : ℕ → ℕ)
    (hr : ∀ i < l, row i < k) (hs : ∀ i < l, slot i < b)
    (inj : ∀ i < l, ∀ j < l, row i = row j → slot i = slot j → i = j)
    (large : k*(b-1) < l) :
    ∃ r < k, ∀ j < b, ∃ i < l, row i = r ∧ slot i = j := by
  have count := card_eq_sum_card_fiberwise (s:=range l) (t:=range k) (f:=row)
    (fun i hi => mem_range.mpr (hr i (mem_range.mp hi)))
  rw [card_range] at count
  by_contra bad
  apply (not_le.mpr large)
  rw [count]
  calc
    _ ≤ ∑ _r ∈ range k, (b-1) := by
      apply sum_le_sum
      intro r hr'
      let s := (range l).filter fun i => row i = r
      have sub : s.image slot ⊆ range b := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (hs i (mem_range.mp (mem_filter.mp hi).1))
      have ne : ¬range b ⊆ s.image slot := by
        intro h
        apply bad
        refine ⟨r,mem_range.mp hr',fun j hj => ?_⟩
        obtain ⟨i,hi,e⟩ := mem_image.mp (h (mem_range.mpr hj))
        exact ⟨i,mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2,e⟩
      have h := card_lt_card (show s.image slot ⊂ range b from ⟨sub,ne⟩)
      have f : Set.InjOn slot s := by
        intro i hi j hj e
        obtain ⟨a,c⟩ := mem_filter.mp hi
        obtain ⟨d,g⟩ := mem_filter.mp hj
        exact inj i (mem_range.mp a) j (mem_range.mp d) (c.trans g.symm) e
      rw [card_image_of_injOn f, card_range] at h
      exact Nat.le_sub_one_of_lt h
    _ = _ := by simp

def Edge (p : ℕ → Cell) (m : ℕ) (x y : Cell) : Prop :=
  ∃ a b : ℕ, a < m ∧ b < m ∧ Step a b ∧ p a = x ∧ p b = y

/-- Disjoint horizontal edges in a pair of rows use distinct slots.
In a full row the last pair is forced, then all its predecessors. -/
theorem rows {k l m d : ℕ} (p : ℕ → Cell)
    (bounds : ∀ i < m, (p i).1 < 2*k ∧ (p i).2 < 2*k)
    (inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (ends : ∀ i < l, 2*i+d+1 < m)
    (dir : ∀ i < l, HStep (p (2*i+d)) (p (2*i+d+1)))
    (large : k*(2*k-1) < l) :
    ∃ r < k, ∀ a < 2, ∀ j < k, Edge p m (2*r+a,2*j) (2*r+a,2*j+1) := by
  let y := fun i => (p (2*i+d)).1
  let x := fun i => min (p (2*i+d)).2 (p (2*i+d+1)).2
  have pair (i) (hi : i < l) :
      ∃ a b, 2*i+d ≤ a ∧ a ≤ 2*i+d+1 ∧ 2*i+d ≤ b ∧ b ≤ 2*i+d+1 ∧
        Step a b ∧ p a = (y i,x i) ∧ p b = (y i,x i+1) := by
    obtain ⟨hs,he⟩ := dir i hi
    rcases hs with h|h
    · refine ⟨2*i+d,2*i+d+1,by omega,by omega,by omega,by omega,Or.inl rfl,?_,?_⟩
      all_goals apply Prod.ext <;> dsimp [y,x] <;> omega
    · refine ⟨2*i+d+1,2*i+d,by omega,by omega,by omega,by omega,Or.inr rfl,?_,?_⟩
      all_goals apply Prod.ext <;> dsimp [y,x] <;> omega
  have sep (i) (hi : i < l) (j) (hj : j < l) (e : y i = y j)
      (h : x i ≤ x j+1) (g : x j ≤ x i+1) : i = j := by
    obtain ⟨a,b,ha,hb,hc,hd,_,pa,pb⟩ := pair i hi
    obtain ⟨c,f,hc',hd',hf,hg,_,pc,pf⟩ := pair j hj
    have u := ends i hi
    have v := ends j hj
    rcases (show x i = x j ∨ x i = x j+1 ∨ x i+1 = x j by omega) with he|he|he
    · have := inj a (by omega) c (by omega) (by rw [pa,pc,e,he]); omega
    · have := inj a (by omega) f (by omega) (by rw [pa,pf,e,he]); omega
    · have := inj b (by omega) c (by omega) (by rw [pb,pc,e,he]); omega
  have small (i) (hi : i < l) : x i+1 < 2*k ∧ y i < 2*k := by
    obtain ⟨a,b,_,_,_,hb,_,_,e⟩ := pair i hi
    have z := bounds b (by have := ends i hi; omega)
    rw [e] at z
    exact z.symm
  obtain ⟨r,hr,all⟩ := full (k:=k) (l:=l) (b:=2*k)
    (fun i => y i / 2) (fun i => 2*(x i/2)+y i%2)
    (by intro i hi; have := small i hi; omega)
    (by intro i hi; have := small i hi; omega)
    (by intro i hi j hj e h; exact sep i hi j hj (by omega) (by omega) (by omega)) large
  refine ⟨r,hr,?_⟩
  intro a ha
  have cover (j) (hj : j < k) : ∃ i < l, y i = 2*r+a ∧ x i / 2 = j := by
    obtain ⟨i,hi,e,g⟩ := all (2*j+a) (by omega)
    exact ⟨i,hi,by omega,by omega⟩
  have exactSlot (t : ℕ) : ∀ j < k, k ≤ j+t+1 → ∃ i < l, y i = 2*r+a ∧ x i = 2*j := by
    induction t with
    | zero =>
      intro j hj h
      obtain ⟨i,hi,e,g⟩ := cover j hj
      have := small i hi
      exact ⟨i,hi,e,by omega⟩
    | succ t ih =>
      intro j hj h
      obtain ⟨i,hi,e,g⟩ := cover j hj
      refine ⟨i,hi,e,?_⟩
      by_cases last : j+1 < k
      · obtain ⟨b,hb,eb,gb⟩ := ih (j+1) last (by omega)
        by_contra bad
        have eq := sep i hi b hb (e.trans eb.symm) (by omega) (by omega)
        subst b; omega
      · have := small i hi; omega
  intro j hj
  obtain ⟨i,hi,e,g⟩ := exactSlot k j hj (by omega)
  obtain ⟨b,c,_,hb,_,hc,s,u,v⟩ := pair i hi
  have := ends i hi
  exact ⟨b,c,by omega,by omega,s,by rw [u,e,g],by rw [v,e,g]⟩

theorem evenBoard {k m : ℕ} (p : ℕ → Cell)
    (bounds : ∀ i < m, (p i).1 < 2*k ∧ (p i).2 < 2*k)
    (inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (alt : ∀ i, i+2 < m →
      (VStep (p i) (p (i+1)) ∧ HStep (p (i+1)) (p (i+2))) ∨
      (HStep (p i) (p (i+1)) ∧ VStep (p (i+1)) (p (i+2)))) :
    m ≤ (2*k)^2 - 2*k + 2 := by
  by_contra big
  let l := k*(2*k-1)+1
  have len : 2*l < m := by
    unfold l
    rw [Nat.mul_sub, mul_one]
    have : (2*k)^2 = 2*(k*(2*k)) := by ring
    omega
  have different {a b : Cell} (v : VStep a b) (h : HStep a b) : False := by
    unfold VStep Step at v
    unfold HStep at h
    omega
  have repeatDir (i : ℕ) (hi : i+3 < m) :
      (VStep (p i) (p (i+1)) → VStep (p (i+2)) (p (i+3))) ∧
      (HStep (p i) (p (i+1)) → HStep (p (i+2)) (p (i+3))) := by
    rcases alt i (by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases alt (i+1) hi with ⟨c,d⟩|⟨c,d⟩
    · exact (different c b).elim
    · exact ⟨fun _ => d,fun h => (different a h).elim⟩
    · exact ⟨fun v => (different v a).elim, fun _ => d⟩
    · exact (different b c).elim
  have dirs : ∃ d e : ℕ, d ≤ 1 ∧ e ≤ 1 ∧
      (∀ i < l, HStep (p (2*i+d)) (p (2*i+d+1))) ∧
      (∀ i < l, VStep (p (2*i+e)) (p (2*i+e+1))) := by
    suffices ∃ d e : ℕ, d ≤ 1 ∧ e ≤ 1 ∧ HStep (p d) (p (d+1)) ∧ VStep (p e) (p (e+1)) by
      obtain ⟨d,e,hd,he,h,v⟩ := this
      refine ⟨d,e,hd,he,?_,?_⟩
      · intro i hi
        induction i with
        | zero => simpa
        | succ i ih =>
          rw [show 2*(i+1)+d=2*i+d+2 by omega]
          exact (repeatDir (2*i+d) (by omega)).2 (ih (by omega))
      · intro i hi
        induction i with
        | zero => simpa
        | succ i ih =>
          rw [show 2*(i+1)+e=2*i+e+2 by omega]
          exact (repeatDir (2*i+e) (by omega)).1 (ih (by omega))
    rcases alt 0 (by unfold l at len; omega) with ⟨v,h⟩|⟨h,v⟩
    · exact ⟨1,0,by decide,by decide,h,v⟩
    · exact ⟨0,1,by decide,by decide,h,v⟩
  obtain ⟨d,e,hd,he,h,v⟩ := dirs
  have large : k*(2*k-1) < l := Nat.lt_succ_self _
  obtain ⟨r,hr,hor⟩ := rows p bounds inj (by intros; omega) h large
  obtain ⟨c,hc,vert⟩ := rows (k:=k) (m:=m) (d:=e) (l:=l) (fun i => (p i).swap)
    (fun i hi => (bounds i hi).symm)
    (fun i hi j hj eq => inj i hi j hj (Prod.swap_injective eq))
    (by intros; omega) (fun i hi => v i hi) large
  obtain ⟨a,b,ha,hb,ab,pa,pb⟩ := hor 0 (by decide) c hc
  obtain ⟨u,w,hu,hw,uw,pu,pw⟩ := hor 1 (by decide) c hc
  obtain ⟨a',u',ha',hu',au,pa',pu'⟩ := vert 0 (by decide) r hr
  obtain ⟨b',w',hb',hw',bw,pb',pw'⟩ := vert 1 (by decide) r hr
  have ea := inj a ha a' ha' (by rw [pa]; exact Prod.swap_injective pa'.symm)
  have eb := inj b hb b' hb' (by rw [pb]; exact Prod.swap_injective pb'.symm)
  have eu := inj u hu u' hu' (by rw [pu]; exact Prod.swap_injective pu'.symm)
  have ew := inj w hw w' hw' (by rw [pw]; exact Prod.swap_injective pw'.symm)
  have aw : a ≠ w := by intro eq; rw [eq,pw] at pa; simp at pa
  have bu : b ≠ u := by intro eq; rw [eq,pu] at pb; simp at pb
  unfold Step at ab uw au bw
  omega

/-- Both coordinate parities flip every two steps. In particular, the
cells at times 4i+2 inject into the k by k set of odd-odd cells. -/
theorem oddBoard {k m : ℕ} (p : ℕ → Cell) (start : p 0 = (0,0))
    (bounds : ∀ i < m, (p i).1 < 2*k+1 ∧ (p i).2 < 2*k+1)
    (inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (alt : ∀ i, i+2 < m →
      (VStep (p i) (p (i+1)) ∧ HStep (p (i+1)) (p (i+2))) ∨
      (HStep (p i) (p (i+1)) ∧ VStep (p (i+1)) (p (i+2)))) :
    m ≤ (2*k+1)^2 - 2*(2*k+1) + 3 := by
  have parity (i : ℕ) (hi : 2*i < m) :
      (p (2*i)).1 % 2 = i%2 ∧ (p (2*i)).2 % 2 = i%2 := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      rw [show 2*(i+1) = 2*i+2 by omega] at hi ⊢
      have h := ih (by omega)
      have a := alt (2*i) hi
      unfold VStep HStep Step at a
      omega
  by_contra big
  have eq : (2*k+1)^2 = 4*(k*k)+4*k+1 := by ring
  have hm (i : ℕ) (hi : i < k*k+1) : 4*i+2 < m := by omega
  have odd (i : ℕ) (hi : i < k*k+1) :
      (p (4*i+2)).1 % 2 = 1 ∧ (p (4*i+2)).2 % 2 = 1 := by
    have g := parity (2*i+1) (by have := hm i hi; omega)
    rw [show 2*(2*i+1) = 4*i+2 by omega] at g
    omega
  let f := fun i => ((p (4*i+2)).1/2,(p (4*i+2)).2/2)
  have sub : (range (k*k+1)).image f ⊆ range k ×ˢ range k := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h := odd i (mem_range.mp hi)
    have b := bounds _ (hm i (mem_range.mp hi))
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f]; omega),mem_range.mpr (by dsimp [f]; omega)⟩
  have fi : Set.InjOn f (range (k*k+1)) := by
    intro i hi j hj e
    have u := odd i (mem_range.mp hi)
    have v := odd j (mem_range.mp hj)
    simp only [f, Prod.mk.injEq] at e
    have h := inj _ (hm i (mem_range.mp hi)) _ (hm j (mem_range.mp hj)) (by apply Prod.ext <;> omega)
    omega
  have c := card_le_card sub
  rw [card_image_of_injOn fi, card_product, card_range, card_range] at c
  omega

theorem bound (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ∈ cornerLengths n) : m ≤ wf n := by
  obtain ⟨p,start,bounds,inj,_,alt⟩ := hm
  unfold wf
  split
  · next e =>
      by_contra h
      have a := bounds 0 (by omega)
      have b := bounds 1 (by omega)
      have := inj 0 (by omega) 1 (by omega) (by apply Prod.ext <;> omega)
      omega
  · split
    · next h =>
        obtain ⟨k,rfl⟩ := h
        exact evenBoard p bounds inj alt
    · next h =>
        obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
        exact oddBoard p start bounds inj alt

end CornerBound

theorem OMA.solution : OMA.R_oeis_a157616_R1.H2 :=
  CornerBound.bound
