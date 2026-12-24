import OMAReductions.R_oeis_a399970_R1
import Mathlib
namespace QuadCount
open Finset
variable {d : ℕ}

private def closed (S : Finset (ZMod d)) : Prop :=
  (∀ a ∈ S, a^2=1) ∧ (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)

private def grow (S : Finset (ZMod d)) (u : ZMod d) :=
  S ∪ S.image (fun a => u*a)

private theorem enlarge {S : Finset (ZMod d)} {u : ZMod d}
    (c : closed S) (hu : u^2=1) (out : u ∉ S) :
    closed (grow S u) ∧ (grow S u).card = 2*S.card := by
  have inv (a : ZMod d) : u*(u*a)=a := by rw [←mul_assoc,←sq,hu,one_mul]
  have inj : Function.Injective (fun a => u*a) := by
    intro x y he
    simpa only [inv] using congrArg (fun z => u*z) he
  have disj : Disjoint S (S.image (fun a => u*a)) := by
    apply disjoint_left.mpr
    intro x hx z
    obtain ⟨a,ha,rfl⟩ := mem_image.mp z
    have := c.2 _ hx _ ha
    rw [mul_assoc,←sq,c.1 _ ha,mul_one] at this
    exact out this
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact c.1 _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [mul_pow,hu,c.1 _ hx,mul_one]
  · have mem (a) (ha : a ∈ S) : u*a ∈ grow S u := mem_union_right _ (mem_image_of_mem _ ha)
    intro a ha b hb
    rcases mem_union.mp ha with h|h
    · rcases mem_union.mp hb with t|t
      · exact mem_union_left _ (c.2 _ h _ t)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp t
      rw [mul_left_comm]
      exact mem _ (c.2 _ h _ hy)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hb with t|t
    · rw [mul_assoc]
      exact mem _ (c.2 _ hx _ t)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp t
    rw [mul_mul_mul_comm,←sq,hu,one_mul]
    exact mem_union_left _ (c.2 _ hx _ hy)
  · unfold grow
    rw [card_union_of_disjoint disj,card_image_of_injective _ inj,two_mul]

private theorem avoid {S : Finset (ZMod d)} {u v : ZMod d} (hu : u^2=1)
    (a : v ∉ S) (b : u*v ∉ S) : v ∉ grow S u := by
  intro h
  rcases mem_union.mp h with t|t
  · exact a t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp t
  rw [←mul_assoc,←sq,hu,one_mul] at b
  exact b hx

private theorem sep {x y : ℕ} (a : 0 < x) (b : x < y) (c : x+y < d)
    (hx : (x:ZMod d)^2=1) :
    (x:ZMod d)*y ∉ ({1,-1} : Finset (ZMod d)) := by
  simp only [mem_insert,mem_singleton]
  intro h
  rcases h with h|h
  · have eq : (y:ZMod d) = x := by linear_combination (x:ZMod d)*h - (y:ZMod d)*hx
    have e := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by omega : y < d),ZMod.val_natCast_of_lt (by omega : x < d)] at e
    omega
  · have eq : ((x+y:ℕ):ZMod d)=0 := by
      rw [Nat.cast_add]
      linear_combination (x:ZMod d)*h - (y:ZMod d)*hx
    exact (not_le_of_gt c) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp eq))

theorem sixteen [NeZero d] {x y z : ℕ} (lo : 1 < x) (xy : x < y) (yz : y < z) (hi : y+z < d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1) (hz : (z:ZMod d)^2=1)
    (h : ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1)) :
    16 ≤ (univ.filter fun v : ZMod d => v^2=1).card := by
  let S : Finset (ZMod d) := {1,-1}
  have c : closed S := by
    constructor
    · intro a ha
      simp only [S,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp
    intro a ha b hb
    simp only [S,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [S]
  have n : (1:ZMod d) ≠ -1 := by
    intro t
    have z : ((2:ℕ):ZMod d)=0 := by push_cast;linear_combination t
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  have s : S.card=2 := by simp [S,n]
  have out (u : ℕ) (l : 1 < u) (b : 1+u < d) : (u:ZMod d) ∉ S := by
    simpa [S] using (sep (by decide : 0 < 1) l b (by simp))
  obtain ⟨cx,sx⟩ := enlarge c hx (out x lo (by omega))
  obtain ⟨cy,sy⟩ := enlarge cx hy (avoid hx (out y (by omega) (by omega))
    (sep (by omega) xy (by omega) hx))
  have zn := avoid hx (out z (by omega) (by omega)) (sep (by omega) (by omega) (by omega) hx)
  have last : (x:ZMod d)*(y*z) ∉ S := by simpa [S,mul_assoc] using h
  obtain ⟨cz,sz⟩ := enlarge cy hz (avoid hy zn (avoid hx (sep (by omega) yz hi hy) last))
  rw [sy,sx,s] at sz
  exact le_trans (le_of_eq sz.symm) (card_le_card fun a ha =>
    mem_filter.mpr ⟨mem_univ _,cz.1 a ha⟩)

end QuadCount

theorem OMA.solution : OMA.R_oeis_a399970_R1.H3 := by
  intro d x y z hd lo xy yz hi hx hy hz h
  exact QuadCount.sixteen lo xy yz hi hx hy hz h
