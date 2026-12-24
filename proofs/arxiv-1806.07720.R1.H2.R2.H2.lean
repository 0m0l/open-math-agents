import OMAReductions.R_arxiv_1806_07720_R1_H2_R2

/- Credit: Astra 6.3 Medium.
From each edge of a loose quadrangle reserve its first private vertex.
Use these four vertices as new joints. Between joints i and i+1 put the
remaining private vertices of edge i+2 followed by the joint i+3.
The resulting edge closes a triangle with the two old edges i and i+1.
Consequently a blue quadrangle with no blue triangle gives a red one. -/

open Finset OMA.S_arxiv_1806_07720
namespace Pivot

def home (d j : ℕ) := j=0 ∨ j=d ∨ j=2*d ∨ j=3*d
instance (d j) : Decidable (home d j) := by unfold home;infer_instance

def raw (d j : ℕ) := if home d j then j+1 else j+2*d+1
def perm (d j : ℕ) := raw d j % (4*d)
def part (d j : ℕ) := if j=0 ∨ j=d then j+1 else j+2*d+1

lemma rem {d i : ℕ} (h : i < 8*d) :
    i % (4*d) = if i < 4*d then i else i - 4*d := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

lemma inj_perm {d : ℕ} (h : 2 ≤ d) : Set.InjOn (perm d) (Set.Iio (d*4)) := by
  intro a p b q e
  simp only [Set.mem_Iio] at p q
  have bnd (x) (m : x < d*4) : raw d x < 8*d := by unfold raw;split <;> omega
  unfold perm at e
  rw [rem (bnd a p),rem (bnd b q)] at e
  by_cases aa : home d a <;> by_cases bb : home d b <;>
    simp only [raw,aa,bb,↓reduceIte] at e <;> unfold home at aa bb <;> split_ifs at e <;> omega

def tri (d j : ℕ) :=
  if j=0 then 1 else if j=1 then 0 else if j=d+1 then 2*d else
  if j < 2*d then j else if j=2*d then d+1 else j+1

lemma tri_small {d j : ℕ} (h : 2 ≤ d) (u : j < d*3) : tri d j < 4*d := by
  unfold tri;split_ifs <;>omega

lemma inj_tri {d : ℕ} (h : 2 ≤ d) : Set.InjOn (tri d) (Set.Iio (d*3)) := by
  intro a p b q e
  unfold tri at e
  split_ifs at e <;> omega

lemma perm_part {d i j : ℕ} (h : 2 ≤ d) (l : i<4) (u : j ≤ d) :
    perm d ((i*d+j)%(d*4)) = (i*d+part d j)%(4*d) := by
  by_cases w : i*d+j < d*4
  · rw [Nat.mod_eq_of_lt w]
    have t : home d (i*d+j) ↔ j=0 ∨ j=d := by
      unfold home;interval_cases i <;> omega
    unfold perm raw part
    by_cases a : j=0 ∨ j=d
    · rw [if_pos (t.mpr a),if_pos a,add_assoc]
    · rw [if_neg (mt t.mp a),if_neg a,add_assoc,add_assoc,add_assoc]
  have m : i=3 ∧ j=d := by interval_cases i <;>omega
  obtain ⟨rfl,z⟩ := m; subst j
  rw [show 3*d+d = d*4 by omega,Nat.mod_self]
  unfold perm raw part
  rw [if_pos (by unfold home;omega),if_pos (by omega),show 3*d+(d+1) = 1+4*d by omega,Nat.add_mod_right]


variable {d : ℕ} {α : Type} [DecidableEq α]

def face (d m i : ℕ) (f : ℕ → α) :=
  (range (d+1)).image fun j => f ((i*d+j)%(d*m))

lemma face0 (h : 2 ≤ d) (f : ℕ → α) :
    face d 3 0 (f ∘ tri d) = (range (d+1)).image f := by
  have aux (j) (m : j < d+1) : tri d j = if j=0 then 1 else if j=1 then 0 else j := by
    unfold tri;split_ifs <;> omega
  ext x
  simp only [face,mem_image,mem_range,Function.comp_apply,zero_mul,zero_add]
  constructor
  · rintro ⟨j,m,rfl⟩
    rw [Nat.mod_eq_of_lt (by omega : j<d*3),aux j m]
    exact ⟨_,by split_ifs <;> omega,rfl⟩
  · rintro ⟨j,m,rfl⟩
    let y := if j=0 then 1 else if j=1 then 0 else j
    have l : y < d+1 := by by_cases a : j=0 <;> by_cases b : j=1 <;> simp [y,a,b] <;> omega
    refine ⟨y,l,?_⟩
    rw [Nat.mod_eq_of_lt (by omega : y<d*3),aux y l]
    congr 1
    by_cases a : j=0 <;> by_cases b : j=1 <;> simp [y,a,b] <;> omega

lemma face1 (h : 2 ≤ d) (f : ℕ → α) :
    face d 3 1 (f ∘ tri d) = (range (d+1)).image (fun j => f (d+j)) := by
  let swap (j : ℕ) := if j=1 then d else if j=d then 1 else j
  have sz (j) (m : j < d+1) : swap j < d+1 := by unfold swap;split_ifs <;>omega
  have eq (j) (m : j < d+1) : tri d ((1*d+j)%(d*3)) = d+swap j := by
    rw [Nat.mod_eq_of_lt (by omega : 1*d+j<d*3)]
    unfold tri swap;split_ifs <;>omega
  ext x
  simp only [face,mem_image,mem_range,Function.comp_apply]
  constructor
  · rintro ⟨j,m,rfl⟩
    rw [eq j m]
    exact ⟨_,sz j m,rfl⟩
  · rintro ⟨j,m,rfl⟩
    refine ⟨swap j,sz j m,?_⟩
    rw [eq _ (sz j m),show swap (swap j) = j by unfold swap;split_ifs <;>omega]

lemma face2 (h : 2 ≤ d) (f : ℕ → α) :
    face d 3 2 (f ∘ tri d) = (range (d+1)).image (fun j => f (part d j)) := by
  let swap (j : ℕ) := if j=0 then d else if j=d then 0 else j
  have sz (j) (m : j < d+1) : swap j < d+1 := by unfold swap;split_ifs <;>omega
  have eq (j) (m : j < d+1) : tri d ((2*d+j)%(d*3)) = part d (swap j) := by
    by_cases z : j=d
    · subst j
      rw [show 2*d+d = d*3 by omega,Nat.mod_self]
      unfold tri part swap;split_ifs <;>omega
    rw [Nat.mod_eq_of_lt (by omega : 2*d+j<d*3)]
    unfold tri part swap;split_ifs <;>omega
  ext x
  simp only [face,mem_image,mem_range,Function.comp_apply]
  constructor
  · rintro ⟨j,m,rfl⟩
    rw [eq j m]
    exact ⟨_,sz j m,rfl⟩
  · rintro ⟨j,m,rfl⟩
    refine ⟨swap j,sz j m,?_⟩
    rw [eq _ (sz j m),show swap (swap j) = j by unfold swap;split_ifs <;>omega]


variable {N : ℕ}

lemma rotate_inj (h : 2 ≤ d) {f : ℕ → Fin N} (inj : Set.InjOn f (Set.Iio (d*4)))
    {i : ℕ} (p : i<4) :
    Set.InjOn (fun j => f ((i*d+j)%(4*d))) (Set.Iio (4*d)) := by
  intro a u b v e
  have t : i*d < 4*d := by interval_cases i <;> omega
  simp only [Set.mem_Iio] at u v
  have ok (j : ℕ) : (i*d+j)%(4*d) ∈ Set.Iio (d*4) := by
    rw [Set.mem_Iio,mul_comm d]
    exact Nat.mod_lt _ (by omega)
  have x := inj (ok a) (ok b) e
  rw [rem (by omega : i*d+a<8*d),rem (by omega : i*d+b<8*d)] at x
  split_ifs at x <;>omega

lemma transform (h : 2 ≤ d) (col : Finset (Fin N) → Bool)
    (blue : HasCycle N (d+1) 4 col false) (none : ¬ HasCycle N (d+1) 3 col false) :
    HasCycle N (d+1) 4 col true := by
  unfold HasCycle at *
  simp only [Nat.add_sub_cancel] at *
  obtain ⟨f,inj,edges⟩ := blue
  refine ⟨f ∘ perm d,?_,?_⟩
  · intro a p b q eq
    have ok (x) : perm d x ∈ Set.Iio (d*4) := by
      rw [Set.mem_Iio,mul_comm d]
      exact Nat.mod_lt _ (by omega)
    exact inj_perm h p q (inj (ok _) (ok _) eq)
  intro i l
  let g (j) := f ((i*d+j)%(4*d))
  have z : face d 4 i (f ∘ perm d) = (range (d+1)).image fun j => g (part d j) := by
    apply image_congr
    intro j r
    dsimp only [Function.comp_apply]
    rw [perm_part h l (Nat.le_of_lt_succ (mem_range.mp r))]
  by_contra w
  apply none
  refine ⟨g ∘ tri d,?_,?_⟩
  · intro a p b q eq
    exact inj_tri h p q (rotate_inj h inj l (tri_small h p) (tri_small h q) eq)
  intro k m
  change col (face d 3 k (g ∘ tri d)) = false
  interval_cases k
  · rw [face0 h]
    simpa only [g,mul_comm d 4] using edges i l
  · rw [face1 h]
    by_cases u : i=3
    · subst i
      have e (j) : g (d+j) = f ((0*d+j)%(d*4)) := by
        unfold g
        rw [show 3*d+(d+j) = j+4*d by omega,Nat.add_mod_right,zero_mul,zero_add,mul_comm d]
      simp_rw [e]
      exact edges _ (by decide : 0<4)
    · have e (j) : g (d+j) = f (((i+1)*d+j)%(d*4)) := by
        unfold g
        rw [add_mul,one_mul,add_assoc,mul_comm d 4]
      simp_rw [e]
      exact edges _ (by omega : i+1<4)
  · rw [face2 h,←z]
    exact Bool.eq_false_iff.mpr w

lemma lower (h : 2 ≤ d) (small : N ≤ d*4) :
    ¬ RamseyProp (d+1) 4 3 N := by
  let col (e : Finset (Fin N)) : Bool := decide (∀ x ∈ e, x.val ≠ 0)
  intro r
  rcases r col with ⟨f,inj,c⟩|⟨f,inj,c⟩
  · simp only [Nat.add_sub_cancel] at inj c
    have pos (x : Fin (d*4)) : (f x.val).val ≠ 0 := by
      have a := x.isLt
      let i := if x.val<d then 0 else if x.val<2*d then 1 else if x.val<3*d then 2 else 3
      have u : i<4 ∧ i*d ≤ x.val ∧ x.val < i*d+d := by unfold i;split_ifs <;> omega
      apply of_decide_eq_true (c i u.1) (f x.val)
      refine mem_image.mpr ⟨x.val-i*d,mem_range.mpr (by omega),?_⟩
      rw [Nat.add_sub_of_le u.2.1,Nat.mod_eq_of_lt a]
    let g (x : Fin (d*4)) : Fin (N-1) := ⟨(f x.val).val-1,by have := pos x; have := (f x.val).isLt;omega⟩
    have gi : Function.Injective g := by
      intro x y eq
      refine Fin.ext (inj x.isLt y.isLt (Fin.ext ?_))
      have u : (f x.val).val-1 = (f y.val).val-1 := congrArg Fin.val eq
      have := pos x
      have := pos y
      omega
    have u := Fintype.card_le_of_injective _ gi
    simp only [Fintype.card_fin] at u
    omega
  · simp only [Nat.add_sub_cancel] at inj c
    have zero (i : ℕ) (l : i<3) :
        ∃ j ≤ d, (f ((i*d+j)%(d*3))).val = 0 := by
      have w := c i l
      simp [col] at w
      obtain ⟨j,p,q⟩ := w
      exact ⟨j,by omega,q⟩
    obtain ⟨a,ha,u⟩ := zero 0 (by decide)
    obtain ⟨b,hb,v⟩ := zero 1 (by decide)
    obtain ⟨c,hc,w⟩ := zero 2 (by decide)
    rw [zero_mul,zero_add,Nat.mod_eq_of_lt (by omega : a<d*3)] at u
    rw [one_mul,Nat.mod_eq_of_lt (by omega : d+b<d*3)] at v
    have e := inj (show a ∈ Set.Iio (d*3) by simp;omega)
      (show d+b ∈ Set.Iio (d*3) by simp;omega) (Fin.ext (u.trans v.symm))
    have r := inj (show a ∈ Set.Iio (d*3) by simp;omega)
      (show (2*d+c)%(d*3) ∈ Set.Iio (d*3) from Nat.mod_lt _ (by omega)) (Fin.ext (u.trans w.symm))
    by_cases l : c=d
    · rw [l,show 2*d+d = d*3 by omega,Nat.mod_self] at r
      omega
    rw [Nat.mod_eq_of_lt (by omega : 2*d+c<d*3)] at r
    omega

end Pivot


open Pivot

theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R2.H2 := by
  intro k h upper
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have p : 2 ≤ d := by omega
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
  constructor
  · intro col
    by_cases m : HasCycle (d*4+1) (d+1) 3 col false
    · exact Or.inr m
    exact Or.inl ((upper col).elim id (fun y => transform p col y m))
  intro N m
  by_contra! bad
  exact lower p (by omega : N≤d*4) m
