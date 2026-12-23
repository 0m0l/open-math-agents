import OMAReductions.R_mo_271115_R2

-- Credit: @vavo
-- uses note #2399420
-- Credit: @Katsurado
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9fa07382e7954b857d44d75f0b2a760ceaa5d81e/proofs/mo-271115.R8.H3.lean

/-! Common striped targets for the toroidal-board diameter proof. Credit: @Katsurado

The proof uses the cell, move, balance and step definitions from the project statement. -/

namespace ToroidalAverage
open Equiv Finset

abbrev P (n : ℕ) := Perm (Fin n)
abbrev place {n} (y : Fin (n+1)) (f : P n) : P (n+1) := Perm.decomposeFin.symm (y,f)

/-- Count the steps in which a new vertex is inserted as a singleton. -/
noncomputable def cuts : (n : ℕ) → P n → Nat
  | 0, _ => 0
  | n+1, f => cuts n (Perm.decomposeFin f).2 + if (Perm.decomposeFin f).1 = 0 then 1 else 0

private theorem cuts_place {n} (y : Fin (n+1)) (f : P n) :
    cuts (n+1) (place y f) = cuts n f + if y=0 then 1 else 0 := by simp [cuts,place]

theorem total_cuts (n : ℕ) :
    (∑ f : P n, (cuts n f : ℚ)) = (Fintype.card (P n) : ℚ) * harmonic n := by
  classical
  induction n with
  | zero => simp [cuts]
  | succ n ih =>
    have enum : (∑ f : P (n+1), (cuts (n+1) f : ℚ)) =
        ∑ y : Fin (n+1), ∑ f : P n, (cuts (n+1) (place y f) : ℚ) := by
      rw [← Perm.decomposeFin.symm.sum_comp (fun f : P (n+1) => (cuts (n+1) f : ℚ))]
      exact Fintype.sum_prod_type _
    rw [enum]
    simp_rw [cuts_place, Nat.cast_add]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih, Fintype.card_fin,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [harmonic_succ]
    simp only [P, Fintype.card_perm, Fintype.card_fin,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one]
    field_simp

/-- The canonical rotation expressed using a labeling of the vertices. -/
def full {n} (g : P n) : Prop :=
  ∃ e : P n, ∀ x, e (g x) = finRotate n (e x)

theorem relabel {n} (e f g : P n) (h : ∀ x, e (f x)=g (e x))
    (y x : Fin (n+1)) :
    place 0 e (place y f x) = place (place 0 e y) g (place 0 e x) := by
  induction x using Fin.cases with
  | zero => simp
  | succ x =>
    rw [Perm.decomposeFin_symm_apply_succ, (place 0 e).injective.map_swap]
    simp [place, h]

theorem insert_full {n} [NeZero n] (y : Fin n) (f : P n) (hf : full f) :
    full (place y.succ f) := by
  obtain ⟨e,he⟩ := hf
  let k := e.trans (Equiv.subRight (e y))
  have good (x) : k (f x)=finRotate n (k x) := by
    change e (f x)-e y=finRotate n (e x-e y)
    rw [he,finRotate_apply,finRotate_apply]
    abel
  have ky : k y=0 := sub_self _
  refine ⟨place 0 k, fun x => ?_⟩
  rw [relabel k f _ good y.succ x]
  have dest : place 0 k y.succ = 1 := by simp [place, ky]
  rw [dest, finRotate_succ_eq_decomposeFin]

private theorem approximate {n : ℕ} (f : P (n+1)) :
    ∃ (g : P (n+1)) (B : Finset (Fin (n+1))), full g ∧ B.Nonempty ∧
      B.card ≤ cuts (n+1) f ∧ ∀ x ∉ B, g x = f x := by
  classical
  induction n with
  | zero =>
    refine ⟨f, {0}, ⟨1, fun x => Fin.ext (by omega)⟩, singleton_nonempty _, ?_, ?_⟩
    · have z : (Perm.decomposeFin f).1=0 := Subsingleton.elim _ _
      simp [cuts,z]
    · intros; rfl
  | succ n ih =>
    obtain ⟨⟨p,t⟩,rfl⟩ := Perm.decomposeFin.symm.surjective f
    obtain ⟨g,B,hg,hn,hc,agrees⟩ := ih t
    let C := B.image Fin.succ
    have cs : C.card=B.card := card_image_of_injective _ (Fin.succ_injective _)
    have cne : C.Nonempty := hn.image _
    have zero : 0 ∉ C := by simp [C]
    induction p using Fin.cases with
    | zero =>
      obtain ⟨a,ha⟩ := hn
      refine ⟨place (g a).succ g, insert 0 C, insert_full _ _ hg, insert_nonempty _ _, ?_, ?_⟩
      · simpa [card_insert_of_notMem zero,cs,cuts_place] using Nat.add_le_add_right hc 1
      · intro x
        induction x using Fin.cases with
        | zero => simp
        | succ x =>
          intro outside
          have old : x ∉ B := fun hx => outside (mem_insert_of_mem (mem_image_of_mem _ hx))
          have diff : (g x).succ ≠ (g a).succ := fun eq => old (g.injective (Fin.succ_injective _ eq) ▸ ha)
          simp only [Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.refl_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) diff, agrees x old]
    | succ y =>
      refine ⟨place y.succ g, C, insert_full _ _ hg, cne, ?_, ?_⟩
      · simpa only [cs,cuts_place,if_neg (Fin.succ_ne_zero _),Nat.add_zero] using hc
      · intro x
        induction x using Fin.cases with
        | zero => simp [place]
        | succ x =>
          intro outside
          have old : x ∉ B := fun hx => outside (mem_image_of_mem _ hx)
          simp only [Perm.decomposeFin_symm_apply_succ,agrees x old]

/-- The same relabeling works for every given list of target permutations. -/
private theorem common {n} {I : Type*} [Fintype I] (f : I → P n) :
    ∃ rho : P n, (∑ i : I, (cuts n (rho * f i) : ℚ)) ≤ (Fintype.card I : ℚ)*harmonic n := by
  classical
  have slice (i : I) : (∑ rho : P n, (cuts n (rho*f i) : ℚ)) =
      (Fintype.card (P n) : ℚ) * harmonic n :=
    (Equiv.sum_comp (Equiv.mulRight (f i)) (fun s => (cuts n s : ℚ))).trans (total_cuts n)
  have total : (∑ rho : P n, ∑ i : I, (cuts n (rho*f i) : ℚ)) =
      (Fintype.card (P n) : ℚ) * ((Fintype.card I : ℚ)* harmonic n) := by
    rw [sum_comm]
    simp_rw [slice]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring
  by_contra! bad
  have gt := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α:=P n)) (fun rho _ => bad rho)
  rw [sum_const,card_univ,nsmul_eq_mul,total] at gt
  exact (lt_irrefl _) gt

/-- Simultaneously approximate a family of desired row permutations by full rotations.
The average total error bound is exact as an upper bound before rounding. -/
theorem near_rotations {n : ℕ} {I : Type*} [Fintype I] (f : I → P (n+1)) :
    ∃ (rho : P (n+1)) (e : I → P (n+1)),
      (∑ i : I, (((univ : Finset (Fin (n+1))).filter
        (fun x => e i (rho (f i x)) ≠ finRotate (n+1) (e i x))).card : ℚ)) ≤
        (Fintype.card I : ℚ)*harmonic (n+1) := by
  classical
  obtain ⟨rho, h⟩ := common f
  have one (i : I) := approximate (rho * f i)
  choose g B fullg _ sizes good using one
  choose e relabels using fullg
  refine ⟨rho,e,(sum_le_sum (fun i _ => ?_)).trans h⟩
  apply Nat.cast_le.mpr
  apply (card_le_card ?_).trans (sizes i)
  intro x hx
  by_contra out
  apply (mem_filter.mp hx).2
  simpa only [good i x out,Perm.mul_apply] using relabels i x

end ToroidalAverage

namespace ToroidalRainbow
open Finset Equiv
variable {E R : Type*} [DecidableEq E] [DecidableEq R] [Fintype R]

private def fiber (s : Finset E) (a : E → R) (r : R) := s.filter (fun e => a e = r)

omit [DecidableEq E] in
private theorem matching (s : Finset E) (row color : E → R) {k : ℕ}
    (rows : ∀ r, (fiber s row r).card = k+1) (colors : ∀ c, (fiber s color c).card = k+1) :
    ∃ (g : R → E) (f : Perm R), ∀ r, g r ∈ s ∧ row (g r) = r ∧ color (g r) = f r := by
  classical
  let nbr := fun r => (fiber s row r).image color
  have hall (X : Finset R) : X.card ≤ (X.biUnion nbr).card := by
    let Y := X.biUnion nbr
    have subset : s.filter (fun p => row p ∈ X) ⊆ s.filter (fun p => color p ∈ Y) := by
      intro p hp
      obtain ⟨p_in,r_in⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨p_in,mem_biUnion.mpr ⟨row p,r_in,
        mem_image_of_mem color (mem_filter.mpr ⟨p_in,rfl⟩)⟩⟩
    have count := card_le_card subset
    rw [← sum_card_fiberwise_eq_card_filter s X row, ← sum_card_fiberwise_eq_card_filter s Y color] at count
    change (∑ r ∈ X, (fiber s row r).card) ≤ ∑ c ∈ Y, (fiber s color c).card at count
    simp only [rows, colors, sum_const,nsmul_eq_mul] at count
    exact Nat.le_of_mul_le_mul_right count (by omega)
  obtain ⟨f,hf,inside⟩ := (all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  have pins (r : R) : ∃ p ∈ s, row p=r ∧ color p=f r := by
    obtain ⟨p,inRow,col⟩ := mem_image.mp (inside r)
    exact ⟨p,(mem_filter.mp inRow).1,(mem_filter.mp inRow).2,col⟩
  choose g belong hitR hitC using pins
  exact ⟨g,Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
    fun r => ⟨belong r,hitR r,hitC r⟩⟩

private theorem drop_card (s : Finset E) (g : R → E) (belongs : ∀ r, g r ∈ s)
    (a : E → R) (f : Perm R) (labels : ∀ r, a (g r) = f r) (y : R) :
    (fiber (s \ (univ.image g)) a y).card = (fiber s a y).card - 1 := by
  classical
  let p := g (f.symm y)
  have ay : a p=y := (labels _).trans (f.apply_symm_apply y)
  have eq : fiber (s \ univ.image g) a y = (fiber s a y).erase p := by
    ext x
    simp only [fiber,mem_filter,mem_sdiff,mem_erase]
    constructor
    · rintro ⟨⟨hx,out⟩,hy⟩
      exact ⟨fun h => out (h ▸ mem_image_of_mem g (mem_univ (f.symm y))),hx,hy⟩
    · rintro ⟨ne,hx,hy⟩
      refine ⟨⟨hx,?_⟩,hy⟩
      rintro hin
      obtain ⟨r,_,hr⟩ := mem_image.mp hin
      have fr : f r=y := (labels r).symm.trans (hr ▸ hy)
      exact ne (hr.symm.trans (congrArg g (f.injective (fr.trans (f.apply_symm_apply y).symm))))
  rw [eq]
  exact card_erase_of_mem (mem_filter.mpr ⟨belongs _,ay⟩)

private theorem partition (k : ℕ) (s : Finset E) (row color : E → R)
    (rows : ∀ r, (fiber s row r).card = k) (colors : ∀ c, (fiber s color c).card = k) :
    ∃ (p : Fin k → R → E) (f : Fin k → Perm R),
      (∀ i r, p i r ∈ s ∧ row (p i r)=r ∧ color (p i r)=f i r) ∧
      ∀ r, Function.Injective (fun i => p i r) := by
  classical
  induction k generalizing s with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨g,f,hg⟩ := matching s row color rows colors
    let t := s \ univ.image g
    have belongs := fun r => (hg r).1
    have rt (r) : (fiber t row r).card = k := by
      rw [drop_card s g belongs row (Equiv.refl _) (fun j => (hg j).2.1),rows]
      rfl
    have ct (c) : (fiber t color c).card = k := by
      rw [drop_card s g belongs color f (fun j => (hg j).2.2),colors]
      rfl
    obtain ⟨rest,perms,hr,distinct⟩ := ih t rt ct
    refine ⟨Fin.cons g rest, Fin.cons f perms, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hg
      | succ i =>
        intro r
        simpa using And.intro (mem_sdiff.mp (hr i r).1).1 (hr i r).2
    · intro r
      have neq (i) : rest i r ≠ g r := fun h =>
        (mem_sdiff.mp (hr i r).1).2 (h ▸ mem_image_of_mem g (mem_univ r))
      intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => intro; rfl
        | succ j => exact fun eq => ((neq j) eq.symm).elim
      | succ i =>
        induction j using Fin.cases with
        | zero => exact fun eq => ((neq i) eq).elim
        | succ j => exact fun eq => congrArg Fin.succ (distinct r eq)

/-- Each row's column slots are a permutation of all indices, and each index sees every color. -/
theorem board {n : ℕ} (A : Fin n × Fin n → Fin n)
    (balanced : ∀ c, ((univ : Finset (Fin n × Fin n)).filter (fun p => A p=c)).card=n) :
    ∃ (slot : Fin n → Perm (Fin n)) (colors : Fin n → Perm (Fin n)),
      ∀ i r, A (r, slot r i) = colors i r := by
  classical
  have row (r : Fin n) : (fiber (univ : Finset (Fin n × Fin n)) Prod.fst r).card = n := by
    have eq : fiber (univ : Finset (Fin n × Fin n)) Prod.fst r =
        (univ : Finset (Fin n)).image (fun c => (r,c)) := by ext p; simp [fiber]; aesop
    rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,Fintype.card_fin]
  obtain ⟨p,f,hp,distinct⟩ := partition n univ Prod.fst A row balanced
  have inj (r : Fin n) : Function.Injective (fun i => (p i r).2) := by
    intro i j e
    apply distinct r
    exact Prod.ext ((hp i r).2.1.trans (hp j r).2.1.symm) e
  refine ⟨fun r => Equiv.ofBijective _ ⟨inj r,Finite.surjective_of_injective (inj r)⟩,f,?_⟩
  intro i r
  change A (r,(p i r).2)=f i r
  conv_lhs => arg 1; arg 1; rw [← (hp i r).2.1]
  exact (hp i r).2.2

end ToroidalRainbow

namespace ToroidalShuffle

open OMA.S_mo_271115

variable {n : ℕ} [NeZero n]

def rowPerm (s : Shifts n) : Equiv.Perm (Cell n) where
  toFun := shiftRows s
  invFun := shiftRows (-s)
  left_inv := by rintro ⟨r, c⟩; simp [shiftRows]
  right_inv := by rintro ⟨r, c⟩; simp [shiftRows]

def colPerm (s : Shifts n) : Equiv.Perm (Cell n) where
  toFun := shiftColumns s
  invFun := shiftColumns (-s)
  left_inv := by rintro ⟨r, c⟩; simp [shiftColumns]
  right_inv := by rintro ⟨r, c⟩; simp [shiftColumns]

def align (c : Shifts n) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Cell n) :=
  (rowPerm (fun r => e r - c r)).trans (colPerm (fun j => -e.symm j))

theorem align_on (c : Shifts n) (e : Equiv.Perm (Fin n)) (r : Fin n) :
    align c e (r, c r) = (0, e r) := by
  simp [align, rowPerm, colPerm, shiftRows, shiftColumns]

theorem align_off (c : Shifts n) (e : Equiv.Perm (Fin n)) (p : Cell n)
    (h : p.2 ≠ c p.1) : (align c e p).1 ≠ 0 := by
  intro hz
  let r := e.symm (align c e p).2
  have heq : align c e p = align c e (r, c r) := by
    rw [align_on]
    exact Prod.ext hz (by simp [r])
  have hp := (align c e).injective heq
  exact h (by rw [hp])

def cycleMoves (c : Shifts n) (e : Equiv.Perm (Fin n)) :
    List (Sum (Shifts n) (Shifts n)) :=
  let h : Shifts n := fun r => e r - c r
  let v : Shifts n := fun j => -e.symm j
  [.inl h, .inr v, .inl (fun r => if r = 0 then 1 else 0), .inr (-v), .inl (-h)]

theorem cycleMoves_length (c : Shifts n) (e : Equiv.Perm (Fin n)) :
    (cycleMoves c e).length = 5 := rfl

theorem cycleMoves_apply (c : Shifts n) (e : Equiv.Perm (Fin n)) (p : Cell n) :
    (cycleMoves c e).foldl advance p =
      if p.2 = c p.1 then
        let r := e.symm (e p.1 + 1)
        (r, c r)
      else p := by
  change (align c e).symm
    (shiftRows (fun r => if r = 0 then 1 else 0) (align c e p)) = _
  by_cases h : p.2 = c p.1
  · rcases p with ⟨r, j⟩
    change j = c r at h
    subst j
    simp only [ite_true, align_on, shiftRows]
    apply (align c e).injective
    simp [align_on]
  · rw [if_neg h]
    have hoff := align_off c e p h
    have same : shiftRows (fun r => if r = 0 then 1 else 0) (align c e p) = align c e p := by
      apply Prod.ext
      · rfl
      · simp [shiftRows, hoff]
    rw [same, Equiv.symm_apply_apply]

end ToroidalShuffle

namespace ToroidalShuffle
open OMA.S_mo_271115 Equiv
variable {n : ℕ} [NeZero n]

abbrev Move (n : ℕ) := Sum (Shifts n) (Shifts n)
abbrev Chain (n : ℕ) := List (Move n) × Shifts n

private def run (z : Chain n) : List (Move n) := z.1 ++ [.inl z.2]

private def addCycle (z : Chain n) (c : Shifts n) (e : Perm (Fin n)) : Chain n :=
  let h : Shifts n := fun r => e r - c r
  let v : Shifts n := fun j => -e.symm j
  (z.1 ++ [.inl (z.2+h),.inr v,.inl (fun r => if r=0 then 1 else 0),.inr (-v)],-h)

private theorem addCycle_apply (z : Chain n) (c : Shifts n) (e : Perm (Fin n)) (p : Cell n) :
    (run (addCycle z c e)).foldl advance p =
      (cycleMoves c e).foldl advance ((run z).foldl advance p) := by
  have merge (a b : Shifts n) (q : Cell n) :
      advance q (.inl (a+b)) = advance (advance q (.inl a)) (.inl b) := by
    rcases q with ⟨r,c⟩
    simp [advance,shiftRows,add_assoc]
  simp only [run,addCycle,cycleMoves,List.foldl_append,List.foldl_cons,List.foldl_nil,merge]

private def assemble (c : Fin n → Shifts n) (e : Fin n → Perm (Fin n)) : List (Fin n) → Chain n
  | [] => ([],0)
  | i :: rest => addCycle (assemble c e rest) (c i) (e i)

private theorem core_length (c : Fin n → Shifts n) (e : Fin n → Perm (Fin n)) (ids : List (Fin n)) :
    (assemble c e ids).1.length = 4*ids.length := by
  induction ids with
  | nil => rfl
  | cons i rest ih => simp [assemble,addCycle,ih,Nat.mul_add]

def rotation (e : Perm (Fin n)) := (e.trans (finRotate n)).trans e.symm

private theorem rotation_apply (e : Perm (Fin n)) (x : Fin n) :
    rotation e x = e.symm (e x+1) := by simp [rotation,finRotate_apply]

private theorem assembled_apply (slot : Fin n → Perm (Fin n)) (e : Fin n → Perm (Fin n))
    (ids : List (Fin n)) (nd : ids.Nodup) (i r : Fin n) :
    (run (assemble (fun j r => slot r j) e ids)).foldl advance (r,slot r i) =
      if i ∈ ids then (rotation (e i) r,slot (rotation (e i) r) i) else (r,slot r i) := by
  induction ids with
  | nil => simp [run,assemble,advance,shiftRows]
  | cons j rest ih =>
    obtain ⟨new,restnd⟩ := List.nodup_cons.mp nd
    rw [assemble,addCycle_apply,ih restnd,cycleMoves_apply]
    by_cases same : i=j
    · subst j
      simp [new,rotation_apply]
    · by_cases already : i ∈ rest
      · simp [same,already]
      · simp [same,already]

/-- Exactly 4n+1 half-moves implement a specified rotation on each row transversal. -/
theorem all_rotations (slot : Fin n → Perm (Fin n)) (e : Fin n → Perm (Fin n)) :
    ∃ path : List (Move n), path.length = 4*n+1 ∧ ∀ i r,
      path.foldl advance (r,slot r i) = (rotation (e i) r,slot (rotation (e i) r) i) := by
  let ids := (Finset.univ : Finset (Fin n)).toList
  refine ⟨run (assemble (fun j r => slot r j) e ids), ?_, ?_⟩
  · simp [run,core_length,ids]
  · intro i r
    simpa [ids] using assembled_apply slot e ids Finset.univ.nodup_toList i r

end ToroidalShuffle

namespace ToroidalShuffle
open OMA.S_mo_271115 Finset Equiv
variable {n : ℕ} [NeZero n]

private def landing (slot e : Fin n → Perm (Fin n)) : (Fin n × Fin n) ≃ Cell n where
  toFun p := let r := rotation (e p.1) p.2; (r,slot r p.1)
  invFun p := let i := (slot p.1).symm p.2; (i,(rotation (e i)).symm p.1)
  left_inv := by rintro ⟨i,r⟩; simp
  right_inv := by rintro ⟨r,c⟩; simp

private def afterBoard (slot f e : Fin n → Perm (Fin n)) (p : Cell n) : Fin n :=
  let x := (landing slot e).symm p
  f x.1 x.2

omit [NeZero n] in
private theorem landed (slot f e : Fin n → Perm (Fin n)) (x : Fin n × Fin n) :
    afterBoard slot f e (landing slot e x) = f x.1 x.2 := by simp [afterBoard]

private theorem endpoint (A : Cell n → Fin n) (slot f e : Fin n → Perm (Fin n))
    (color : ∀ i r, A (r,slot r i)=f i r) :
    ∃ path : List (Move n), path.length=4*n+1 ∧
      ∀ p, afterBoard slot f e (path.foldl advance p)=A p := by
  obtain ⟨path,len,acts⟩ := all_rotations slot e
  refine ⟨path,len,?_⟩
  rintro ⟨r,c⟩
  obtain ⟨i,rfl⟩ := (slot r).surjective c
  rw [acts]
  exact (landed slot f e (i,r)).trans (color i r).symm

private def wrong (rho : Perm (Fin n)) (A : Cell n → Fin n) :=
  univ.filter (fun p : Cell n => rho (A p) ≠ p.1)

omit [NeZero n] in
private theorem wrong_count (slot f e : Fin n → Perm (Fin n)) (rho : Perm (Fin n)) :
    (wrong rho (afterBoard slot f e)).card =
      ∑ i, ((univ : Finset (Fin n)).filter
        (fun x => e i (rho (f i x)) ≠ finRotate n (e i x))).card := by
  classical
  simp only [wrong,Finset.card_filter]
  rw [← (landing slot e).sum_comp (fun p : Cell n =>
    if rho (afterBoard slot f e p) ≠ p.1 then (1:Nat) else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r _
  rw [landed]
  change (if rho (f i r) ≠ (e i).symm (finRotate n (e i r)) then 1 else 0) = _
  have iff : rho (f i r) = (e i).symm (finRotate n (e i r)) ↔
      e i (rho (f i r)) = finRotate n (e i r) := by
    constructor
    · intro eq; rw [eq,Equiv.apply_symm_apply]
    · intro eq; exact (e i).injective (eq.trans ((e i).apply_symm_apply _).symm)
  exact if_congr (not_congr iff) rfl rfl

omit [NeZero n] in
private theorem mismatch_le (rho : Perm (Fin n)) (A B : Cell n → Fin n) :
    ((univ : Finset (Cell n)).filter (fun p => A p ≠ B p)).card ≤
      (wrong rho A).card + (wrong rho B).card := by
  apply (card_le_card (t:=wrong rho A ∪ wrong rho B) ?_).trans (card_union_le _ _)
  intro p hp
  have different := (mem_filter.mp hp).2
  by_cases h : rho (A p)=p.1
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun eq =>
      different (rho.injective (h.trans eq.symm))⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)

set_option maxHeartbeats 1000000 in
/-- The two five-move constructions, with all boundary merges, leave at most 2nH_n
differing cells. The paths act on the original row and column shifts. -/
theorem near_stripes {k : ℕ} (A B : Cell (k+1) → Fin (k+1)) (ha : balanced A) (hb : balanced B) :
    ∃ (left right : List (Move (k+1))) (A' B' : Cell (k+1) → Fin (k+1)),
      left.length=4*(k+1)+1 ∧ right.length=4*(k+1)+1 ∧
      (∀ p, A' (left.foldl advance p)=A p) ∧ (∀ p, B' (right.foldl advance p)=B p) ∧
      ((((univ : Finset (Cell (k+1))).filter (fun p => A' p ≠ B' p)).card : ℚ) ≤
        2*((k+1:Nat):ℚ)*harmonic (k+1)) := by
  classical
  obtain ⟨s₀,f₀,h₀⟩ := ToroidalRainbow.board A ha
  obtain ⟨s₁,f₁,h₁⟩ := ToroidalRainbow.board B hb
  let f (x : Bool × Fin (k+1)) := if x.1 then f₁ x.2 else f₀ x.2
  obtain ⟨rho,e,total⟩ := ToroidalAverage.near_rotations f
  let e₀ := fun i => e (false,i)
  let e₁ := fun i => e (true,i)
  obtain ⟨left,ll,la⟩ := endpoint A s₀ f₀ e₀ h₀
  obtain ⟨right,rl,ra⟩ := endpoint B s₁ f₁ e₁ h₁
  refine ⟨left,right,afterBoard s₀ f₀ e₀, afterBoard s₁ f₁ e₁,ll,rl,la,ra,?_⟩
  have count := mismatch_le rho (afterBoard s₀ f₀ e₀) (afterBoard s₁ f₁ e₁)
  apply (Nat.cast_le (α:=ℚ).mpr count).trans
  simp only [Nat.cast_add,wrong_count,Nat.cast_sum]
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at total
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at total
  conv_lhs => rw [add_comm]
  simpa only [f,Bool.false_eq_true,if_false,if_true,e₀,e₁,Nat.cast_add] using total

end ToroidalShuffle

namespace ToroidalFactors
open Finset Equiv
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- At most one image exits a selected set of any prescribed size. -/
private theorem frontier (s : Perm X) (k : ℕ) (hk : k ≤ s.support.card) :
    ∃ (T : Finset X) (z : X), T ⊆ s.support ∧ T.card=k ∧
      ∀ x ∈ T, s x ∈ insert z T := by
  classical
  induction k with
  | zero => exact ⟨∅,Classical.arbitrary X,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨T,z,subset,card,edge⟩ := ih (by omega)
    have available : ∃ a ∈ s.support, a ∉ T := exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨a,ha,fresh,old⟩ : ∃ a ∈ s.support, a ∉ T ∧ ∀ x ∈ T, s x ∈ insert a T := by
      by_cases outside : z ∈ s.support ∧ z ∉ T
      · exact ⟨z,outside.1,outside.2,edge⟩
      obtain ⟨a,ha,hf⟩ := available
      refine ⟨a,ha,hf,fun x hx => ?_⟩
      obtain eq | inside := mem_insert.mp (edge x hx)
      · have hz : z ∈ s.support := eq ▸ s.apply_mem_support.mpr (subset hx)
        exact mem_insert_of_mem (eq ▸ (by by_contra notin; exact outside ⟨hz,notin⟩ : z ∈ T))
      · exact mem_insert_of_mem inside
    refine ⟨insert a T,s a,insert_subset ha subset,by simp [fresh,card],?_⟩
    intro x hx
    obtain rfl | inside := mem_insert.mp hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (old x inside)

omit [Nonempty X] in
private theorem extend_on (s : Perm X) (T U : Finset X) (tu : T ⊆ U)
    (img : ∀ x ∈ T, s x ∈ U) :
    ∃ h : Perm X, h.support ⊆ U ∧ ∀ x ∈ T, h x = s x := by
  classical
  let points := (univ : Finset U).filter (fun i => i.val ∈ T)
  have maps : points.image (fun i : U => s i.val) ⊆ U := by
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact img _ (mem_filter.mp hx).2
  have inj : Set.InjOn (fun i : U => s i.val) points := by
    intro x _ y _ eq
    exact Subtype.ext (s.injective eq)
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq (Fintype.card_coe U) maps inj
  let h := Perm.ofSubtype g
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    by_contra out
    exact (Perm.mem_support.mp hx) (Perm.ofSubtype_apply_of_not_mem _ out)
  · intro x hx
    have xu := tu hx
    simpa only [h,Perm.ofSubtype_apply_of_mem _ xu] using
      hg (⟨x,xu⟩ : U) (mem_filter.mpr ⟨mem_univ _,hx⟩)

private theorem cut (s : Perm X) (k : ℕ) (hk : k ≤ s.support.card) :
    ∃ h : Perm X, h.support.card ≤ k+1 ∧ (h⁻¹*s).support.card + k ≤ s.support.card := by
  classical
  obtain ⟨T,z,subset,card,edge⟩ := frontier s k hk
  let U := (insert z T) ∩ s.support
  have tu : T ⊆ U := fun x hx => mem_inter.mpr ⟨mem_insert_of_mem hx,subset hx⟩
  have img (x) (hx : x∈T) : s x ∈ U := mem_inter.mpr ⟨edge x hx, s.apply_mem_support.mpr (subset hx)⟩
  obtain ⟨h,hs,agree⟩ := extend_on s T U tu img
  have small : U.card ≤ k+1 :=
    (card_le_card (show U ⊆ insert z T from inter_subset_left)).trans ((card_insert_le _ _).trans_eq (by rw [card]))
  refine ⟨h,(card_le_card hs).trans small,?_⟩
  have rem : (h⁻¹*s).support ⊆ s.support \ T := by
    intro x hx
    have moved := Perm.mem_support.mp hx
    change h.symm (s x) ≠ x at moved
    refine mem_sdiff.mpr ⟨?_,fun ht => moved (by rw [← agree x ht,h.symm_apply_apply])⟩
    by_contra out
    have sh : s x=x := Perm.notMem_support.mp out
    have hOut : x ∉ h.support := fun mem => out (mem_inter.mp (hs mem)).2
    have fixed := Perm.notMem_support.mp hOut
    exact moved (by rw [sh]; exact h.injective ((h.apply_symm_apply x).trans fixed.symm))
  have bound := card_le_card rem
  have diff := card_sdiff_add_card_eq_card subset
  omega

/-- A permutation moving at most b*w points is a product of at most b factors,
each moving at most w+1 points. The list product uses ordinary group multiplication. -/
theorem factor_batches (b w : Nat) (s : Perm X) (capacity : s.support.card ≤ b*w) :
    ∃ L : List (Perm X), L.prod=s ∧ L.length ≤ b ∧ ∀ h ∈ L, h.support.card ≤ w+1 := by
  classical
  induction b generalizing s with
  | zero =>
    have zero : s.support=∅ := card_eq_zero.mp (by omega)
    have id : s=1 := by ext x; exact Perm.notMem_support.mp (by simp [zero])
    exact ⟨[],by simpa using id.symm,by simp,by simp⟩
  | succ b ih =>
    by_cases small : s.support.card ≤ w
    · exact ⟨[s],by simp,by simp,by simpa using (show s.support.card ≤ w+1 by omega)⟩
    obtain ⟨h,hs,rem⟩ := cut s w (by omega)
    rw [Nat.succ_mul] at capacity
    obtain ⟨L,prod,len,bounds⟩ := ih (h⁻¹*s) (by omega)
    refine ⟨h::L,by simp [prod],by simpa using len,?_⟩
    simpa only [List.mem_cons,forall_eq_or_imp] using And.intro hs bounds

omit [Nonempty X] in
/-- Equal color counts give a transporting permutation fixing every already-correct cell. -/
theorem match_colors {C : Type*} [DecidableEq C] (A B : X → C)
    (counts : ∀ c, (univ.filter (fun x => A x=c)).card = (univ.filter (fun x => B x=c)).card) :
    ∃ s : Perm X, (∀ x, B (s x)=A x) ∧ s.support ⊆ univ.filter (fun x => A x ≠ B x) := by
  classical
  let source := fun c => univ.filter (fun x => A x=c)
  let target := fun c => univ.filter (fun x => B x=c)
  have fiber (c) : ∃ g : source c ≃ target c, ∀ x : source c,
      A x.val=B x.val → (g x).val=x.val := by
    let fixed := (univ : Finset (source c)).filter (fun x => A x.val=B x.val)
    have subset : fixed.image Subtype.val ⊆ target c := by
      rintro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.symm.trans (mem_filter.mp x.property).2⟩
    obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq ((Fintype.card_coe (source c)).trans (counts c))
      subset Subtype.val_injective.injOn
    exact ⟨g,fun x hx => hg x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
  choose g fixed using fiber
  let inside (x : X) : source (A x) := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let image (x : X) := (g (A x) (inside x)).val
  have correct (x) : B (image x)=A x := (mem_filter.mp (g (A x) (inside x)).property).2
  have separate (c) (x y : source c) (eq : (g c x).val=(g c y).val) : x.val=y.val :=
    congrArg Subtype.val ((g c).injective (Subtype.ext eq))
  have inj : Function.Injective image := by
    intro x y eq
    have same := (correct x).symm.trans ((congrArg B eq).trans (correct y))
    let yy : source (A x) := ⟨y,mem_filter.mpr ⟨mem_univ _,same.symm⟩⟩
    have changeIndex {c d : C} (e : c=d) (u : source c) (v : source d) (a : u.val=v.val) :
        (g c u).val=(g d v).val := by
      subst d
      rw [show u=v from Subtype.ext a]
    have ey := changeIndex same yy (inside y) rfl
    exact separate (A x) (inside x) yy (eq.trans ey.symm)
  refine ⟨Equiv.ofBijective image ⟨inj,Finite.surjective_of_injective inj⟩, correct, ?_⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun eq => (Perm.mem_support.mp hx) (fixed _ (inside x) eq)⟩

end ToroidalFactors

namespace ToroidalDiameter

def width (n : ℕ) := if n < 48 then 30 else (2*n+2)/3-2
def budget (n : ℕ) := (4*n-9)/12

private def running : ℕ → ℚ
  | 0 => 0
  | k+1 => running k + ((k+1:ℕ):ℚ)⁻¹

private theorem running_eq (n : ℕ) : running n = harmonic n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [running, harmonic_succ, ih]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem small : ∀ n : Fin 48, 35 ≤ n.val →
    2*(n.val : ℚ)*harmonic n.val ≤ (width n.val : ℚ)*(budget n.val : ℚ) := by
  simp_rw [← running_eq]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem base : ∀ k : Fin 3, 16 * harmonic (48+k.val) ≤ 5*15 := by
  simp_rw [← running_eq]
  decide +kernel

private theorem step (n : ℕ) (hn : 48 ≤ n) :
    16 * harmonic (n+3) ≤ 16 * harmonic n + 5 := by
  have single (t : ℕ) (ht : 48 ≤ t) : ((↑(t+1) : ℚ))⁻¹ ≤ 1/16 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 16 ≤ t+1 by omega)
  rw [harmonic_succ (n+2), harmonic_succ (n+1), harmonic_succ n]
  linarith [single n hn,single (n+1) (by omega),single (n+2) (by omega)]

private theorem harmonic_budget (n : ℕ) (hn : 48 ≤ n) :
    16*harmonic n ≤ 5 * (budget n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n < 51
    · let k : Fin 3 := ⟨n-48,by omega⟩
      have eq : 48+k.val=n := by dsimp [k]; omega
      have b : budget n=15 := by unfold budget; omega
      simpa only [eq,b,Nat.cast_ofNat] using (base k)
    · have first := ih (n-3) (by omega) (by omega)
      have more := step (n-3) (by omega)
      have eq : n-3+3=n := by omega
      rw [eq] at more
      have inc : budget n = budget (n-3)+1 := by unfold budget; omega
      rw [inc,Nat.cast_add,Nat.cast_one]
      linarith

/-- Even rounding to entire batches, the permitted number covers every error. -/
theorem enough_batches (n : ℕ) (hn : 35 ≤ n) :
    2*(n : ℚ)*harmonic n ≤ (width n : ℚ)*(budget n : ℚ) := by
  by_cases low : n < 48
  · exact small ⟨n,low⟩ hn
  · have hp : 48 ≤ n := by omega
    have w : 5*n ≤ 8*width n := by simp only [width, if_neg low]; omega
    have wq : (5:ℚ)*n ≤ 8*width n := by exact_mod_cast w
    have a := mul_le_mul_of_nonneg_left (harmonic_budget n hp) (Nat.cast_nonneg (α:=ℚ) n)
    have b := mul_le_mul_of_nonneg_right wq (Nat.cast_nonneg (α:=ℚ) (budget n))
    nlinarith only [a,b]

theorem total_moves (n batches : ℕ) (hn : 35 ≤ n) (h : batches ≤ budget n) :
    8*n+3+12*batches ≤ 12*n-6 := by
  unfold budget at h
  omega

end ToroidalDiameter

namespace ToroidalShuffle
open OMA.S_mo_271115 Equiv Finset
variable {n : ℕ} [NeZero n]

def action (m : Move n) : Perm (Cell n) := m.elim rowPerm colPerm

def travel : List (Move n) → Perm (Cell n)
  | [] => 1
  | m::ms => (action m).trans (travel ms)

theorem travel_apply (ms : List (Move n)) (p : Cell n) : travel ms p=ms.foldl advance p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih => cases m <;> simp [travel,action,ih,rowPerm,colPerm,advance]

private def reverseMove : Move n → Move n
  | .inl h => .inl (-h)
  | Sum.inr v => Sum.inr (-v)

private def backwards : List (Move n) → List (Move n)
  | [] => []
  | m::ms => backwards ms ++ [reverseMove m]

omit [NeZero n] in
private theorem backwards_length (ms : List (Move n)) : (backwards ms).length=ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [backwards,ih]

private theorem travel_back (ms : List (Move n)) (p : Cell n) :
    ms.foldl advance ((backwards ms).foldl advance p)=p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    have cancel (q : Cell n) : advance (advance q (reverseMove m)) m=q := by
      cases m <;> cases q <;> simp [advance,reverseMove,shiftRows,shiftColumns]
    simp [backwards,cancel,ih]

omit [NeZero n] in
theorem preserves_balance (a b : Cell n → Fin n) (h : balanced a) (f : Perm (Cell n))
    (moves : ∀ p, b (f p)=a p) : balanced b := by
  classical
  intro c
  calc
    _ = ∑ p : Cell n, if b (f p)=c then (1:Nat) else 0 := by
      rw [Finset.card_filter]
      exact (Equiv.sum_comp f _).symm
    _ = _ := by simpa only [moves,← Finset.card_filter] using h c

/-- Each small permutation on colors can be realized with vertical boundary moves
and at most eleven intervening moves. -/
def localSteps (n : ℕ) : Prop :=
  ∀ (a b : Cell n → Fin n), balanced a → ∀ s : Perm (Cell n),
    s.support.card ≤ ToroidalDiameter.width n + 1 → (∀ p, b (s p)=a p) →
    ∃ (v u : Shifts n) (middle : List (Move n)), middle.length ≤ 11 ∧
      ∀ p, b ((Sum.inr v :: (middle ++ [Sum.inr u])).foldl advance p) = a p

private theorem stacked (step : localSteps n) (L : List (Perm (Cell n)))
    (bounded : ∀ s ∈ L, s.support.card ≤ ToroidalDiameter.width n + 1)
    (a b : Cell n → Fin n) (ha : balanced a) (h : ∀ p, b (L.prod p)=a p) :
    ∃ (core : List (Move n)) (w : Shifts n), core.length ≤ 12*L.length ∧
      ∀ p, b ((core ++ [Sum.inr w]).foldl advance p)=a p := by
  classical
  induction L generalizing b with
  | nil =>
    refine ⟨[],0,by simp,?_⟩
    simpa [advance,shiftColumns] using h
  | cons s L ih =>
    let c (p : Cell n) := a (L.prod.symm p)
    have sends (p) : c (L.prod p)=a p := by simp [c]
    obtain ⟨core,w,lc,hc⟩ := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx)) c sends
    have target (p) : b (s p)=c p := by simpa [c] using h (L.prod.symm p)
    obtain ⟨v,u,mid,lm,hm⟩ := step c b (preserves_balance _ _ ha _ sends) s
      (bounded s (List.mem_cons_self)) target
    refine ⟨core ++ [Sum.inr (w+v)] ++ mid,u,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · intro p
      have merge (q : Cell n) : advance q (Sum.inr (w+v)) = advance (advance q (Sum.inr w)) (Sum.inr v) := by
        cases q; simp [advance,shiftColumns,add_assoc]
      have hlast := hm ((core ++ [Sum.inr w]).foldl advance p)
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,merge] at hlast ⊢
      exact hlast.trans (by simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using hc p)

/-- All global routing and counting are discharged by this implication. -/
theorem diameter_of_local (hn : 35 ≤ n) (step : localSteps n) :
    diameterAtMost n (6*n-3) := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    intro a b ha hb
    obtain ⟨left,right,a',b',ll,rl,la,rb,mis⟩ := near_stripes a b ha hb
    have ba := preserves_balance a a' ha (travel left) (by simpa [travel_apply] using la)
    have bb := preserves_balance b b' hb (travel right) (by simpa [travel_apply] using rb)
    obtain ⟨s,correct,subset⟩ := ToroidalFactors.match_colors a' b' (fun c => (ba c).trans (bb c).symm)
    let batches := ToroidalDiameter.budget (k+1)
    let w := ToroidalDiameter.width (k+1)
    have boundQ := (Nat.cast_le (α:=ℚ).mpr (card_le_card subset)).trans
      (mis.trans (ToroidalDiameter.enough_batches (k+1) hn))
    have cap : s.support.card ≤ batches*w := by
      dsimp [batches,w]; rw [Nat.mul_comm]; exact_mod_cast boundQ
    obtain ⟨L,prod,len,small⟩ := ToroidalFactors.factor_batches batches w s cap
    obtain ⟨core,u,ls,hs⟩ := stacked step L small a' b' ba (by simpa only [prod] using correct)
    refine ⟨left ++ (core ++ [Sum.inr u]) ++ backwards right, ?_, ?_⟩
    · have tot := ToroidalDiameter.total_moves (k+1) L.length hn len
      simp only [List.length_append,List.length_singleton,backwards_length,ll,rl]
      omega
    · intro p
      simp only [List.foldl_append]
      let x := (core ++ [Sum.inr u]).foldl advance (left.foldl advance p)
      have back := rb ((backwards right).foldl advance x)
      rw [travel_back] at back
      simpa only [x,List.foldl_append] using back.symm.trans ((hs (left.foldl advance p)).trans (la p))

end ToroidalShuffle

namespace ToroidalPartial
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

-- A cell is written (column, row).
def height (v : K → K) (P : K × K) := P.2 + v P.1
def fiber (S : Finset (K × K)) (v : K → K) (y : K) :=
  S.filter (fun P => height v P = y)
def weight (S : Finset (K × K)) (v : K → K) :=
  ∑ y : K, (fiber S v y).card * ((fiber S v y).card - 1)

private theorem pair_bound (P Q : K × K) (hne : P ≠ Q) :
    Fintype.card K * ((univ : Finset (K → K)).filter (fun v => height v P = height v Q)).card
      ≤ Fintype.card (K → K) := by
  classical
  let T := (univ : Finset (K → K)).filter (fun v => height v P = height v Q)
  let encode : K × T → (K → K) := fun z => Function.update z.2.val P.1 z.1
  have inj : Function.Injective encode := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    change Function.update v.val P.1 x = Function.update w.val P.1 y at h
    have hxy : x = y := by simpa using congrFun h P.1
    have hv := (mem_filter.mp v.property).2
    have hw := (mem_filter.mp w.property).2
    change P.2 + v.val P.1 = Q.2 + v.val Q.1 at hv
    change P.2 + w.val P.1 = Q.2 + w.val Q.1 at hw
    have different : Q.1 ≠ P.1 := by
      intro eq
      rw [eq] at hv
      exact hne (Prod.ext eq.symm (add_right_cancel hv))
    have agree (k : K) (hk : k ≠ P.1) : v.val k = w.val k := by
      simpa [Function.update_of_ne hk] using congrFun h k
    apply Prod.ext hxy
    apply Subtype.ext
    funext k
    by_cases hk : k = P.1
    · subst k
      exact add_left_cancel (hv.trans ((congrArg (fun z => Q.2 + z) (agree Q.1 different)).trans hw.symm))
    · exact agree k hk
  simpa only [Fintype.card_prod, Fintype.card_coe, T] using Fintype.card_le_of_injective encode inj

def across (S : Finset (K × K)) := S.offDiag.filter (fun e => e.1.1 ≠ e.2.1)

private theorem weight_le_clashes (S : Finset (K × K)) (v : K → K) :
    weight S v ≤ ((across S).filter (fun e => height v e.1 = height v e.2)).card := by
  classical
  let part := fun y => (fiber S v y).offDiag
  have dis : (↑(univ : Finset K) : Set K).PairwiseDisjoint part := by
    intro u _ z _ huz
    apply disjoint_left.mpr
    intro e he hf
    exact huz (((mem_filter.mp (mem_offDiag.mp he).1).2).symm.trans
      (mem_filter.mp (mem_offDiag.mp hf).1).2)
  have incl : univ.biUnion part ⊆ (across S).filter (fun e => height v e.1 = height v e.2) := by
    intro e he
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp he
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hy
    obtain ⟨p,ep⟩ := mem_filter.mp hp
    obtain ⟨q,eq⟩ := mem_filter.mp hq
    have equalRows := ep.trans eq.symm
    have different : e.1.1 ≠ e.2.1 := by
      intro ex
      unfold height at equalRows
      rw [ex] at equalRows
      exact ne (Prod.ext ex (add_right_cancel equalRows))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨p,q,ne⟩,different⟩, equalRows⟩
  have hc := card_le_card incl
  rw [card_biUnion dis] at hc
  simpa only [weight, part, offDiag_card, Nat.mul_sub, Nat.mul_one] using hc

/-- A vertical move with at most the average number of ordered row collisions. -/
theorem light_vertical (S : Finset (K × K)) :
    ∃ v : K → K, Fintype.card K * weight S v ≤ (across S).card := by
  classical
  let clash (v : K → K) (e : (K×K) × (K×K)) : Nat := if height v e.1 = height v e.2 then 1 else 0
  have pair (e) (he : e ∈ across S) :
      Fintype.card K * (∑ v : K → K, clash v e) ≤ Fintype.card (K→K) := by
    simpa only [clash, Finset.card_filter] using pair_bound e.1 e.2 (mem_offDiag.mp (mem_filter.mp he).1).2.2
  have point (v : K → K) : weight S v ≤ ∑ e ∈ across S, clash v e := by
    simpa only [clash, Finset.card_filter] using weight_le_clashes S v
  have all : (∑ v : K → K, Fintype.card K * weight S v) ≤ (across S).card * Fintype.card (K→K) := calc
    _ ≤ ∑ v : K → K, Fintype.card K * (∑ e ∈ across S, clash v e) :=
      sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (point v))
    _ = ∑ e ∈ across S, Fintype.card K * (∑ v : K → K, clash v e) := by
      simp only [Finset.mul_sum]; rw [sum_comm]
    _ ≤ ∑ _e ∈ across S, Fintype.card (K→K) := sum_le_sum pair
    _ = _ := by simp
  by_contra! bad
  have gt : (∑ _v : K → K, (across S).card) < ∑ v : K→K, Fintype.card K * weight S v :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun v _ => bad v)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at gt
  rw [Nat.mul_comm (across S).card] at all
  exact (Nat.not_lt_of_ge all) (by simpa using gt)

/-- Greedy translation when the previously placed, larger shapes forbid fewer than all offsets. -/
theorem ordered_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s₀ : Finset I)
    (budget : ∀ s ⊆ s₀, ∀ i ∈ s, (∀ j ∈ s, (R i).card ≤ (R j).card) →
      (∑ j ∈ s.erase i, (R i).card*(R j).card) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  suffices hs : ∀ s ⊆ s₀, ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j by
    exact hs s₀ (by rfl)
  intro s incl
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨i,hi,small⟩ := s.exists_min_image (fun j => (R j).card) nonempty
      let t := s.erase i
      obtain ⟨h, placed⟩ := ih t (Finset.erase_ssubset hi) ((erase_subset i s).trans incl)
      let differences (j : I) := ((R j) ×ˢ (R i)).image (fun p => p.1+h j-p.2)
      let bad := t.biUnion differences
      have count : bad.card ≤ ∑ j ∈ t, (R i).card*(R j).card := calc
        _ ≤ ∑ j ∈ t, (differences j).card := Finset.card_biUnion_le
        _ ≤ _ := sum_le_sum fun j _ => by
          simpa only [Finset.card_product, Nat.mul_comm (R j).card] using
            (Finset.card_image_le (s:=(R j) ×ˢ (R i)) (f:=fun p => p.1+h j-p.2))
      have enough : bad.card < Fintype.card K := count.trans_lt (budget s incl i hi small)
      obtain ⟨x,hx⟩ : ∃ x : K, x ∉ bad := by
        by_contra! all
        have inc : (Finset.univ : Finset K) ⊆ bad := fun x _ => all x
        have := Finset.card_le_card inc
        simp only [card_univ] at this
        omega
      have apart (j : I) (hj : j ∈ t) (a : K) (ha : a ∈ R i) (b : K) (hb : b ∈ R j) :
          a+x ≠ b+h j := by
        intro eq
        have mem : b+h j-a ∈ differences j :=
          mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a) ∈ (R j) ×ˢ (R i))
        have e : x = b+h j-a := (eq_sub_iff_add_eq).2 ((add_comm x a).trans eq)
        exact hx (e ▸ mem_biUnion.mpr ⟨j,hj,mem⟩)
      refine ⟨Function.update h i x, ?_⟩
      intro j hj k hk ne a ha b hb
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne ne.symm] using apart k (mem_erase.mpr ⟨ne.symm,hk⟩) a ha b hb
      · by_cases ki : k=i
        · subst k
          simpa [Function.update_of_ne ji] using (apart j (mem_erase.mpr ⟨ji,hj⟩) b hb a ha).symm
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            placed j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne a ha b hb
    · refine ⟨fun _ => 0, fun i hi => ?_⟩
      exact (nonempty ⟨i,hi⟩).elim

/-- Disjoint translates for a family with small sum of ordered within-row pairs. -/
theorem sparse_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s : Finset I)
    (size : ∑ i ∈ s, (R i).card ≤ Fintype.card K)
    (light : 2 * (∑ i ∈ s, (R i).card*((R i).card-1)) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R s
  intro u incl i hi small
  let t := u.erase i
  have size' : (∑ j ∈ u, (R j).card) ≤ Fintype.card K :=
    (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega)).trans size
  have light' : 2*(∑ j ∈ u, (R j).card*((R j).card-1)) < Fintype.card K :=
    (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega))).trans_lt light
  have sz := u.sum_erase_add (fun j => (R j).card) hi
  have wt := u.sum_erase_add (fun j => (R j).card*((R j).card-1)) hi
  change (∑ j ∈ t, (R j).card) + _ = _ at sz
  change (∑ j ∈ t, (R j).card*((R j).card-1)) + _ = _ at wt
  change (∑ j ∈ t, (R i).card*(R j).card) < Fintype.card K
  by_cases smallrow : (R i).card ≤ 1
  · by_cases zero : (R i).card = 0
    · simp only [zero, zero_mul, Finset.sum_const_zero]
      omega
    · have one : (R i).card = 1 := by omega
      simp only [one, one_mul]
      omega
  · have individual (j) (hj : j ∈ t) :
        (R i).card*(R j).card ≤ 2*((R j).card*((R j).card-1)) := by
      have m := small j (Finset.mem_of_mem_erase hj)
      have v : (R i).card ≤ 2*((R j).card-1) := by omega
      simpa only [Nat.mul_assoc, Nat.mul_comm ((R j).card-1) (R j).card] using
        Nat.mul_le_mul_right (R j).card v
    have total : (∑ j ∈ t, (R i).card*(R j).card) ≤ 2*(∑ j ∈ t, (R j).card*((R j).card-1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum individual
    omega

/-- One vertical and one horizontal move put a sparse set in distinct columns. -/
theorem transversal_of_across (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(across S).card < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  obtain ⟨v,hv⟩ := light_vertical S
  have bound : 2*weight S v < Fintype.card K := by
    by_contra! nh
    have lower := Nat.mul_le_mul_left (Fintype.card K) nh
    have upper := Nat.mul_le_mul_left 2 hv
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card K) 2, Nat.mul_assoc] at lower
    omega
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have card (y : K) : (R y).card=(fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have total : ∑ y : K, (R y).card = S.card := by
    simp_rw [card]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  obtain ⟨h,hh⟩ := sparse_pack R univ (total.trans_le size) (by simpa only [card,weight] using bound)
  refine ⟨v,h,?_⟩
  intro P Q eq
  change P.val.1 + h (height v P.val) = Q.val.1 + h (height v Q.val) at eq
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq
    exact Subtype.ext (unique (add_right_cancel eq) same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (hh _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq).elim

theorem partial_transversal (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(S.card*(S.card-1)) < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  apply transversal_of_across S size
  have sub : (across S).card ≤ S.offDiag.card := card_le_card (filter_subset _ _)
  have exactCount : S.offDiag.card = S.card*(S.card-1) := by rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  rw [exactCount] at sub
  exact (Nat.mul_le_mul_left 2 sub).trans_lt density

/-- The row-first Fin n coordinates of mo-271115, including every composite side. -/
theorem board {n : Nat} [NeZero n] (S : Finset (Fin n × Fin n)) (size : S.card ≤ n)
    (density : 2*(S.card*(S.card-1)) < n*n) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  let T := S.image Prod.swap
  have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
  obtain ⟨v,h,hh⟩ := partial_transversal T (by simpa only [card,Fintype.card_fin] using size)
    (by simpa only [card,Fintype.card_fin] using density)
  refine ⟨v,h,?_⟩
  intro P Q eq
  let swapCell (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
  have e : swapCell P = swapCell Q := hh (a₁:=swapCell P) (a₂:=swapCell Q) eq
  exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val e))

/-- In particular, a single shuffle suffices for any ceil(2n/3) marks. -/
theorem two_thirds {n : Nat} [NeZero n] (hn : 3 ≤ n) (S : Finset (Fin n × Fin n))
    (hm : S.card ≤ (2*n+2)/3) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  apply board S (by omega)
  have h1 : 3*S.card ≤ 2*n+2 := by omega
  have h2 : 3*(S.card-1) ≤ 2*n-1 := by omega
  have pair := Nat.mul_le_mul h1 h2
  have high : 2*((2*n+2)*(2*n-1)) < 9*(n*n) := by
    zify [show 1 ≤ 2*n by omega]
    nlinarith [sq_pos_of_pos (show (0:Int) < n-2 by omega)]
  nlinarith only [pair, high]

private def allowance (k : Nat) : Nat :=
  [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,7,8,8,9][k]?.getD 0

private theorem cert : ∀ b t : Fin 33, b.val+t.val ≤ 32 →
    b.val*t.val + (35-b.val)*allowance t.val < 35*(allowance (b.val+t.val)+1) := by decide +kernel
private theorem nine : ∀ k : Fin 33, allowance k.val ≤ 9 := by decide +kernel

private theorem overlap (A B : Finset K) :
    ∃ x : K, Fintype.card K * (A ∩ B.image (fun b => b+x)).card ≤ A.card*B.card := by
  classical
  let pairs := fun x => (A ×ˢ B).filter (fun p => p.1-p.2=x)
  have sum : (∑ x : K, (pairs x).card) = A.card*B.card := by
    simpa [pairs] using sum_card_fiberwise_eq_card_filter (A ×ˢ B) (univ : Finset K)
      (fun p => p.1-p.2)
  obtain ⟨x,hx⟩ : ∃ x, Fintype.card K * (pairs x).card ≤ A.card*B.card := by
    by_contra! no
    have gt := sum_lt_sum_of_nonempty (univ_nonempty (α:=K)) (fun x _ => no x)
    rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum] at gt
    simp at gt
  refine ⟨x, (Nat.mul_le_mul_left _ ?_).trans hx⟩
  apply card_le_card_of_injOn (fun y => (y,y-x))
  · intro y hy
    obtain ⟨ha, hb⟩ := mem_inter.mp hy
    obtain ⟨b,hb,eq⟩ := mem_image.mp hb
    subst y
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,by simpa using hb⟩,by simp⟩
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq

private def covered {I : Type*} (B : I → Finset K) (s : Finset I) (v : I → K) :=
  s.biUnion (fun i => (B i).image (fun y => y+v i))

private theorem vertical32 {I : Type*} [DecidableEq I] (B : I → Finset K) (s : Finset I)
    (hn : 35 ≤ Fintype.card K) (small : (∑ j ∈ s, (B j).card) ≤ 32) :
    ∃ v : I → K, (∑ j ∈ s, (B j).card) ≤ (covered B s v).card + allowance (∑ j ∈ s, (B j).card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i s fresh ih =>
    simp only [sum_insert fresh] at small ⊢
    let b := (B i).card
    let t := ∑ j ∈ s, (B j).card
    change b+t ≤ 32 at small
    obtain ⟨v,old⟩ := ih (by omega)
    let A := covered B s v
    change t ≤ A.card + allowance t at old
    have limit : A.card ≤ t := calc
      _ ≤ ∑ j ∈ s, ((B j).image (fun y => y+v j)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun _ _ => card_image_le
    obtain ⟨x,hx⟩ := overlap A (B i)
    let X := (B i).image (fun y => y+x)
    let l := (A ∩ X).card
    have cardX : X.card = b := card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have combine := card_union_add_card_inter A X
    change (A ∪ X).card + l = A.card + X.card at combine
    rw [cardX] at combine
    let w := Function.update v i x
    have cover : covered B (insert i s) w = A ∪ X := by
      unfold covered
      rw [Finset.biUnion_insert]
      have oldsets : s.biUnion (fun j => (B j).image (fun y => y+w j)) = A := by
        apply Finset.biUnion_congr rfl
        intro j hj
        have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
        simp [w,Function.update_of_ne ne]
      rw [oldsets]
      simp [w,X,union_comm]
    refine ⟨w,?_⟩
    change b+t ≤ (covered B (insert i s) w).card + allowance (b+t)
    rw [cover]
    have L : 35*l ≤ A.card*b := (Nat.mul_le_mul_right l hn).trans hx
    have c := cert ⟨b,by omega⟩ ⟨t,by omega⟩ small
    change b*t + (35-b)*allowance t < 35*(allowance (b+t)+1) at c
    have e : t - A.card ≤ allowance t := by omega
    have product := Nat.mul_le_mul_left (35-b) e
    have hb : b≤35 := by omega
    zify [hb,limit] at product c L combine ⊢
    nlinarith

private theorem horizontal_cert : ∀ k t e : Fin 11, 2 ≤ k.val → t.val*(k.val-1) ≤ e.val →
    e.val+(k.val-1) ≤ 9 → k.val*(e.val+t.val) ≤ 32 := by decide +kernel

private theorem horizontal32 {I : Type*} [Fintype I] [DecidableEq I] (R : I → Finset K)
    (hn : 35 ≤ Fintype.card K) (size : (∑ i, (R i).card) ≤ 32)
    (excess : (∑ i, ((R i).card-1)) ≤ 9) :
    ∃ h : I → K, ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R univ
  intro s _ i hi minimum
  let t := s.erase i
  let k := (R i).card
  let e := ∑ j ∈ t, ((R j).card-1)
  have subsize : (∑ j ∈ t, (R j).card) ≤ 32 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ t) (by intros; omega)).trans size
  have subex : (∑ j ∈ s, ((R j).card-1)) ≤ 9 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; omega)).trans excess
  have exactSum := s.sum_erase_add (fun j => (R j).card-1) hi
  change e+(k-1) = _ at exactSum
  change (∑ j ∈ t, k*(R j).card) < Fintype.card K
  rw [← Finset.mul_sum]
  by_cases low : k ≤ 1
  · have := Nat.mul_le_mul_right (∑ j ∈ t, (R j).card) low
    omega
  · have card (j) (hj : j ∈ t) : k ≤ (R j).card := minimum j (mem_of_mem_erase hj)
    have total : (∑ j ∈ t, (R j).card) = e+t.card := calc
      _ = ∑ j ∈ t, (((R j).card-1)+1) :=
        sum_congr rfl fun j hj => by have := card j hj; omega
      _ = _ := by simp [e,Finset.sum_add_distrib]
    have lower : t.card*(k-1) ≤ e := calc
      _ = ∑ _j ∈ t, (k-1) := by simp
      _ ≤ _ := sum_le_sum fun j hj => Nat.sub_le_sub_right (card j hj) 1
    have tc : t.card ≤ e := by
      have one := Nat.mul_le_mul_left t.card (show 1 ≤ k-1 by omega)
      omega
    have hk : 2 ≤ k := by omega
    have h9 : e+(k-1) ≤ 9 := by omega
    have b := horizontal_cert ⟨k,by omega⟩ ⟨t.card,by omega⟩ ⟨e,by omega⟩ hk lower h9
    change k*(e+t.card) ≤ 32 at b
    rw [total]
    omega

/-- The 32-mark one-shuffle packing lemma, in (column,row) coordinates. -/
theorem group32 (S : Finset (K×K)) (hn : 35 ≤ Fintype.card K) (hs : S.card ≤ 32) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  let col := fun c => S.filter (fun P => P.1=c)
  let B := fun c => (col c).image Prod.snd
  have bc (c : K) : (B c).card = (col c).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have columnTotal : (∑ c, (B c).card) = S.card := by
    simp_rw [bc]
    simpa [col] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) Prod.fst
  obtain ⟨v,spread⟩ := vertical32 B univ hn (columnTotal.trans_le hs)
  rw [columnTotal] at spread
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have rc (y : K) : (R y).card = (fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have rowTotal : (∑ y, (R y).card) = S.card := by
    simp_rw [rc]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  have cover : covered B univ v = univ.filter (fun y => 0 < (R y).card) := by
    ext y
    simp only [covered,mem_biUnion,mem_univ,true_and,mem_image,mem_filter,rc,card_pos]
    constructor
    · rintro ⟨c,r,hr,rfl⟩
      obtain ⟨P,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨hp,ex⟩ := mem_filter.mp hp
      exact ⟨P,mem_filter.mpr ⟨hp,by simp [height,ex]⟩⟩
    · rintro ⟨P,hp⟩
      obtain ⟨hp,hy⟩ := mem_filter.mp hp
      exact ⟨P.1,P.2,mem_image_of_mem Prod.snd (mem_filter.mpr ⟨hp,rfl⟩),hy⟩
  rw [cover,card_filter] at spread
  have eq : (∑ y, ((R y).card-1)) + (∑ y, if 0 < (R y).card then 1 else 0) = S.card := by
    rw [← rowTotal, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split <;> omega
  have bounded := nine ⟨S.card,by omega⟩
  change allowance S.card ≤ 9 at bounded
  obtain ⟨h,sep⟩ := horizontal32 R hn (rowTotal.trans_le hs) (by omega)
  refine ⟨v,h,?_⟩
  intro P Q eq'
  change P.val.1+h (height v P.val) = Q.val.1+h (height v Q.val) at eq'
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq'
    exact Subtype.ext (unique (add_right_cancel eq') same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (sep _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq').elim

/-- Exactly the support used by the all-size diameter argument. -/
theorem repair_board {n : Nat} [NeZero n] (hn : 35 ≤ n) (S : Finset (Fin n × Fin n))
    (hm : S.card ≤ if n < 48 then 32 else (2*n+2)/3) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  split at hm
  · let T := S.image Prod.swap
    have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    obtain ⟨v,h,hh⟩ := group32 T (by simpa using hn) (card.trans_le hm)
    refine ⟨v,h,?_⟩
    intro P Q eq
    let sw (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
    exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val (hh (a₁:=sw P) (a₂:=sw Q) eq)))
  · exact two_thirds (by omega) S hm

end ToroidalPartial

namespace ToroidalShuffle
open OMA.S_mo_271115 Equiv Finset
variable {n : ℕ} [NeZero n]

/-- The finite permutation theorem used by the local repair. -/
def twoCycles (n : ℕ) [NeZero n] : Prop :=
  ∀ f : Perm (Fin n), Perm.sign f = 1 → ∃ e d : Perm (Fin n),
    f = rotation d * rotation e

omit [NeZero n] in
private theorem flip_run (ms : List (Move n)) (p : Cell n) :
    (ms.map Sum.swap).foldl advance p = (ms.foldl advance p.swap).swap := by
  induction ms generalizing p with
  | nil => simp
  | cons m ms ih => cases m <;> simp [ih,advance,shiftRows,shiftColumns]

private theorem pair_moves (c : Shifts n) (d e : Perm (Fin n)) :
    ∃ ms : List (Move n), ms.length=9 ∧ ∀ p : Cell n, ms.foldl advance p =
      if p.1=c p.2 then (c ((rotation d * rotation e) p.2), (rotation d * rotation e) p.2) else p := by
  let h (f : Perm (Fin n)) : Shifts n := fun r => f r-c r
  let v (f : Perm (Fin n)) : Shifts n := fun j => -f.symm j
  let tick : Shifts n := fun r => if r=0 then 1 else 0
  let row : List (Move n) := [.inl (h e),.inr (v e),.inl tick,.inr (-v e),
    .inl (-h e+h d),.inr (v d),.inl tick,.inr (-v d),.inl (-h d)]
  have merge (q : Cell n) (a b : Shifts n) :
      advance q (.inl (a+b)) = advance (advance q (.inl a)) (.inl b) := by
    cases q; simp [advance,shiftRows,add_assoc]
  have act (p : Cell n) : row.foldl advance p =
      (cycleMoves c d).foldl advance ((cycleMoves c e).foldl advance p) := by
    simp only [row,cycleMoves,h,v,tick,List.foldl_cons,List.foldl_nil,merge]
  refine ⟨row.map Sum.swap,rfl,?_⟩
  rintro ⟨r,j⟩
  rw [flip_run,act,cycleMoves_apply,cycleMoves_apply]
  by_cases hj : r=c j
  · simp [hj,rotation,finRotate_apply]
  · simp [hj]

private theorem chart (S : Finset (Cell n)) (hn : 35 ≤ n)
    (bound : S.card ≤ if n<48 then 32 else (2*n+2)/3) :
    ∃ (v h c : Shifts n), let g := (colPerm v).trans (rowPerm h)
      ∀ p ∈ S, (g p).1=c (g p).2 := by
  classical
  obtain ⟨v,h,inj⟩ := ToroidalPartial.repair_board hn S bound
  let g := (colPerm v).trans (rowPerm h)
  let c (j : Fin n) := if h : ∃ x : S, (g x).2=j then (g h.choose).1 else 0
  refine ⟨v,h,c,?_⟩
  dsimp only
  intro p hp
  let x : S := ⟨p,hp⟩
  have mem : ∃ z : S, (g z).2=(g p).2 := ⟨x,rfl⟩
  have eq : mem.choose = x := inj mem.choose_spec
  change (g p).1=c (g p).2
  simp only [c,dif_pos mem]
  rw [eq]

private theorem realized (v h c : Shifts n) (f : Perm (Fin n)) (hf : Perm.sign f=1)
    (cycles : twoCycles n) :
    let g := (colPerm v).trans (rowPerm h)
    ∃ mid : List (Move n), mid.length ≤ 11 ∧ ∀ p : Cell n,
      (Sum.inr v :: (mid ++ [Sum.inr (-v)])).foldl advance p =
        if (g p).1=c (g p).2 then g.symm (c (f (g p).2),f (g p).2) else p := by
  obtain ⟨e,d,he⟩ := cycles f hf
  obtain ⟨ms,lm,hm⟩ := pair_moves c d e
  refine ⟨[Sum.inl h] ++ ms ++ [Sum.inl (-h)],by simp [lm],?_⟩
  intro p
  let g := (colPerm v).trans (rowPerm h)
  simp only [List.foldl_cons,List.foldl_append,List.foldl_nil]
  change g.symm (ms.foldl advance (g p)) = if (g p).1=c (g p).2 then g.symm (c (f (g p).2),f (g p).2) else p
  rw [hm,← he]
  split <;> simp

omit [NeZero n] in
private theorem even_action (g : Perm (Cell n)) (c : Shifts n)
    (s : Perm (Cell n)) (a b : Cell n → Fin n) (moves : ∀ p, b (s p)=a p)
    (xs ys : Cell n) (hne : xs≠ys) (color : a xs=a ys)
    (chart : ∀ p, p∈s.support ∨ p=xs ∨ p=ys → (g p).1=c (g p).2) :
    ∃ f : Perm (Fin n), Perm.sign f=1 ∧ ∀ p : Cell n,
      b (if (g p).1=c (g p).2 then g.symm (c (f (g p).2),f (g p).2) else p)=a p := by
  classical
  let idx (p : Cell n) := (g p).2
  let pt (j : Fin n) := g.symm (c j,j)
  have ip (j) : idx (pt j)=j := by simp [idx,pt]
  have pi (p) (h : (g p).1=c (g p).2) : pt (idx p)=p := by
    apply g.injective
    simp only [pt,idx,apply_symm_apply]
    exact Prod.ext h.symm rfl
  let next (j : Fin n) := idx (s (pt j))
  have action (j) : pt (next j)=s (pt j) := by
    by_cases h : pt j ∈ s.support
    · exact pi _ (chart _ (Or.inl (s.apply_mem_support.mpr h)))
    · simp [next,Perm.notMem_support.mp h,ip]
  have inj : Function.Injective next := by
    intro x y h
    have hh := s.injective ((action x).symm.trans ((congrArg pt h).trans (action y)))
    simpa only [ip] using congrArg idx hh
  let d := Equiv.ofBijective next ⟨inj,Finite.surjective_of_injective inj⟩
  have send (j) : b (pt (d j))=a (pt j) := by
    change b (pt (next j))=_
    rw [action,moves]
  have px := pi xs (chart _ (Or.inr (Or.inl rfl)))
  have py := pi ys (chart _ (Or.inr (Or.inr rfl)))
  have ij : idx xs ≠ idx ys := fun h => hne (px.symm.trans ((congrArg pt h).trans py))
  obtain ⟨f,sign,sends⟩ : ∃ f : Perm (Fin n), Perm.sign f=1 ∧ ∀ j, b (pt (f j))=a (pt j) := by
    rcases Int.units_eq_one_or (Perm.sign d) with pos|neg
    · exact ⟨d,pos,send⟩
    · refine ⟨d * Equiv.swap (idx xs) (idx ys),by simp [Perm.sign_swap ij,neg],?_⟩
      intro j
      rw [Perm.mul_apply,send]
      by_cases hx : j=idx xs
      · subst j; simp [px,py,color]
      by_cases hy : j=idx ys
      · subst j; simp [px,py,color]
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  refine ⟨f,sign,?_⟩
  intro p
  split
  · rename_i on
    exact (sends (idx p)).trans (congrArg a (pi p on))
  · rename_i off
    have fixed := Perm.notMem_support.mp (fun h => off (chart p (Or.inl h)))
    simpa only [fixed] using moves p

theorem local_of_two_cycles (hn : 35 ≤ n) (cycles : twoCycles n) : localSteps n := by
  classical
  intro a b ha s small sends
  by_cases trivial : s.support=∅
  · have sid := Perm.support_eq_empty_iff.mp trivial
    refine ⟨0,0,[],by simp,?_⟩
    intro p
    simpa [sid,advance,shiftColumns] using sends p
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr trivial
  have strict : s.support.card<n := by
    unfold ToroidalDiameter.width at small
    split at small <;> omega
  let fiber := univ.filter (fun p => a p=a x)
  have lc : fiber.card=n := ha (a x)
  obtain ⟨y,hy,fresh⟩ : ∃ y ∈ fiber, y ∉ s.support :=
    exists_mem_notMem_of_card_lt_card (strict.trans_eq lc.symm)
  let S := insert y s.support
  have bound : S.card ≤ if n<48 then 32 else (2*n+2)/3 := by
    dsimp [S]; rw [card_insert_of_notMem fresh]
    unfold ToroidalDiameter.width at small
    split <;> rename_i side <;> simp [side] at small <;> omega
  obtain ⟨v,h,c,located⟩ := chart S hn bound
  let g := (colPerm v).trans (rowPerm h)
  have cover (p) (hp : p∈s.support ∨ p=x ∨ p=y) : (g p).1=c (g p).2 := by
    apply located
    rcases hp with h|rfl|rfl
    · exact mem_insert_of_mem h
    · exact mem_insert_of_mem hx
    · exact mem_insert_self _ _
  obtain ⟨f,sign,works⟩ := even_action g c s a b sends x y (fun eq => fresh (eq ▸ hx))
    (mem_filter.mp hy).2.symm cover
  obtain ⟨ms,lm,hm⟩ := realized v h c f sign cycles
  exact ⟨v,-v,ms,lm,fun p => (congrArg b (hm p)).trans (works p)⟩

/-- Only the symmetric-group factorization is left in this implication. -/
theorem diameter_of_two_cycles (hn : 35 ≤ n) (cycles : twoCycles n) :
    diameterAtMost n (6*n-3) := diameter_of_local hn (local_of_two_cycles hn cycles)

end ToroidalShuffle

/-! The factorization of an even permutation into two full cycles, followed by
the unconditional move bound for balanced toroidal boards. In the induction,
remove a fixed vertex, or remove two moved vertices before putting one into
each factor. Exchanging the two added vertices joins the factors into full cycles. -/
namespace ToroidalCycles
open Equiv ToroidalAverage

private abbrev up {n} (f : P n) := place 0 f
private abbrev add {n} (y : Fin n) (f : P n) := place y.succ f

private theorem add_eq {n} (y : Fin n) (f : P n) : add y f = swap 0 y.succ * up f := by
  apply Equiv.ext; intro i
  induction i using Fin.cases with
  | zero => simp [add,up,place]
  | succ i => simp [add,up,place]

private theorem up_mul {n} (a b : P n) : up (a*b)=up a*up b := by
  apply Equiv.ext; intro i
  induction i using Fin.cases <;> simp [up,place]

private theorem up_swap {n} (a b : Fin n) : up (swap a b)=swap a.succ b.succ := by
  apply Equiv.ext; intro i
  induction i using Fin.cases with
  | zero => simp [up,place,swap_apply_of_ne_of_ne,Ne.symm (Fin.succ_ne_zero _)]
  | succ i =>
    simp only [up,place,Perm.decomposeFin_symm_apply_succ,swap_self,refl_apply]
    exact (Fin.succ_injective n).map_swap a b i

private theorem commute_swap {n} (f : P n) (x y : Fin n) :
    f*swap x y = swap (f x) (f y)*f := by
  apply Equiv.ext; intro z
  exact f.injective.map_swap x y z

private theorem double_up_comm {n} (A : P n) :
    up (up A) * swap 0 (0 : Fin (n+1)).succ = swap 0 (0 : Fin (n+1)).succ * up (up A) := by
  rw [commute_swap]
  simp [up,place]

private theorem cross {n} (j k : Fin n) (a b : P n) :
    add (j.succ) (add k (a*b)) =
      add 0 (add j a) * add 0 (add (a.symm k) b) := by
  let t : P (n+2) := swap 0 (0 : Fin (n+1)).succ
  let J : P (n+2) := swap (0 : Fin (n+1)).succ j.succ.succ
  let K : P (n+2) := swap (0 : Fin (n+1)).succ k.succ.succ
  let V : P (n+2) := swap (0 : Fin (n+1)).succ (a.symm k).succ.succ
  let A := up (up a)
  let B := up (up b)
  have tj : t * J = swap 0 j.succ.succ * t := by
    have hj : j.succ.succ ≠ (0 : Fin (n+1)).succ := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _)
    change t * swap _ _ = _
    rw [commute_swap]
    simp only [t,swap_apply_right,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj]
  have av : A*V = K*A := by
    rw [commute_swap]; simp [A,up,place,K]
  have tt : t*t=1 := by simp [t]
  have at' : A*t=t*A := double_up_comm a
  simp only [add_eq,up_mul,up_swap]
  change swap 0 j.succ.succ * (K*(A*B)) = (t*(J*A))*(t*(V*B))
  calc
    _ = swap 0 j.succ.succ * (A*(V*B)) := by simp only [← mul_assoc,av]
    _ = (t*J)*(t*A)*(V*B) := by
      have cancel : t*(t*A)=A := by rw [←mul_assoc,tt,one_mul]
      rw [tj,mul_assoc (swap _ _) t (t*A),cancel,mul_assoc]
    _ = _ := by rw [← at']; simp [mul_assoc]

private def fact {n} (f : P n) : Prop := ∃ a b : P n, full a ∧ full b ∧ f=a*b

private theorem add_fixed {n} [NeZero n] (a b : P n) (fa : full a) (fb : full b) :
    fact (up (a*b)) := by
  refine ⟨add (a 0) a,add 0 b,insert_full _ _ fa,insert_full _ _ fb,?_⟩
  have comm := commute_swap (up a) 0 (0 : Fin n).succ
  simp only [up,place,Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ,
    swap_self,refl_apply] at comm
  rw [up_mul,add_eq,add_eq,← comm,mul_assoc]
  congr 1
  simp [← mul_assoc]

private theorem pullback {n} (e f g : P n) (h : ∀ x, e (f x)=g (e x))
    (hg : fact g) : fact f := by
  obtain ⟨a,b,⟨ca,ha⟩,⟨cb,hb⟩,rfl⟩ := hg
  let back (u : P n) := (e.trans u).trans e.symm
  refine ⟨back a, back b, ⟨e.trans ca,?_⟩,⟨e.trans cb,?_⟩,?_⟩
  · intro x; simpa [back] using ha (e x)
  · intro x; simpa [back] using hb (e x)
  · apply Equiv.ext; intro x
    apply e.injective
    simpa [back] using h x

private theorem other_moved {n} (f : P n) (odd : Perm.sign f = -1) (j : Fin n) :
    ∃ y, y≠j ∧ f y≠y := by
  have moved : ∃ z, f z≠z := by
    by_contra! hall
    have id : f=1 := Equiv.ext hall
    simp [id] at odd
  obtain ⟨z,hz⟩ := moved
  by_cases hit : z=j
  · subst z; exact ⟨f j,hz,fun h => hz (f.injective h)⟩
  · exact ⟨z,hit,hz⟩

private theorem even_factor (n : ℕ) (f : P (n+1)) (hf : Perm.sign f=1) : fact f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have unique (x y : Fin (0+1)) : x=y := Fin.ext (by omega)
      exact ⟨1,1,⟨1,fun _ => unique _ _⟩,⟨1,fun _ => unique _ _⟩,Equiv.ext (fun _ => unique _ _)⟩
    | succ m =>
      obtain ⟨⟨p,d⟩,rfl⟩ := Perm.decomposeFin.symm.surjective f
      induction p using Fin.cases with
      | zero =>
        obtain ⟨a,b,fa,fb,h⟩ := ih m (by omega) d (by simpa using hf)
        rw [h]; exact add_fixed a b fa fb
      | succ j =>
        have odd : Perm.sign d = -1 := by
          rcases Int.units_eq_one_or (Perm.sign d) with pos|neg
          · simp [Fin.succ_ne_zero,pos] at hf
          · exact neg
        obtain ⟨y,hy,moved⟩ := other_moved d odd j
        cases m with
        | zero => exact (hy (Fin.ext (by omega))).elim
        | succ k =>
          let e := swap y 0
          let g := e.permCongr d
          have ed (x) : e (d x) = g (e x) := by simp [g]
          have ey : e y=0 := swap_apply_left _ _
          have jnz : e j≠0 := fun h => hy (e.injective (ey.trans h.symm))
          have gnz : g 0≠0 := by
            rw [←ey,←ed]
            exact e.injective.ne moved
          obtain ⟨J,hJ⟩ := Fin.exists_succ_eq_of_ne_zero jnz
          have route := relabel e d g ed j.succ
          apply pullback (up e) _ (add (e j) g) (by simpa [place,up,add] using route)
          obtain ⟨⟨z,u⟩,hu⟩ := Perm.decomposeFin.symm.surjective g
          have zg : z=g 0 := by rw [←hu]; simp
          obtain ⟨K,hK⟩ := Fin.exists_succ_eq_of_ne_zero (zg ▸ gnz : z≠0)
          have oddg : Perm.sign g = -1 := by simpa only [g,Perm.sign_permCongr] using odd
          rw [←hu,←hK] at oddg
          have even : Perm.sign u=1 := by simpa [Fin.succ_ne_zero] using oddg
          obtain ⟨a,b,fa,fb,hab⟩ := ih k (by omega) u even
          rw [←hJ,←hu,←hK,hab]
          exact ⟨_,_,insert_full _ _ (insert_full J a fa),
            insert_full _ _ (insert_full (a.symm K) b fb),cross J K a b⟩

theorem full_factorization {n : ℕ} [NeZero n] : ToroidalShuffle.twoCycles n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    intro f hf
    obtain ⟨a,b,⟨e,he⟩,⟨d,hd⟩,rfl⟩ := even_factor n f hf
    have rotate (a e : P (n+1)) (h : ∀ x, e (a x)=finRotate (n+1) (e x)) :
        a=ToroidalShuffle.rotation e := by
      apply Equiv.ext; intro x
      apply e.injective
      simpa [ToroidalShuffle.rotation] using h x
    exact ⟨d,e,by rw [← rotate _ _ he,← rotate _ _ hd]⟩

end ToroidalCycles

namespace OMA.S_mo_271115

/-- The stronger bound holds for both parities at every side length at least 35. -/
theorem diameter_large (n : ℕ) (hn : 35 ≤ n) : diameterAtMost n (6*n-3) := by
  have : NeZero n := ⟨by omega⟩
  exact ToroidalShuffle.diameter_of_two_cycles hn ToroidalCycles.full_factorization

/-- Exactly the diameter conjunct of the proposed problem statement. -/
theorem diameter_requested (n : ℕ) (hn : 34 < n) :
    diameterAtMost n (if n%2=0 then 6*n-3 else 6*n+3) := by
  intro a b ha hb
  obtain ⟨ms,h,works⟩ := diameter_large n hn a b ha hb
  exact ⟨ms,by split <;> omega,works⟩

end OMA.S_mo_271115

theorem OMA.solution : OMA.R_mo_271115_R2.H3 := by
  exact fun n hn _ => OMA.S_mo_271115.diameter_requested n hn
