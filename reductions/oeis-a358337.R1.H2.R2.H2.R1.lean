import OMAReductions.R_oeis_a358337_R1_H2_R2

-- Reduction oeis-a358337.R1.H2.R2.H2.R1 of step oeis-a358337.R1.H2.R2.H2
-- Credit: @a458312

namespace OMA.R_oeis_a358337_R1_H2_R2_H2_R1

open OMA.S_oeis_a358337 Finset

/-!
# Four diagonal cutoffs and a two-line collision test

This is a finite-table approach to the strict improvement step. Work
with the four signed sums L = ±x ± y. A window is a rectangle in the
two diagonal coordinates. A record is the first site on a supporting
line. A change there requires inspecting only two lines of one wave.

We check a pair only if for EACH orientation either both points are
inside the cutoff, or both are just one step outside at equal x parity.
All other pairs can be separated by a further perturbation. Thus the
only tests are in the window and in at most four short exterior strips.
At a fixed radius h all tested sites are in the diamond of radius h+1.

H1 asks for the extension mechanism and an explicit choice bound.
H2 is a question about finite integer tables: if a label is missing,
at some radius the collision test must allow a strict improvement.
It suffices to treat tables already obeying the cubic bound at every
record in every smaller window. For fixed r, all tested positions,
cutoffs (the origin is inside) and indices are bounded; table values
are integers. No probabilistic estimate on obstructions is imposed.

Uses grid lemmas via @qadmium. See also their reduction on corner
obstructions. Here all directions, asymmetric cutoffs and both
active lines of the update are allowed.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa15b797d1f5b4ca58f00239c8fefb0db5fcd759/reductions/oeis-a358337.R1.H2.R1.H2.R1.lean#L10-L186 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem grid_facts :
    Function.Bijective spiralCell ∧
    (∀ n r : ℕ, n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r) ∧
    ∀ r : ℕ, 0 < r →
      spiralCell ((2*r-1)^2+(2*r-1)) = ((r:ℤ),(r:ℤ)) ∧
      ∀ i < (2*r-1)^2+(2*r-1), (spiralCell i).1+(spiralCell i).2 < 2*(r:ℤ) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L7-L11 (via LTS Wiki)
  let border (r k : ℤ) : ℤ × ℤ :=
    if k < 2*r then (r,1-r+k)
    else if k < 4*r then (3*r-1-k,r)
    else if k < 6*r then (-r,5*r-1-k)
    else (1-7*r+k,-r)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L13-L13 (via LTS Wiki)
  let radius (u : ℤ × ℤ) : ℤ := max (max u.1 (-u.1)) (max u.2 (-u.2))

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L15-L19 (via LTS Wiki)
  let offset (u : ℤ × ℤ) (r : ℤ) : ℤ :=
    if u.1=r ∧ -r<u.2 then u.2+r-1
    else if u.2=r then 3*r-1-u.1
    else if u.1 = -r then 5*r-1-u.2
    else u.1+7*r-1

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L21-L24 (via LTS Wiki)
  have border_parameters {r k : ℤ} (hr : 0<r) (h0 : 0≤k) (hk : k<8*r) :
      radius (border r k)=r ∧ offset (border r k) r=k := by
    unfold border
    split_ifs <;> simp only [radius,offset] <;> constructor <;> (try split_ifs) <;> (try simp only [true_and] at *) <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L26-L42 (via LTS Wiki)
  have recover_vertex (u : ℤ × ℤ) (hu : u≠(0,0)) :
      let r := radius u
      let k := offset u r
      0<r ∧ 0≤k ∧ k<8*r ∧ border r k=u := by
    obtain ⟨x,y⟩ := u
    let r := radius (x,y)
    change 0<r ∧ 0≤offset (x,y) r ∧ offset (x,y) r<8*r ∧ border r (offset (x,y) r)=(x,y)
    have hxy : x≠0 ∨ y≠0 := by
      by_contra! h
      exact hu (Prod.ext h.1 h.2)
    have hside : (-r≤x ∧ x≤r ∧ -r≤y ∧ y≤r) ∧
        (x=r ∨ x= -r ∨ y=r ∨ y= -r) := by
      simp only [r,radius]
      omega
    have hr : 0<r := by omega
    simp only [offset]
    split_ifs <;> simp only [border] <;> (try split_ifs) <;> simp only [Prod.mk.injEq] <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L44-L55 (via LTS Wiki)
  have index_bounds {n : ℕ} (hn : n≠0) :
      let r := spiralRadius n
      0<r ∧ (2*r-1)^2≤n ∧ n<(2*r+1)^2 := by
    let s := n.sqrt
    let r := spiralRadius n
    have lo := Nat.sqrt_le' n
    have hi := Nat.lt_succ_sqrt' n
    have hs : 0<s := Nat.sqrt_pos.mpr (by omega)
    have hlow : 2*r-1 ≤ s := by dsimp [r,spiralRadius,s]; omega
    have hupp : s+1 ≤ 2*r+1 := by dsimp [r,spiralRadius,s]; omega
    exact ⟨by dsimp [r,spiralRadius,s] at *;omega, (Nat.pow_le_pow_left hlow 2).trans lo,
      hi.trans_le (Nat.pow_le_pow_left hupp 2)⟩

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L57-L61 (via LTS Wiki)
  have shell_size (r : ℕ) (hr : 0<r) : (2*r+1)^2=(2*r-1)^2+8*r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [show 2*s.succ-1=2*s+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L63-L68 (via LTS Wiki)
  have shell_radius (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralRadius ((2*r-1)^2+k)=r := by
    have lo : 2*r-1 ≤ Nat.sqrt ((2*r-1)^2+k) := Nat.le_sqrt'.2 (by omega)
    have hi : Nat.sqrt ((2*r-1)^2+k) < 2*r+1 := Nat.sqrt_lt'.2 (by rw [shell_size r hr]; omega)
    unfold spiralRadius
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L70-L76 (via LTS Wiki)
  have shell_at (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralCell ((2*r-1)^2+k)=border r k := by
    have ht : 0 < (2*r-1)^2 := pow_pos (by omega) 2
    simp only [spiralCell,show (2*r-1)^2+k≠0 by omega,if_false,shell_radius r k hr hk,
      Nat.add_sub_cancel_left]
    unfold border
    split_ifs <;> first | rfl | exfalso; omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L78-L86 (via LTS Wiki)
  have parameters (n : ℕ) (hn : n≠0) :
      ∃ r k : ℕ, 0<r ∧ k<8*r ∧ n=(2*r-1)^2+k := by
    obtain ⟨hr,hl,hu⟩ := index_bounds hn
    let r := spiralRadius n
    change (2*r-1)^2≤n at hl
    refine ⟨r,n-(2*r-1)^2,hr,?_,by omega⟩
    change n<(2*r+1)^2 at hu
    rw [shell_size r hr] at hu
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L88-L128 (via LTS Wiki)
  have spiral_bijective : Function.Bijective spiralCell := by
    constructor
    · intro m n he
      by_cases hm : m=0
      · subst m
        by_contra hn
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters n (by omega)
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [←he] at h
        change 0=(r:ℤ) at h
        omega
      by_cases hn : n=0
      · subst n
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [he] at h
        change 0=(r:ℤ) at h
        omega
      obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
      obtain ⟨s,l,hs,hl,rfl⟩ := parameters n hn
      rw [shell_at r k hr hk,shell_at s l hs hl] at he
      obtain ⟨hR,hK⟩ := border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)
      obtain ⟨hS,hL⟩ := border_parameters (r:=(s:ℤ)) (k:=(l:ℤ)) (by omega) (by omega) (by omega)
      rw [he, hS] at hR
      have eqrs : r=s := by omega
      subst s
      rw [he,hL] at hK
      have eqkl : k=l := by omega
      subst l
      rfl
    · intro u
      by_cases hu : u=(0,0)
      · exact ⟨0,by simp [spiralCell,hu]⟩
      obtain ⟨hr,hk,hupp,hrecover⟩ := recover_vertex u hu
      let r := (radius u).toNat
      let k := (offset u (radius u)).toNat
      have hcr : (r:ℤ)=radius u := Int.toNat_of_nonneg (by omega)
      have hck : (k:ℤ)=offset u (radius u) := Int.toNat_of_nonneg hk
      exact ⟨(2*r-1)^2+k,by rw [shell_at r k (by omega) (by omega),hcr,hck]; exact hrecover⟩

  have sq (n r : ℕ) : n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r := by
    by_cases hz : n=0
    · subst n; simp [spiralCell]
    obtain ⟨s,k,hs,hk,rfl⟩ := parameters n hz
    rw [shell_at s k hs hk]
    have eq := (border_parameters (r := (s:ℤ)) (k := (k:ℤ)) (by omega) (by omega) (by omega)).1
    simp only [radius,abs_eq_max_neg] at eq ⊢
    constructor
    · intro hi
      have hs' : s ≤ r := by
        by_contra! h
        have := Nat.pow_le_pow_left (show 2*r+1 ≤ 2*s-1 by omega) 2
        omega
      omega
    · intro hh
      have sr : s ≤ r := by omega
      have := Nat.pow_le_pow_left (show 2*s+1 ≤ 2*r+1 by omega) 2
      rw [shell_size s hs] at this
      omega
  refine ⟨spiral_bijective,sq,?_⟩
  intro r hr
  constructor
  · rw [shell_at r (2*r-1) hr (by omega)]
    simp only [border]
    split_ifs <;> ext <;> omega
  intro i hi
  by_cases h : i < (2*r-1)^2
  · have q := (sq i (r-1)).mp (by rwa [show 2*(r-1)+1=2*r-1 by omega])
    simp only [abs_eq_max_neg] at q
    omega
  let k := i-(2*r-1)^2
  have ek : i = (2*r-1)^2+k := by dsimp [k]; omega
  have ek' : k < 2*r-1 := by omega
  rw [ek,shell_at r k hr (by omega)]
  simp only [border, if_pos (show (k:ℤ)<2*r by omega)]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa15b797d1f5b4ca58f00239c8fefb0db5fcd759/reductions/oeis-a358337.R1.H2.R1.H2.R1.lean#L188-L225 (via LTS Wiki)
theorem sum_neighbors (g : ℤ × ℤ → ℤ) (i : ℕ) (S : Finset ℕ)
    (hs : ∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) :
    let x := (spiralCell i).1
    let y := (spiralCell i).2
    (∑ j ∈ S, g (spiralCell j)) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L135-L135 (via LTS Wiki)
  let neigh (x y : ℤ) : Finset (ℤ × ℤ) := {(x-1,y),(x+1,y),(x,y-1),(x,y+1)}

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L137-L140 (via LTS Wiki)
  have neigh_mem (x y : ℤ) (v : ℤ × ℤ) : v∈neigh x y ↔ Adjacent v (x,y) := by
    obtain ⟨a,b⟩ := v
    simp only [neigh,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Adjacent,abs_eq_max_neg]
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L142-L151 (via LTS Wiki)
  have neigh_sum (g : ℤ × ℤ → ℤ) (x y : ℤ) :
      (neigh x y).sum g = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1) := by
    have edge1 : (x-1,y)∉({(x+1,y),(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
    have edge2 : (x+1,y)∉({(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
    have edge3 : (x,y-1)∉({(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_singleton,Prod.mk.injEq];omega
    dsimp only [neigh]
    rw [Finset.sum_insert edge1,Finset.sum_insert edge2,Finset.sum_insert edge3,Finset.sum_singleton]
    ring
  dsimp only
  rw [← neigh_sum]
  apply Finset.sum_bij (fun j _ => spiralCell j)
  · intro j hj
    rw [neigh_mem]
    exact (hs j).mp hj
  · intro j _ k _ he
    exact grid_facts.1.1 he
  · intro u hu
    obtain ⟨j,rfl⟩ := grid_facts.1.2 u
    exact ⟨j,(hs j).mpr ((neigh_mem ..).mp hu), rfl⟩
  · intros; rfl

/-- Pass between the spiral enumeration and the lattice equation. -/
theorem lift_grid {a : ℕ → ℤ} (ha : IsSumSpiral a) :
    ∃ F : ℤ × ℤ → ℤ, (∀ x y : ℤ, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧ Function.Injective F ∧ ∀ i, F (spiralCell i) = a i := by
  let e := Equiv.ofBijective spiralCell grid_facts.1
  let F : ℤ × ℤ → ℤ := fun p => a (e.symm p)
  have link (i : ℕ) : F (spiralCell i) = a i := congrArg a (e.symm_apply_apply i)
  refine ⟨F,?_,ha.1.comp e.symm.injective,link⟩
  intro x y
  obtain ⟨i,hi⟩ := grid_facts.1.2 (x,y)
  obtain ⟨S,hs,hv⟩ := ha.2 i
  have hn := sum_neighbors F i S hs
  rw [hi] at hn
  rw [← hi,link,hv]
  exact (Finset.sum_congr rfl fun j _ => (link j).symm).trans hn

/-- The extension theorem and the cubic bound for a single record.
The input need only be valid on a finite diamond. -/
def H1 : Prop :=
  let rho := fun p : ℤ × ℤ => |p.1| + |p.2|
  let x := fun (d : Bool × Bool) (p : ℤ × ℤ) => if d.1 then -p.1 else p.1
  let L := fun (d : Bool × Bool) (p : ℤ × ℤ) => x d p + (if d.2 then -p.2 else p.2)
  let box := fun (w : Bool × Bool → ℤ) (p : ℤ × ℤ) => ∀ e, L e p ≤ w e
  let mask := fun (d : Bool × Bool) (b : ℤ) (p : ℤ × ℤ) =>
    let s := if x d p % 2 = 0 then (1:ℤ) else -1
    if L d p = b then s else if L d p = b+1 then -(x d p)*s else 0
  let edit := fun (F : ℤ × ℤ → ℤ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
      (t : ℤ) (p : ℤ × ℤ) => F p + t*mask d (w d) p
  let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
    ∀ p q, (∀ e, (L e p ≤ w e ∧ L e q ≤ w e) ∨
      (L e p = w e + 1 ∧ L e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
  let valid := fun (r : ℕ) (F : ℤ × ℤ → ℤ) =>
    (∀ x y, |x|+|y| ≤ (r:ℤ) →
      F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
    ∀ p q, rho p ≤ (r:ℤ)+1 → rho q ≤ (r:ℤ)+1 → F p = F q → p = q
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, box w (spiralCell i)) ∧
    L d (spiralCell n) = w d ∧ ∀ i < n, L d (spiralCell i) < w d
  ∀ (r : ℕ) (F : ℤ × ℤ → ℤ), valid r F →
    ∀ (n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool), front r n w d →
      (∃ t, clean w (edit F w d t) ∧
        |edit F w d t (spiralCell n)| ≤ ((2*(2*r+3)^3:ℕ):ℤ)) ∧
      ∀ t, clean w (edit F w d t) →
        ∃ a : ℕ → ℤ, IsSumSpiral a ∧
          (∀ i, box w (spiralCell i) → a i = edit F w d t (spiralCell i)) ∧
          ∀ y : ℤ, ∃ i, rho (spiralCell i) ≤ (r:ℤ)+2*|y|+2 ∧ a i = y

/-- At each proposed radius this uses only entries of one finite table.
A witness for improvement is a direction, an offset, and four cutoffs.
There is no quantifier over infinite solutions or completions. -/
def H2 : Prop :=
  let rho := fun p : ℤ × ℤ => |p.1| + |p.2|
  let x := fun (d : Bool × Bool) (p : ℤ × ℤ) => if d.1 then -p.1 else p.1
  let L := fun (d : Bool × Bool) (p : ℤ × ℤ) => x d p + (if d.2 then -p.2 else p.2)
  let box := fun (w : Bool × Bool → ℤ) (p : ℤ × ℤ) => ∀ e, L e p ≤ w e
  let mask := fun (d : Bool × Bool) (b : ℤ) (p : ℤ × ℤ) =>
    let s := if x d p % 2 = 0 then (1:ℤ) else -1
    if L d p = b then s else if L d p = b+1 then -(x d p)*s else 0
  let edit := fun (F : ℤ × ℤ → ℤ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
      (t : ℤ) (p : ℤ × ℤ) => F p + t*mask d (w d) p
  let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
    ∀ p q, (∀ e, (L e p ≤ w e ∧ L e q ≤ w e) ∨
      (L e p = w e + 1 ∧ L e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
  let valid := fun (r : ℕ) (F : ℤ × ℤ → ℤ) =>
    (∀ x y, |x|+|y| ≤ (r:ℤ) →
      F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
    ∀ p q, rho p ≤ (r:ℤ)+1 → rho q ≤ (r:ℤ)+1 → F p = F q → p = q
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, box w (spiralCell i)) ∧
    L d (spiralCell n) = w d ∧ ∀ i < n, L d (spiralCell i) < w d
  ∀ z : ℤ, ∃ r : ℕ, ∀ F : ℤ × ℤ → ℤ, valid r F →
    (∀ p, rho p ≤ (r:ℤ) → F p ≠ z) →
    (∀ h ≤ r, ∀ (n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool),
      front h n w d → |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ)) →
    ∃ (n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) (t : ℤ),
      front r n w d ∧ clean w (edit F w d t) ∧
      priority (edit F w d t (spiralCell n)) < priority (F (spiralCell n))

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a358337_R1_H2_R2.H2 := by
  intro produce force z
  obtain ⟨r,rule⟩ := force z
  refine ⟨r,?_⟩
  intro b hb pin _
  obtain ⟨j,hj,bj⟩ := pin
  obtain ⟨F,eqn,inj,link⟩ := lift_grid hb
  let rho := fun p : ℤ × ℤ => |p.1| + |p.2|
  let x := fun (d : Bool × Bool) (p : ℤ × ℤ) => if d.1 then -p.1 else p.1
  let L := fun (d : Bool × Bool) (p : ℤ × ℤ) => x d p + (if d.2 then -p.2 else p.2)
  let box := fun (w : Bool × Bool → ℤ) (p : ℤ × ℤ) => ∀ e, L e p ≤ w e
  let mask := fun (d : Bool × Bool) (b : ℤ) (p : ℤ × ℤ) =>
    let s := if x d p % 2 = 0 then (1:ℤ) else -1
    if L d p = b then s else if L d p = b+1 then -(x d p)*s else 0
  let edit := fun (F : ℤ × ℤ → ℤ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
      (t : ℤ) (p : ℤ × ℤ) => F p + t*mask d (w d) p
  let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
    ∀ p q, (∀ e, (L e p ≤ w e ∧ L e q ≤ w e) ∨
      (L e p = w e + 1 ∧ L e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
  let valid := fun (r : ℕ) (F : ℤ × ℤ → ℤ) =>
    (∀ x y, |x|+|y| ≤ (r:ℤ) →
      F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
    ∀ p q, rho p ≤ (r:ℤ)+1 → rho q ≤ (r:ℤ)+1 → F p = F q → p = q
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, box w (spiralCell i)) ∧
    L d (spiralCell n) = w d ∧ ∀ i < n, L d (spiralCell i) < w d
  have ok (h : ℕ) : valid h F := ⟨fun x y _ => eqn x y,fun _ _ _ _ e => inj e⟩
  have miss (p : ℤ × ℤ) (hp : rho p ≤ (r:ℤ)) : F p ≠ z := by
    intro e
    have same := inj (e.trans ((link j).trans bj).symm)
    rw [same,hj] at hp
    simp only [rho,abs_eq_max_neg] at hp
    omega
  by_contra no
  have minimal {h n : ℕ} (le : h ≤ r) {w : Bool × Bool → ℤ} {d : Bool × Bool}
      (face : front h n w d) (t : ℤ) (good : clean w (edit F w d t)) :
      priority (F (spiralCell n)) ≤ priority (edit F w d t (spiralCell n)) := by
    by_contra! better
    obtain ⟨a,ha,agree,bound⟩ := (produce h F (ok h) n w d face).2 t good
    obtain ⟨small,boxIn,_,first⟩ := face
    apply no
    refine ⟨n,a,?_,ha,?_,?_,?_⟩
    · intro i hi
      have u (e : Bool × Bool) := (boxIn i hi e).trans (small e)
      have a1 := u (false,false)
      have a2 := u (false,true)
      have a3 := u (true,false)
      have a4 := u (true,true)
      simp only [x,L,if_true,Bool.false_eq_true,if_false,abs_eq_max_neg] at a1 a2 a3 a4 ⊢
      omega
    · intro y
      obtain ⟨i,hi,e⟩ := bound y
      exact ⟨i,hi.trans (by omega),e⟩
    · intro i hi
      have same : a i = edit F w d t (spiralCell i) := agree i (boxIn i hi.le)
      have before := first i hi
      rw [same,← link]
      have lo : L d (spiralCell i) ≠ w d := by omega
      have lo' : L d (spiralCell i) ≠ w d+1 := by omega
      simp only [edit,mask,if_neg lo,if_neg lo',mul_zero,add_zero]
    have same : a n = edit F w d t (spiralCell n) := agree n (boxIn n le_rfl)
    rw [same,← link]
    exact better
  have size (h : ℕ) (le : h ≤ r) (n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
      (face : front h n w d) : |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ) := by
    obtain ⟨t,good,bound⟩ := (produce h F (ok h) n w d face).1
    have le' := minimal le face t good
    change |edit F w d t (spiralCell n)| ≤ _ at bound
    generalize edit F w d t (spiralCell n) = v at bound le'
    unfold priority at le'
    simp only [abs_eq_max_neg] at bound ⊢
    split_ifs at le' <;> omega
  obtain ⟨n,w,d,t,face,good,drop⟩ := rule F (ok r) miss size
  exact (not_lt_of_ge (minimal le_rfl face t good)) drop

end OMA.R_oeis_a358337_R1_H2_R2_H2_R1
