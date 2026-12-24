import OMAStatements.S_oeis_a319018

-- Reduction oeis-a319018.R2 of A319018: Number of ON cells after n generations of two-dimensional automaton based on knight moves (see Comments for definition).
-- Credit: @ksepehr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a319018_R2

open OMA.S_oeis_a319018

/- Time t means the update from onCells t to onCells (t+1).
   Fold to the octant u ≥ v ≥ 0. At scale d the point (2d,d)
   is a new source. The two lines u+2v=4d and 2u-v=3d through
   that source bound a sector facing outwards. -/

/-- Doubling away from two triangular regions. This includes symmetry,
    existence of all eight predicted cells, the small scales, and
    confinement of any exception to the two regions. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let d : ℕ := 2^k
    (∀ u v : ℤ, 0 ≤ v → v ≤ u →
      ((u,v) ∈ onCells (d+1) ∧ (u,v) ∉ onCells d) →
      u = 2*(d:ℤ) ∧ v = d) →
    ∀ x y : ℤ,
      let u := max |x| |y|
      let v := min |x| |y|
      let born := fun a b : ℤ => (a,b) ∈ onCells (2*d+1) ∧ (a,b) ∉ onCells (2*d)
      (born x y ↔ born u v) ∧
      (u = 4*(d:ℤ) ∧ v = 2*(d:ℤ) → born x y) ∧
      (born u v → ¬ (u = 4*(d:ℤ) ∧ v = 2*(d:ℤ)) →
        16 ≤ d ∧ 0 < v ∧ v < u ∧ 2*(d:ℤ) < u+v ∧
        u+10 < 4*(d:ℤ) ∧ u+v+4 < 6*(d:ℤ) ∧
        ((2*(d:ℤ)-u ≤ 8 ∧ 2*(d:ℤ)-u ≠ 5) ∨ 3*(d:ℤ)-u-v ≤ 1) ∧
        (u+2*v < 4*(d:ℤ) ∨ 2*u-v < 3*(d:ℤ)))

/-- Exclude the triangle towards the horizontal axis, assuming the
    octant inclusion at earlier powers of two. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let d : ℕ := 2^k
    16 ≤ d →
    (∀ j : ℕ, j ≤ k → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^j+1) ∧ (a,b) ∉ onCells (2^j)) →
      a = 2*↑(2^j:ℕ) ∧ b = ↑(2^j:ℕ)) →
    ∀ u v : ℤ,
      0 < v → v < u → 2*(d:ℤ) < u+v →
      u+10 < 4*(d:ℤ) → u+v+4 < 6*(d:ℤ) →
      ((2*(d:ℤ)-u ≤ 8 ∧ 2*(d:ℤ)-u ≠ 5) ∨ 3*(d:ℤ)-u-v ≤ 1) →
      u+2*v < 4*(d:ℤ) →
      ¬ ((u,v) ∈ onCells (2*d+1) ∧ (u,v) ∉ onCells (2*d))

/-- Exclude the triangle towards the diagonal, assuming the
    octant inclusion at earlier powers of two. -/
def H3 : Prop :=
  ∀ k : ℕ,
    let d : ℕ := 2^k
    16 ≤ d →
    (∀ j : ℕ, j ≤ k → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^j+1) ∧ (a,b) ∉ onCells (2^j)) →
      a = 2*↑(2^j:ℕ) ∧ b = ↑(2^j:ℕ)) →
    ∀ u v : ℤ,
      0 < v → v < u → 2*(d:ℤ) < u+v →
      u+10 < 4*(d:ℤ) → u+v+4 < 6*(d:ℤ) →
      ((2*(d:ℤ)-u ≤ 8 ∧ 2*(d:ℤ)-u ≠ 5) ∨ 3*(d:ℤ)-u-v ≤ 1) →
      2*u-v < 3*(d:ℤ) →
      ¬ ((u,v) ∈ onCells (2*d+1) ∧ (u,v) ∉ onCells (2*d))

theorem geometry (k : ℕ) (x y : ℤ) :
    (max |x| |y|=2*↑(2^k:ℕ) ∧ min |x| |y|=↑(2^k:ℕ)) ↔
    (y=2*x ∨ y= -2*x ∨ x=2*y ∨ x= -2*y) ∧ x^2+y^2=5*4^k := by
  let d := ((2^k:ℕ):ℤ)
  have h4 : (4:ℤ)^k=d^2 := by
    unfold d
    rw [Int.natCast_pow,show ((2:ℕ):ℤ)=2 by decide,show (4:ℤ)=2^2 by decide,
      ←pow_mul,Nat.mul_comm,pow_mul]
  rw [h4,abs_eq_max_neg,abs_eq_max_neg]
  have hd : 0 ≤ d := Int.natCast_nonneg _
  constructor
  · intro h
    have h1 : (x=d ∨ x= -d) ∧ (y=2*d ∨ y= -2*d) ∨
        (y=d ∨ y= -d) ∧ (x=2*d ∨ x= -2*d) := by omega
    refine ⟨by omega,?_⟩
    rcases h1 with ⟨hx|hx,hy|hy⟩|⟨hy|hy,hx|hx⟩ <;>
      rw [hx,hy] <;> ring
  · rintro ⟨h,e⟩
    have f (v : ℤ) (hv : v^2=d^2) : v=d ∨ v= -d := by
      have p : (v-d)*(v+d)=0 := by nlinarith
      rcases mul_eq_zero.mp p with h|h <;> omega
    rcases h with h|h|h|h
    · rw [h] at e; have p := f x (by nlinarith); omega
    · rw [h] at e; have p := f x (by nlinarith); omega
    · rw [h] at e; have p := f y (by nlinarith); omega
    · rw [h] at e; have p := f y (by nlinarith); omega

theorem octant (shell : H1) (axis : H2) (diag : H3) (k : ℕ) :
    ∀ x y : ℤ, ((x,y) ∈ onCells (2^k+1) ∧ (x,y) ∉ onCells (2^k)) ↔
      max |x| |y| = 2*↑(2^k:ℕ) ∧ min |x| |y| = ↑(2^k:ℕ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y
    cases k with
    | zero =>
      simp [onCells, ExistsUnique, knightNeighbors, abs_eq_max_neg]
      omega
    | succ k =>
      have prev (j : ℕ) (hj : j ≤ k) (a b : ℤ) (hb : 0 ≤ b) (ha : b ≤ a)
          (hf : (a,b) ∈ onCells (2^j+1) ∧ (a,b) ∉ onCells (2^j)) :
          a = 2*↑(2^j:ℕ) ∧ b = ↑(2^j:ℕ) := by
        have h := (ih j (by omega) a b).mp hf
        rwa [abs_of_nonneg (le_trans hb ha), abs_of_nonneg hb, max_eq_left ha,
          min_eq_right ha] at h
      let d : ℕ := 2^k
      rw [show 2^(k+1) = 2*d by rw [Nat.pow_succ, Nat.mul_comm]]
      obtain ⟨folded,tip,rest⟩ := shell k (prev k le_rfl) x y
      constructor
      · intro hf
        have h := folded.mp hf
        by_contra hn
        obtain ⟨hd,hy,hx,hs,hu,hv,hw,region⟩ := rest h (by dsimp only [d] at hn; omega)
        rcases region with ha|hb
        · exact axis k hd prev _ _ hy hx hs hu hv hw ha h
        · exact diag k hd prev _ _ hy hx hs hu hv hw hb h
      · intro h
        apply tip
        dsimp only [d] at h
        omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a319018.main := by
  intro shell axis diag k
  ext p
  rcases p with ⟨x,y⟩
  exact (octant shell axis diag k x y).trans (geometry k x y)

end OMA.R_oeis_a319018_R2
