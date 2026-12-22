import OMAStatements.S_oeis_a383579

/-!
The weights and polynomial are the conjectured choices in OEIS A383579
(https://oeis.org/A383579). We prove the full lower bound, the first
gap of this family, and an O(n^2) cutoff for each competing weight.
Only upper bounds over bounded positive distinct weights remain.
-/

namespace OMA.R_oeis_a383579_R1
open OMA.S_oeis_a383579

/-- A point covered by the column with fixed x and fixed y+z. -/
private lemma column (i j n x u r : ℤ) (hu : |u| + |x| ≤ n)
    (hv : |2*r-((2*j+1)*u+2*i*x)| + |x| ≤ n) :
    ∃ a b c : ℤ, a*i+b*j+c*(j+1)=r ∧ |a|+|b|+|c| ≤ n := by
  let z := r-x*i-u*j
  refine ⟨x,u-z,z,by dsimp [z]; ring,?_⟩
  have h : 2*r-((2*j+1)*u+2*i*x) = 2*z-u := by dsimp [z]; ring
  rw [h] at hv
  have a := le_abs_self u
  have b := neg_le_abs u
  have c := le_abs_self (2*z-u)
  have d := neg_le_abs (2*z-u)
  rcases le_total 0 (u-z) with h|h <;> rcases le_total 0 z with g|g
  · rw [abs_of_nonneg h,abs_of_nonneg g]; omega
  · rw [abs_of_nonneg h,abs_of_nonpos g]; omega
  · rw [abs_of_nonpos h,abs_of_nonneg g]; omega
  · rw [abs_of_nonpos h,abs_of_nonpos g]; omega

/-- In block t the even columns use u=t. Odd columns use u=t+1,
except for one wrap-around column in the last block. -/
private lemma block (n m i j t r : ℤ) (hm : 0 ≤ m) (hh : 2 ≤ n-2*m)
    (hi : i=2*n-2*m-1) (hj : 2*j+1=i*(4*m+3))
    (ht : 0 ≤ t) (ht' : t < n-2*m)
    (left : (2*j+1)*t+n < 2*r) (right : 2*r ≤ (2*j+1)*(t+1)+n) :
    ∃ a b c : ℤ, a*i+b*j+c*(j+1)=r ∧ |a|+|b|+|c| ≤ n := by
  let C := fun u : ℤ => (2*j+1)*t+2*i*u
  let R := ∃ a b c : ℤ, a*i+b*j+c*(j+1)=r ∧ |a|+|b|+|c| ≤ n
  have advance (u : ℤ) (u0 : 0 ≤ u) (um : u ≤ 2*m+1)
      (prev : 2*r ≤ C u+n-u → R) :
      (2*r ≤ C u+i+n-(2*m+1-u) → R) ∧
      (u < 2*m+1 → 2*r ≤ C (u+1)+n-(u+1) → R) := by
    have next : C (u+1) = C u + 2*i := by unfold C; ring
    by_cases edge : u = 0 ∧ t+1=n-2*m
    · obtain ⟨rfl,hend⟩ := edge
      have mid : (2*j+1)*(t-1)+2*i*(2*m+2) = C 0 + i := by
        dsimp [C]; linear_combination -hj
      have even : C 0+i+n-(2*m+2)=2*(j*t+2*n-3*m-2) := by
        dsimp [C]; linear_combination hi + hend
      have oddcol (hr : 2*r ≤ C 0+i+n-(2*m+1-0)) : R := by
        by_cases h : 2*r ≤ C 0+n-0
        · exact prev h
        apply column i j n (2*m+2) (t-1) r
        · rw [abs_of_nonneg (by omega : 0 ≤ t-1),abs_of_nonneg (by omega : 0 ≤ 2*m+2)]
          omega
        · rw [mid,abs_of_nonneg (by omega : 0 ≤ 2*m+2)]
          have v : |2*r-(C 0+i)| ≤ n-(2*m+2) := abs_le.mpr ⟨by omega,by omega⟩
          omega
      refine ⟨oddcol,?_⟩
      intro small hr
      by_cases h : 2*r ≤ C 0+i+n-(2*m+1-0)
      · exact oddcol h
      apply column i j n (0+1) t r
      · rw [abs_of_nonneg ht,abs_of_nonneg (by omega : (0:ℤ) ≤ 0+1)]; omega
      · change |2*r-C (0+1)| + |(0:ℤ)+1| ≤ n
        have v : |2*r-C (0+1)| ≤ n-1 := abs_le.mpr ⟨by omega,by omega⟩
        rw [abs_of_nonneg (by omega : (0:ℤ) ≤ 0+1)]; omega
    · have mid : (2*j+1)*(t+1)+2*i*(u-(2*m+1)) = C u+i := by
        dsimp [C]; linear_combination hj
      have oddcol (hr : 2*r ≤ C u+i+n-(2*m+1-u)) : R := by
        by_cases h : 2*r ≤ C u+n-u
        · exact prev h
        apply column i j n (u-(2*m+1)) (t+1) r
        · rw [abs_of_nonneg (by omega : 0 ≤ t+1),abs_of_nonpos (by omega : u-(2*m+1) ≤ 0)]
          omega
        · rw [mid,abs_of_nonpos (by omega : u-(2*m+1) ≤ 0)]
          have v : |2*r-(C u+i)| ≤ n-(2*m+1-u) := abs_le.mpr ⟨by omega,by omega⟩
          omega
      refine ⟨oddcol,?_⟩
      intro small hr
      by_cases h : 2*r ≤ C u+i+n-(2*m+1-u)
      · exact oddcol h
      apply column i j n (u+1) t r
      · rw [abs_of_nonneg ht,abs_of_nonneg (by omega : 0 ≤ u+1)]; omega
      · change |2*r-C (u+1)| + |u+1| ≤ n
        have v : |2*r-C (u+1)| ≤ n-(u+1) := abs_le.mpr ⟨by omega,by omega⟩
        rw [abs_of_nonneg (by omega : 0 ≤ u+1)]; omega
  have through (v : ℕ) : (v:ℤ) ≤ 2*m+1 → 2*r ≤ C v+n-v → R := by
    induction v with
    | zero => intro _ h; simp [C] at h; omega
    | succ v ih =>
      intro le h
      push_cast at le h
      exact (advance v (by omega) (by omega) (ih (by omega))).2 (by omega) h
  have hlast : ((2*m+1).toNat:ℤ) = 2*m+1 := by omega
  have H := through (2*m+1).toNat
  rw [hlast] at H
  apply (advance (2*m+1) (by omega) le_rfl (H le_rfl)).1
  have eq : C (2*m+1)+i = (2*j+1)*(t+1) := by
    dsimp [C]; linear_combination -hj
  omega

private lemma parameter (n : ℕ) (m : ℤ) (hm : 0 ≤ m) (hh : 2 ≤ (n:ℤ)-2*m) :
    (P n m).toNat ∈ S n := by
  let i : ℤ := 2*n-2*m-1
  let j : ℤ := 4*n*m-4*m^2+3*n-5*m-2
  have hi : i=2*n-2*m-1 := rfl
  have hj : 2*j+1=i*(4*m+3) := by dsimp [i,j]; ring
  have hp : 2*P n m = (2*j+1)*((n:ℤ)-2*m)+n := by dsimp [P,j]; ring
  have hpos : 0 ≤ P n m := by
    have a : 0 < i := by omega
    have b : 0 < 2*j+1 := by rw [hj]; positivity
    have c := mul_nonneg b.le (show 0 ≤ (n:ℤ)-2*m by omega)
    omega
  refine ⟨i,j,j+1,?_⟩
  intro r hr
  have go (t : ℕ) : (t:ℤ) ≤ (n:ℤ)-2*m → 2*(r:ℤ) ≤ (2*j+1)*(t:ℤ)+n →
      ∃ a b c : ℤ, a*i+b*j+c*(j+1)=r ∧ |a|+|b|+|c| ≤ n := by
    induction t with
    | zero =>
      intro _ h
      apply column i j n 0 0 r
      · simp
      · simpa using h
    | succ t ih =>
      intro ht upper
      push_cast at ht upper
      by_cases le : 2*(r:ℤ) ≤ (2*j+1)*(t:ℤ)+n
      · exact ih (by omega) le
      exact block n m i j t r hm hh hi hj (by omega) (by omega) (by omega) upper
  have last := go ((n:ℤ)-2*m).toNat
  have e : (((n:ℤ)-2*m).toNat:ℤ) = (n:ℤ)-2*m := by omega
  rw [e] at last
  apply last le_rfl
  omega

private lemma dominated (n m : ℤ) (hn : 6 ≤ n) (hm : 0 ≤ m) (hm' : m < n)
    (hh : n-2*m < 2) : P n m ≤ P n 0 := by
  have iden : 2*P n m = (2*n-2*m-1)*(4*m+3)*(n-2*m)+n := by unfold P; ring
  have zero : P n 0 = 3*n^2-n := by unfold P; ring
  by_cases small : n-2*m ≤ 0
  · have pos := mul_nonneg (show 0 ≤ 2*n-2*m-1 by omega) (show 0 ≤ 4*m+3 by omega)
    have nonp := mul_nonpos_of_nonneg_of_nonpos pos small
    rw [zero]
    nlinarith only [iden,nonp,hn]
  · have e : n=2*m+1 := by omega
    rw [e]
    unfold P
    nlinarith only [hm]

private lemma lower (n : ℕ) (hn : 5 < n) :
    ((Finset.range n).sup fun m => (P n m).toNat) ∈ S n := by
  obtain ⟨m,hm,eq⟩ := Finset.exists_mem_eq_sup (Finset.range n)
    (by exact ⟨0,Finset.mem_range.mpr (by omega)⟩) (fun m => (P n m).toNat)
  rw [eq]
  have lt := Finset.mem_range.mp hm
  by_cases h : 2 ≤ (n:ℤ)-2*m
  · exact parameter n m (by omega) h
  have e := dominated n m (by omega) (by omega) (by omega) (by omega)
  obtain ⟨i,j,k,h'⟩ := parameter n 0 (by decide) (by omega)
  exact ⟨i,j,k,fun s hs => h' s (by omega)⟩

/-- The explicit construction first misses P+1. -/
private lemma first_gap (n m i j x y z : ℤ) (hm : 0 ≤ m) (hh : 2 ≤ n-2*m)
    (hi : i=2*n-2*m-1) (hj : 2*j+1=i*(4*m+3))
    (cost : |x|+|y|+|z| ≤ n) : x*i+y*j+z*(j+1) ≠ P n m+1 := by
  intro eq
  let h := n-2*m
  let u := y+z
  let D := 2*x+(4*m+3)*(u-h)
  have hp : 2*P n m = i*(4*m+3)*h+n := by unfold P h; rw [hi]; ring
  have e : i*D+z-y = n+2 := by
    dsimp [D,u]
    linear_combination 2*eq + hp - (y+z)*hj
  have ip : 0 < i := by omega
  have ax := abs_nonneg x
  have xx := le_abs_self x
  have xn := neg_le_abs x
  have yp := le_abs_self y
  have yn := neg_le_abs y
  have zp := le_abs_self z
  have zn := neg_le_abs z
  have dp : 0 < D := by
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos ip.le (show D ≤ 0 by omega)
    omega
  have one : D = 1 := by
    by_contra neg
    have lo := mul_le_mul_of_nonneg_left (show 2 ≤ D by omega) ip.le
    have ez : x = 0 := by omega
    have high : D < 3 := by
      by_contra neg'
      have := mul_le_mul_of_nonneg_left (show 3 ≤ D by omega) ip.le
      omega
    have d2 : D = 2 := by omega
    unfold D at d2
    rw [ez] at d2
    have pos : 0 < u-h := by
      by_contra h'
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*m+3 by omega)
        (show u-h ≤ 0 by omega)
      omega
    have := mul_le_mul_of_nonneg_left (show 1 ≤ u-h by omega) (show 0 ≤ 4*m+3 by omega)
    omega
  unfold D at one
  have uc : u + |x| ≤ n := by dsimp [u]; omega
  rcases lt_trichotomy u h with lt|same|gt
  · have b := mul_le_mul_of_nonneg_left (show 1 ≤ h-u by omega) (show 0 ≤ 4*m+1 by omega)
    have ub : x+u ≤ h+2*m := by unfold h; omega
    nlinarith only [b,one,ub]
  · rw [same,sub_self,mul_zero] at one
    omega
  · have b := mul_le_mul_of_nonneg_left (show 1 ≤ u-h by omega) (show 0 ≤ 4*m+3 by omega)
    have ub : u-x ≤ h+2*m := by unfold h; omega
    omega

private lemma range_bound (n : ℕ) (hn : 5 < n) :
    (2*n+1)*(n+1) ≤ (Finset.range n).sup fun m => (P n m).toNat := by
  have le := Finset.le_sup (f := fun m : ℕ => (P n m).toNat)
    (Finset.mem_range.mpr (show 0 < n by omega))
  have val : P n 0 = 3*(n:ℤ)^2-n := by unfold P; ring
  have h : (↑((2*n+1)*(n+1)):ℤ) ≤ P n 0 := by
    push_cast
    rw [val]
    nlinarith [show (6:ℤ) ≤ n by omega]
  simp only [Nat.cast_zero] at le
  omega

/-- A projection of the coefficient octahedron fits into a
(2n+1) by (n+1) rectangle via its sum and halved difference. -/
private lemma size_bound (n : ℕ) (i j k : ℤ)
    (cover : ∀ r : ℕ, r ≤ (2*n+1)*(n+1) →
      ∃ x y z : ℤ, x*i+y*j+z*k=r ∧ |x|+|y|+|z| ≤ n) :
    |k| ≤ ((2*n+1)*(n+1) : ℕ) := by
  classical
  let B := (2*n+1)*(n+1)
  choose x y z val cost using (fun r : Fin (B+1) => cover r.val (by have := r.isLt; omega))
  have bounds (r : Fin (B+1)) :
      0 ≤ x r+y r+n ∧ x r+y r+n ≤ 2*n ∧ 0 ≤ x r-y r+n ∧ x r-y r+n ≤ 2*n := by
    have := cost r
    have := le_abs_self (x r)
    have := neg_le_abs (x r)
    have := le_abs_self (y r)
    have := neg_le_abs (y r)
    have := abs_nonneg (z r)
    omega
  let f : Fin (B+1) → Fin (2*n+1) × Fin (n+1) := fun r =>
    (⟨(x r+y r+n).toNat,by have := bounds r; omega⟩,
     ⟨((x r-y r+n)/2).toNat,by have := bounds r; omega⟩)
  have bad : ¬Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_prod,Fintype.card_fin] at this
    unfold B at this
    omega
  simp only [Function.Injective,not_forall] at bad
  obtain ⟨r,s,e,ne⟩ := bad
  have a := congrArg (fun u : Fin (2*n+1) × Fin (n+1) => u.1.val) e
  have b := congrArg (fun u : Fin (2*n+1) × Fin (n+1) => u.2.val) e
  dsimp [f] at a b
  have br := bounds r
  have bs := bounds s
  have ex : x r = x s := by omega
  have ey : y r = y s := by omega
  have er := val r
  have es := val s
  rw [ex,ey] at er
  have h : (z r-z s)*k = (r.val:ℤ)-s.val := by linear_combination er-es
  have nz : z r-z s ≠ 0 := by
    intro zero
    rw [zero,zero_mul] at h
    exact ne (Fin.ext (by omega))
  have hg : 1 ≤ |z r-z s| := by have := abs_pos.mpr nz; omega
  calc
    |k| ≤ |z r-z s| * |k| := by simpa using mul_le_mul_of_nonneg_right hg (abs_nonneg k)
    _ = |(r.val:ℤ)-s.val| := by rw [← abs_mul,h]
    _ ≤ (B:ℤ) := by have := r.isLt; have := s.isLt; rw [abs_le]; omega

private lemma positive_weights (a x : ℤ) :
    ∃ y : ℤ, y*|a|=x*a ∧ |y|=|x| := by
  rcases le_total 0 a with pos|neg
  · exact ⟨x,by rw [abs_of_nonneg pos],rfl⟩
  · exact ⟨-x,by rw [abs_of_nonpos neg]; ring,abs_neg x⟩

private lemma order_weights (n T : ℕ) (h : T ∈ S n) :
    ∃ i j k : ℤ, 0 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ ∀ r : ℕ, r ≤ T →
      ∃ x y z : ℤ, x*i+y*j+z*k=r ∧ |x|+|y|+|z| ≤ n := by
  let good := fun i j k : ℤ => ∀ r : ℕ, r ≤ T →
    ∃ x y z : ℤ, x*i+y*j+z*k=r ∧ |x|+|y|+|z| ≤ n
  have swap (i j k : ℤ) (hit : good i j k) : good j i k := by
    intro r hr
    obtain ⟨x,y,z,eq,cost⟩ := hit r hr
    exact ⟨y,x,z,by omega,by omega⟩
  have flip (i j k : ℤ) (hit : good i j k) : good i k j := by
    intro r hr
    obtain ⟨x,y,z,eq,cost⟩ := hit r hr
    exact ⟨x,z,y,by omega,by omega⟩
  have insert (i j k : ℤ) (hi : 0 ≤ i) (hk : 0 ≤ k) (order : i ≤ j)
      (hit : good i j k) : ∃ a b c, 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ good a b c := by
    rcases le_total j k with le|le
    · exact ⟨i,j,k,hi,order,le,hit⟩
    rcases le_total i k with le'|le'
    · exact ⟨i,k,j,hi,le',le,flip i j k hit⟩
    exact ⟨k,i,j,hk,le',order,swap i k j (flip i j k hit)⟩
  obtain ⟨i,j,k,hit⟩ := h
  have absHit : good |i| |j| |k| := by
    intro r hr
    obtain ⟨x,y,z,eq,cost⟩ := hit r hr
    obtain ⟨X,hx,hx'⟩ := positive_weights i x
    obtain ⟨Y,hy,hy'⟩ := positive_weights j y
    obtain ⟨Z,hz,hz'⟩ := positive_weights k z
    exact ⟨X,Y,Z,by rwa [hx,hy,hz],by rwa [hx',hy',hz']⟩
  rcases le_total |i| |j| with le|le
  · exact insert _ _ _ (abs_nonneg _) (abs_nonneg _) le absHit
  exact insert _ _ _ (abs_nonneg _) (abs_nonneg _) le (swap _ _ _ absHit)

private lemma distinct_weights (n : ℕ) (i j k : ℤ)
    (hi : 0 ≤ i) (ij : i ≤ j) (jk : j ≤ k)
    (hit : ∀ r : ℕ, r ≤ (2*n+1)*(n+1) →
      ∃ x y z : ℤ, x*i+y*j+z*k=r ∧ |x|+|y|+|z| ≤ n) :
    0 < i ∧ i < j ∧ j < k := by
  let B := (2*n+1)*(n+1)
  have impossible (a b : ℤ)
      (cover : ∀ r : ℕ, r ≤ B → ∃ x y : ℤ, x*a+y*b=r ∧ |x|+|y| ≤ n) : False := by
    have h := size_bound n a b ((B:ℤ)+1) (by
      intro r hr
      obtain ⟨x,y,he,hc⟩ := cover r hr
      exact ⟨x,y,0,by simpa using he,by simpa using hc⟩)
    have := le_abs_self ((B:ℤ)+1)
    change |(B:ℤ)+1| ≤ B at h
    omega
  refine ⟨?_,?_,?_⟩
  · by_contra h
    have ez : i=0 := by omega
    apply impossible j k
    intro r hr
    obtain ⟨x,y,z,e,g⟩ := hit r hr
    exact ⟨y,z,by simpa [ez] using e,by have := abs_nonneg x; omega⟩
  · by_contra h
    have eq : i=j := by omega
    apply impossible j k
    intro r hr
    obtain ⟨x,y,z,e,g⟩ := hit r hr
    exact ⟨x+y,z,by simpa [eq,add_mul] using e,by have := abs_add_le x y; omega⟩
  · by_contra h
    have eq : j=k := by omega
    apply impossible i k
    intro r hr
    obtain ⟨x,y,z,e,g⟩ := hit r hr
    exact ⟨x,y+z,by simpa [eq,add_mul,add_assoc] using e,by have := abs_add_le y z; omega⟩

/-- Missing value for consecutive large weights outside the explicit family. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 < n → ∀ i j : ℤ, 0 < i → i < j →
    j+1 ≤ ((2*n+1)*(n+1) : ℕ) →
    (¬∃ m : ℕ, 2 ≤ (n:ℤ)-2*m ∧ i=2*n-2*m-1 ∧ 2*j+1=i*(4*m+3)) →
    let t := (Finset.range n).sup fun m => (P n m).toNat
    (t:ℤ) < (n:ℤ)*(j+1) →
    ∃ r : ℕ, r ≤ t+1 ∧ ∀ x y z : ℤ, |x|+|y|+|z| ≤ n → x*i+y*j+z*(j+1) ≠ r

/-- Missing value when the two largest weights have a gap of at least two. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 < n → ∀ i j k : ℤ, 0 < i → i < j → j+2 ≤ k →
    k ≤ ((2*n+1)*(n+1) : ℕ) →
    let t := (Finset.range n).sup fun m => (P n m).toNat
    (t:ℤ) < (n:ℤ)*k →
    ∃ r : ℕ, r ≤ t+1 ∧ ∀ x y z : ℤ, |x|+|y|+|z| ≤ n → x*i+y*j+z*k ≠ r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383579.main := by
  intro hadj hsep n hn
  let T := (Finset.range n).sup fun m => (P n m).toNat
  have hit : T ∈ S n := lower n hn
  have upper (t : ℕ) (h : t ∈ S n) : t ≤ T := by
    by_contra hle
    obtain ⟨i,j,k,h0,h1,h2,cover⟩ := order_weights n t h
    have lim : (2*n+1)*(n+1) ≤ T := range_bound n hn
    have part := fun r (hr : r ≤ (2*n+1)*(n+1)) => cover r (by omega)
    obtain ⟨ip,ij,jk⟩ := distinct_weights n i j k h0 h1 h2 part
    have bound := size_bound n i j k part
    rw [abs_of_nonneg (by omega : 0 ≤ k)] at bound
    have large : (T:ℤ) < (n:ℤ)*k := by
      obtain ⟨x,y,z,e,c⟩ := cover t le_rfl
      have prod (a b : ℤ) (lo : 0 ≤ b) (hi : b ≤ k) : a*b ≤ |a| * k :=
        le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) lo)
          (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
      have a := prod x i h0 (by omega)
      have b := prod y j (by omega) h2
      have d := prod z k (by omega) le_rfl
      have g := mul_le_mul_of_nonneg_right c (by omega : 0 ≤ k)
      rw [add_mul,add_mul] at g
      omega
    by_cases adj : k=j+1
    · subst k
      by_cases ideal : ∃ m : ℕ, 2 ≤ (n:ℤ)-2*m ∧ i=2*n-2*m-1 ∧ 2*j+1=i*(4*m+3)
      · obtain ⟨m,hm,hi,hj⟩ := ideal
        have le : (P n m).toNat ≤ T :=
          Finset.le_sup (f := fun m : ℕ => (P n m).toNat) (Finset.mem_range.mpr (by omega))
        have p0 : 0 ≤ P n m := by
          have iden : 2*P n m = i*(4*(m:ℤ)+3)*((n:ℤ)-2*m)+n := by
            unfold P; rw [hi]; ring
          have v := mul_nonneg (show 0 ≤ i*(4*(m:ℤ)+3) by positivity)
            (show 0 ≤ (n:ℤ)-2*m by omega)
          omega
        obtain ⟨x,y,z,e,c⟩ := cover ((P n m).toNat+1) (by omega)
        exact first_gap n m i j x y z (by omega) hm hi hj c (by omega)
      · obtain ⟨r,hr,miss⟩ := hadj n hn i j ip ij bound ideal large
        change r ≤ T+1 at hr
        obtain ⟨x,y,z,e,c⟩ := cover r (by omega)
        exact miss x y z c e
    · obtain ⟨r,hr,miss⟩ := hsep n hn i j k ip ij (by omega) bound large
      change r ≤ T+1 at hr
      obtain ⟨x,y,z,e,c⟩ := cover r (by omega)
      exact miss x y z c e
  change sSup (S n) = T
  exact le_antisymm (csSup_le ⟨T,hit⟩ upper) (le_csSup ⟨T,upper⟩ hit)

end OMA.R_oeis_a383579_R1
