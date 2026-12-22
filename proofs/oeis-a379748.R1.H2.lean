import OMAReductions.R_oeis_a379748_R1

-- Parent proof proofs/oeis-a379748.lean by @minimumnz reused below
-- (OMA.solution renamed OMA.reusedParent).

-- Credit: @minimumnz
/-!
Every positive integer occurs infinitely often as the number of rectangles with a
prescribed number of square subarrays. A finite height set is realized at large
prime multiples of its parameter. To enlarge it by exactly one height, choose an
arithmetic progression preserving the existing small heights. A divisor sieve
controls the middle heights. Rational spacing on nondegenerate conics controls
the largest heights. All estimates and the construction are unconditional.
-/

namespace RectangleSquareCounts
open Finset Filter OMA.S_oeis_a379748

def pair (h : ℕ) := h*(h+1)
def S (Q : ℕ) : Finset ℕ := (Icc 1 (6*Q)).filter (fun h => decide (pair h ∣ 6*Q) && decide ((6*Q / pair h + h)%3 = 1))
theorem slopes_distinct {C m x y u v : ℕ} (hy : 0 < y) (hv : 0<v)
    (h1 : C*x^2+m=m*y^2+C) (h2 : C*u^2+m=m*v^2+C)
    (hneq : m ≠ C) (he : x*v=u*y) : x=u := by
  have hC : (C:ℤ)-(m:ℤ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hneq.symm)
  have hx : (C:ℤ)*(x:ℤ)^2+m=m*(y:ℤ)^2+C := by exact_mod_cast h1
  have hu : (C:ℤ)*(u:ℤ)^2+m=m*(v:ℤ)^2+C := by exact_mod_cast h2
  have he' : (x:ℤ)*v=u*(y:ℤ) := by exact_mod_cast he
  have prod : ((C:ℤ)-m)*((y:ℤ)^2-(v:ℤ)^2)=0 := by
    linear_combination (v:ℤ)^2 * hx - (y:ℤ)^2 * hu - (C:ℤ)*((x:ℤ)*v+u*y)*he'
  have e := (mul_eq_zero.mp prod).resolve_left hC
  have : y=v := by
    have : (y:ℤ)^2=(v:ℤ)^2 := sub_eq_zero.mp e
    exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg y) (Int.natCast_nonneg v)).mp this
  subst v
  exact Nat.eq_of_mul_eq_mul_right hy he

theorem gap {x y u v A : ℕ} (hy : 0 < y) (hv : 0<v) (hyA : y≤A) (hvA : v≤A)
    (hlt : x*v<u*y) :
    (A:ℝ)^2*(x:ℝ)/y+1 ≤ (A:ℝ)^2*(u:ℝ)/v := by
  have hsep : (x:ℝ)*(v:ℝ)+1 ≤ (u:ℝ)*(y:ℝ) := by exact_mod_cast hlt
  have hypos : (0:ℝ)<y := by exact_mod_cast hy
  have hvpos : (0:ℝ)<v := by exact_mod_cast hv
  have hp : (y:ℝ)*v ≤ (A:ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hyA hvA
  rw [div_add_one hypos.ne',div_le_div_iff₀ hypos hvpos]
  nlinarith [mul_le_mul_of_nonneg_left hsep (sq_nonneg (A:ℝ))]

/- After scaling, distinct rational slopes occupy different integral intervals. -/
theorem packing {C m U E : ℕ} (hm : m ≠ C) (center : ℝ)
    {s : Finset ℕ} (x y : ℕ → ℕ) (xin : Set.InjOn x s)
    (hy : ∀ j ∈ s, 0 < y j ∧ y j≤U)
    (norm : ∀ j ∈ s, C*(x j)^2 + m = m*(y j)^2 + C)
    (band : ∀ j ∈ s, |(U:ℝ)^2*(x j:ℝ)/(y j:ℝ)-center| ≤ (E:ℝ)) :
    s.card ≤ 2*E+1 := by
  let key (j : ℕ) := (U:ℝ)^2*(x j:ℝ)/(y j:ℝ)-center+E
  have hkey (j : ℕ) (hj : j∈s) : 0≤key j ∧ key j ≤ 2*E := by
    obtain ⟨lo,hi⟩ := abs_le.mp (band j hj)
    dsimp [key]; constructor <;> linarith
  have hmap (j : ℕ) (hj : j∈s) : ⌊key j⌋₊ ∈ range (2*E+1) := by
    simp only [mem_range]
    have := Nat.floor_le (hkey j hj).1
    have hle : (⌊key j⌋₊:ℝ) ≤ ((2*E:ℕ):ℝ) := by
      push_cast; exact this.trans (hkey j hj).2
    exact Nat.lt_succ_of_le (by exact_mod_cast hle)
  have hinj : Set.InjOn (fun j => ⌊key j⌋₊) s := by
    intro i hi j hj he
    have small (a b : ℕ) (ha : a∈s) (hb : b∈s) (hk : ⌊key a⌋₊=⌊key b⌋₊) :
        ¬ x a*y b < x b*y a := by
      intro hh
      have hg := gap (hy a ha).1 (hy b hb).1 (hy a ha).2 (hy b hb).2 hh
      have below := Nat.lt_floor_add_one (key b)
      have above := Nat.floor_le (hkey a ha).1
      rw [←hk] at below
      dsimp only [key] at below above
      linarith
    have eq : x i*y j=x j*y i := le_antisymm (Nat.le_of_not_gt (small j i hj hi he.symm))
      (Nat.le_of_not_gt (small i j hi hj he))
    exact xin hi hj (slopes_distinct (hy i hi).1 (hy j hj).1 (norm i hi) (norm j hj) hm eq)
  simpa using Finset.card_le_card_of_injOn (fun j=>⌊key j⌋₊) (fun _ hj=>hmap _ hj) hinj

theorem centered_band {C m x y U L E : ℕ} (hc : 0 < C) (hm : 0 < m) (hy : 0 < y)
    (hL : L≤y) (he : C*x^2+m=m*y^2+C)
    (bound : U^2*(C+m) ≤ E*L^2) :
    |(U:ℝ)^2*(x:ℝ)/(y:ℝ)-(U:ℝ)^2*Real.sqrt ((m:ℝ)/C)| ≤ (E:ℝ) := by
  have hC : (0:ℝ)<C := by exact_mod_cast hc
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have hY : (0:ℝ)<y := by exact_mod_cast hy
  let z := Real.sqrt ((m:ℝ)/C)
  have sqz : z^2=(m:ℝ)/C := Real.sq_sqrt (by positivity)
  have zp : 0≤z := Real.sqrt_nonneg _
  have mC : 1 ≤ (m:ℝ)*C := by exact_mod_cast (Nat.mul_pos hm hc)
  have z1 : 1 ≤ (C:ℝ)*z := by
    have hz : ((C:ℝ)*z)^2=(m:ℝ)*C := by rw [mul_pow,sqz]; field_simp
    nlinarith [mul_nonneg hC.le zp]
  let r := (x:ℝ)/y
  have rp : 0≤r := by dsimp [r]; positivity
  have fac : 1≤(C:ℝ)*(r+z) := by nlinarith [mul_nonneg hC.le rp]
  have id : ((C:ℝ)*(r+z))*(r-z)*(y:ℝ)^2=(C:ℝ)-m := by
    have hn : (C:ℝ)*(x:ℝ)^2+m=m*(y:ℝ)^2+C := by exact_mod_cast he
    calc
      _ = (C:ℝ)*(r^2-z^2)*(y:ℝ)^2 := by ring
      _ = _ := by dsimp only [r]; rw [sqz]; field_simp; nlinarith
  have absid := congrArg abs id
  simp only [abs_mul,abs_of_nonneg (show 0≤(C:ℝ)*(r+z) by linarith),abs_of_nonneg (sq_nonneg (y:ℝ))] at absid
  have num : |(C:ℝ)-m|≤(C:ℝ)+m := by simpa using abs_sub_le (C:ℝ) 0 (m:ℝ)
  have hyL : (L:ℝ)^2≤(y:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hL 2
  have est : (y:ℝ)^2*|r-z|≤(C:ℝ)+m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr fac) (mul_nonneg (abs_nonneg (r-z)) (sq_nonneg (y:ℝ)))]
  have bnd : (U:ℝ)^2*((C:ℝ)+m)≤(E:ℝ)*(L:ℝ)^2 := by exact_mod_cast bound
  have res : (U:ℝ)^2*|r-z| ≤ (E:ℝ) := by
    apply (le_of_mul_le_mul_right (a:=(y:ℝ)^2) ?_ (by positivity : (0:ℝ)<(y:ℝ)^2))
    nlinarith [mul_le_mul_of_nonneg_left est (sq_nonneg (U:ℝ)),mul_le_mul_of_nonneg_left hyL (Nat.cast_nonneg E)]
  change |(U:ℝ)^2*(x:ℝ)/y-(U:ℝ)^2*z|≤_
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (U:ℝ))]
  exact res

/- Group the large heights by conic parameter and pack the scaled slopes for each parameter. -/
open Classical in
theorem large_estimate {Q M : ℕ} (hq : 0<Q) (hm : 0<M) :
    ∀ᶠ N : ℕ in atTop, 2*((range (N^8)).filter (fun j => ∃ h, N^7<h ∧
      h ≠ 1+M*(N^8+j) ∧ h*(h+1) ∣ 3*Q*((1+M*(N^8+j))*(1+M*(N^8+j)+1)))).card < N^8 := by
  classical
  let C := 3*Q
  let A := (C+1)*(8*M+8)
  have hC : 0<C := by dsimp [C]; omega
  have hA : 0<A := by dsimp [A]; positivity
  have hAC : C≤A := by dsimp [A]; nlinarith
  filter_upwards [eventually_gt_atTop (100*A^8+2)] with N hN
  have hn : 0<N := by omega
  let l (j:ℕ) := 1+M*(N^8+j)
  let x (j:ℕ) := 2*l j+1
  let U := A*N^8
  let K := A^3*N^2
  let E := 2*A^5*N^4
  let S := (range (N^8)).filter (fun j => ∃ h, N^7<h ∧ h ≠ l j ∧ h*(h+1)∣C*(l j*(l j+1)))
  change 2*S.card<N^8
  let witness (j:ℕ) := if hj : j∈S then Classical.choose (mem_filter.mp hj).2 else 0
  have spec (j : ℕ) (hj : j∈S) : N^7<witness j ∧ witness j ≠ l j ∧
      witness j*(witness j+1)∣C*(l j*(l j+1)) := by
    simpa only [witness,dif_pos hj] using Classical.choose_spec (mem_filter.mp hj).2
  let mult (j:ℕ) := C*(l j*(l j+1))/(witness j*(witness j+1))
  let y (j:ℕ) := 2*witness j+1
  have decomp (j : ℕ) (hj : j∈S) :
      mult j*(witness j*(witness j+1))=C*(l j*(l j+1)) := Nat.div_mul_cancel (spec j hj).2.2
  have positive (j : ℕ) (hj : j∈S) : 0 < mult j := by
    have := decomp j hj
    have hlj : 0<l j := by dsimp [l]; omega
    by_contra! hzero
    have hh : mult j=0 := Nat.eq_zero_of_le_zero hzero
    rw [hh,zero_mul] at this
    exact (Nat.ne_of_gt (Nat.mul_pos hC (Nat.mul_pos hlj (by omega)))) this.symm
  have neq (j : ℕ) (hj : j∈S) : mult j ≠ C := by
    intro eq
    have hd := decomp j hj
    rw [eq] at hd
    have he := Nat.eq_of_mul_eq_mul_left hC hd
    apply (spec j hj).2.1
    rcases lt_trichotomy (witness j) (l j) with h|h|h
    · nlinarith [Nat.mul_self_lt_mul_self h]
    · exact h
    · nlinarith [Nat.mul_self_lt_mul_self h]
  have lbd (j : ℕ) (hj : j∈S) : l j+1 ≤ (2*M+2)*N^8 := by
    have h := Nat.le_of_lt (mem_range.mp (mem_filter.mp hj).1)
    have hN8 : 1≤N^8 := Nat.one_le_pow _ _ hn
    dsimp [l]
    nlinarith [Nat.mul_le_mul_left M h]
  have upperY (j : ℕ) (hj : j∈S) : y j ≤ U := by
    have hd := decomp j hj
    have pp := positive j hj
    have lw := lbd j hj
    have hh : witness j ≤ C*(l j+1) := by
      by_contra! h
      have hsq := Nat.mul_self_lt_mul_self h
      nlinarith [Nat.mul_le_mul_right (witness j*(witness j+1)) pp,
        Nat.mul_le_mul_left ((l j+1)^2) (Nat.le_mul_self C)]
    dsimp [y,U,A]
    nlinarith [Nat.mul_le_mul_left C lw, Nat.one_le_pow 8 N hn]
  have mult_bound (j : ℕ) (hj : j∈S) : mult j ≤ K := by
    have hd := decomp j hj
    have hh := (spec j hj).1.le
    have hl := lbd j hj
    have ha : 2*M+2 ≤ A := by dsimp [A]; nlinarith
    have hl2 : l j+1≤A*N^8 := hl.trans (Nat.mul_le_mul_right _ ha)
    have hi : mult j*((N^7)^2) ≤ C*((A*N^8)^2) := calc
      _ ≤ mult j*(witness j*(witness j+1)) := by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hh (hh.trans (Nat.le_succ _)))
      _ = _ := hd
      _ ≤ _ := by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.le_succ _).trans hl2) hl2)
    suffices mult j * ((N^7)^2) ≤ K * ((N^7)^2) by exact Nat.le_of_mul_le_mul_right this (by positivity)
    calc
      _ ≤ _ := hi
      _ ≤ A*((A*N^8)^2) := Nat.mul_le_mul_right _ hAC
      _ = _ := by dsimp [K]; ring
  have conic (j : ℕ) (hj : j∈S) :
      C*(x j)^2+mult j=mult j*(y j)^2+C := by
    have hd := decomp j hj
    dsimp [x,y]; nlinarith
  let fibre (m:ℕ) := S.filter (fun j => mult j=m)
  have fibre_bound (m : ℕ) : (fibre m).card ≤ 2*E+1 := by
    by_cases hem : (fibre m).Nonempty
    · obtain ⟨j,hj⟩ := hem
      obtain ⟨hj0,ej⟩ := mem_filter.mp hj
      have hmC : m≠C := ej ▸ neq j hj0
      have hmpos : 0 < m := ej ▸ positive j hj0
      apply packing hmC ((U:ℝ)^2*Real.sqrt ((m:ℝ)/C)) x y
      · intro i hi j hj e
        change 2*(1+M*(N^8+i))+1=2*(1+M*(N^8+j))+1 at e
        have : M*(N^8+i)=M*(N^8+j) := by omega
        have := Nat.eq_of_mul_eq_mul_left hm this
        omega
      · intro i hi
        exact ⟨by dsimp [y]; omega,upperY i (mem_filter.mp hi).1⟩
      · intro i hi
        obtain ⟨hi0,ei⟩ := mem_filter.mp hi
        simpa only [ei] using conic i hi0
      · intro i hi
        obtain ⟨hi0,ei⟩ := mem_filter.mp hi
        have hlow := (spec i hi0).1
        have hcon : C*(x i)^2+m=m*(y i)^2+C := by simpa only [ei] using conic i hi0
        apply centered_band hC hmpos (by dsimp [y]; omega) (show N^7≤y i by dsimp [y]; omega) hcon
        have hcK : C≤K := hAC.trans (by dsimp [K]; nlinarith [Nat.one_le_pow 2 N hn,Nat.le_self_pow (by decide : 3≠0) A,Nat.le_mul_of_pos_right (A^3) (by positivity : 0<N^2)])
        have hmK := ej ▸ mult_bound j hj0
        calc
          _ ≤ U^2*(2*K) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by dsimp [U,K,E]; ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  have cover : S ⊆ (range (K+1)).biUnion fibre := by
    intro j hj
    exact mem_biUnion.mpr ⟨mult j,mem_range.mpr (Nat.lt_succ_of_le (mult_bound j hj)),mem_filter.mpr ⟨hj,rfl⟩⟩
  have size := (Finset.card_le_card cover).trans (card_biUnion_le_card_mul (range (K+1)) fibre (2*E+1) (fun m _=>fibre_bound m))
  rw [card_range] at size
  have hpK : 0<K := by dsimp [K]; positivity
  have hpE : 0<E := by dsimp [E]; positivity
  have bound : 2*S.card ≤ 24*A^8*N^6 := calc
    _ ≤ 2*((K+1)*(2*E+1)) := Nat.mul_le_mul_left _ size
    _ ≤ 2*((2*K)*(3*E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by dsimp [K,E]; ring
  have growth : 24*A^8<N^2 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) N]
  exact bound.trans_lt (by simpa [←pow_add] using Nat.mul_lt_mul_of_pos_right growth (by positivity : 0<N^6))

end RectangleSquareCounts

theorem OMA.solution : OMA.R_oeis_a379748_R1.H2 := by
  intro Q M hQ hM
  exact RectangleSquareCounts.large_estimate hQ hM
